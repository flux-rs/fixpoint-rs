//! The `fixpoint` command-line tool: solves the Horn constraints of a task file, and says whether they hold. Without a
//! file, it reads the task from stdin.
//!
//! Exits with 0 if the task is safe, 1 if it is unsafe, 2 on an error, and 3 on a timeout. Options given on the
//! command line override those the file sets with `set-option`.

use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context as _, Result, anyhow, bail};
use clap::error::ErrorKind;
use clap::{ArgAction, CommandFactory as _, Parser, ValueEnum};
use fixpoint_core::{Config, WeakenOrder, verify};
use fixpoint_data_structures::Idx;
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{ArenaEncoder, EncodeError, Task};
use fixpoint_lang::syntax::{self, TaskOption, parse};
use fixpoint_profile::{Recorder, Timer, enabled, time_it, timer};
use fixpoint_smt::{Dialect, ProcessConfig, ProcessSolver, Solver, with_timeout};

/// The heading in the help of the options that a task file can set too.
const TASK_OPTIONS: &str = "Task options (they override the file's `set-option`)";
/// The heading in the help of the optimizations.
const OPTIMIZATIONS: &str = "Optimizations (they change the time, not the result)";
/// The heading in the help of the options that report what the tool did.
const DIAGNOSTICS: &str = "Diagnostics";

/// How the help shows the value of a switch: an option that is on or off, and is on if given without a value.
const ON_OFF: &str = "on|off";

/// Solves the Horn constraints of a task file, and says whether they hold.
#[derive(Parser)]
#[command(
    name = "fixpoint",
    after_help = "An option that takes [=<on|off>] is on if given without a value. It also takes true and false."
)]
struct Args {
    /// The task file [default: stdin]
    file: Option<PathBuf>,

    /// The solver to run
    #[arg(long, value_enum, default_value_t = SolverName::Z3)]
    solver: SolverName,
    /// The solver's binary [default: the solver's name, looked up in `PATH`]
    #[arg(long, value_name = "PATH")]
    solver_path: Option<PathBuf>,
    /// Run the solver inside this process, through its library
    ///
    /// The library must be built in, with the feature `z3-api` or `cvc5-api`. It can't be used with `--solver-path` or
    /// `--transcript`, which are for a solver that runs as a process.
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off, action = ArgAction::Set)]
    #[arg(default_value = "off", default_missing_value = "on")]
    api: bool,
    /// Give up after this long [default: never]
    ///
    /// It counts the time to verify the task, over all its queries, but not to read it and to start the solver.
    #[arg(long, value_name = "SECONDS")]
    timeout: Option<u64>,

    /// Solve the kvars that aren't cut exactly, rather than with qualifiers [default: on]
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off)]
    #[arg(default_missing_value = "on", help_heading = TASK_OPTIONS)]
    eliminate_non_cut: Option<bool>,
    /// The binders an eliminated kvar shares with its uses [default: scope]
    ///
    /// With `explicit`, those it is passed as arguments. With `scope`, all those in scope at every use.
    #[arg(long, value_name = "explicit|scope", value_parser = task_option(":padding"))]
    #[arg(help_heading = TASK_OPTIONS)]
    padding: Option<TaskOption>,
    /// Let qualifiers take arguments of function sorts [default: off]
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off)]
    #[arg(default_missing_value = "on", help_heading = TASK_OPTIONS)]
    higher_order_qualifiers: Option<bool>,
    /// Skip what can't matter to the concrete heads [default: on]
    ///
    /// It skips the heads that assume a bot kvar (one no head derives from facts), the heads of top kvars (those that
    /// don't flow into a concrete head), and the subtrees with no head left to check.
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off)]
    #[arg(default_missing_value = "on", help_heading = TASK_OPTIONS)]
    prune_dead: Option<bool>,
    /// The seed of the solver's random choices [default: the solver's own]
    #[arg(long, value_name = "N", value_parser = task_option(":random-seed"))]
    #[arg(help_heading = TASK_OPTIONS)]
    random_seed: Option<TaskOption>,

    /// Encode each qualifier instantiation only once
    ///
    /// When off, it is encoded again every time it is used.
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off, action = ArgAction::Set)]
    #[arg(default_value = "on", default_missing_value = "on", help_heading = OPTIMIZATIONS)]
    opt_keep_insts: bool,
    /// When weakening, assert only the hypotheses that change from one head to the next
    ///
    /// When off, it retracts every hypothesis after weakening a head, and asserts all those of the next one.
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off, action = ArgAction::Set)]
    #[arg(default_value = "on", default_missing_value = "on", help_heading = OPTIMIZATIONS)]
    opt_keep_hyps: bool,
    /// The order in which heads are weakened
    #[arg(long, value_name = "ORDER", value_enum, default_value_t = OrderName::DepsQueue)]
    #[arg(help_heading = OPTIMIZATIONS)]
    opt_weaken_order: OrderName,
    /// Send all the checks of a head, then wait for the answers
    ///
    /// When off, it sends one check at a time, and waits for its answer before sending the next. It makes no difference
    /// with `--api`, where there is no process to send them to.
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off, action = ArgAction::Set)]
    #[arg(default_value = "on", default_missing_value = "on", help_heading = OPTIMIZATIONS)]
    opt_batch_checks: bool,

    /// Write the commands sent to the solver, and its answers, to a file
    #[arg(long, value_name = "PATH", help_heading = DIAGNOSTICS)]
    transcript: Option<PathBuf>,
    /// Print how long each phase took, on stderr
    ///
    /// It also times each weakening of a head and each query to the solver.
    #[arg(long, value_name = ON_OFF, num_args = 0..=1, require_equals = true, value_parser = on_off, action = ArgAction::Set)]
    #[arg(default_value = "off", default_missing_value = "on", help_heading = DIAGNOSTICS)]
    timings: bool,
    /// Write how long each phase took, as JSON, to a file
    #[arg(long, value_name = "PATH", help_heading = DIAGNOSTICS)]
    timings_json: Option<PathBuf>,
}

impl Args {
    /// Reads the command line. Exits if it is wrong, or if it asks for the help.
    fn read() -> Args {
        let args = Args::parse();
        // clap would also reject `--api=off` with these.
        let process_only = [
            (args.solver_path.is_some(), "--solver-path <PATH>"),
            (args.transcript.is_some(), "--transcript <PATH>"),
        ];
        for (given, name) in process_only {
            if args.api && given {
                let msg = format!("the argument '--api' cannot be used with '{name}'");
                Args::command()
                    .error(ErrorKind::ArgumentConflict, msg)
                    .exit();
            }
        }
        args
    }
}

/// Parses the value of a switch.
fn on_off(value: &str) -> Result<bool, String> {
    match value {
        "on" | "true" => Ok(true),
        "off" | "false" => Ok(false),
        _ => Err("expected `on`, `off`, `true` or `false`".to_owned()),
    }
}

/// The name of a [`WeakenOrder`].
#[derive(Clone, Copy, ValueEnum)]
enum OrderName {
    /// As they appear in the constraint
    Tree,
    /// Each after the heads of the kvars it assumes. Heads that depend on each other go as in `tree`
    Deps,
    /// Like `deps`, but heads that depend on each other go in the order they were queued
    DepsQueue,
}

/// A solver the tool can run.
#[derive(Clone, Copy, ValueEnum)]
enum SolverName {
    Z3,
    Cvc5,
}

/// Returns a parser of the values of the option `name`, as `set-option` writes them.
fn task_option(name: &'static str) -> impl Fn(&str) -> Result<TaskOption, String> + Clone {
    move |value| TaskOption::parse(name, value)
}

fn main() -> ExitCode {
    match timed(Args::read()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(err) => {
            eprintln!("fixpoint: {err:#}");
            match err.downcast_ref() {
                Some(EncodeError::Smt(fixpoint_smt::Error::Timeout(_))) => ExitCode::from(3),
                _ => ExitCode::from(2),
            }
        }
    }
}

/// Runs [`run`], timed if `--timings` or `--timings-json` is given, and reports the times.
fn timed(args: Args) -> Result<bool> {
    if !args.timings && args.timings_json.is_none() {
        return run(args);
    }
    let print = args.timings;
    let json = args.timings_json.clone();
    let recorder = Recorder::install("fixpoint");
    let safe = run(args);
    let profile = recorder.finish();
    if print {
        eprint!("{profile}");
    }
    if let Some(path) = json {
        std::fs::write(&path, profile.to_json() + "\n")
            .with_context(|| format!("can't write {}", path.display()))?;
    }
    safe
}

/// Reads the task in `file`, or in stdin without one. Returns the name errors give it, and its text.
fn read_task(file: Option<&Path>) -> Result<(String, String)> {
    let Some(file) = file else {
        let mut src = String::new();
        std::io::stdin()
            .read_to_string(&mut src)
            .context("can't read stdin")?;
        return Ok(("<stdin>".into(), src));
    };
    let src =
        std::fs::read_to_string(file).with_context(|| format!("can't read {}", file.display()))?;
    Ok((file.display().to_string(), src))
}

/// Solves the task of `args`. Prints whether it is safe, and the heads that don't hold if it isn't. Returns whether
/// it is safe.
fn run(args: Args) -> Result<bool> {
    let (name, src) = read_task(args.file.as_deref())?;
    let at = |err: syntax::Error| anyhow!("{name}:{}", err.display(&src));
    let mut task = Context::new()
        .elaborate(&parse(&src).map_err(at)?)
        .map_err(at)?;
    let overrides = [
        args.eliminate_non_cut.map(TaskOption::EliminateNonCut),
        args.padding,
        args.higher_order_qualifiers
            .map(TaskOption::HigherOrderQualifiers),
        args.prune_dead.map(TaskOption::PruneDead),
        args.random_seed,
    ];
    for o in overrides.into_iter().flatten() {
        task.options.set(o);
    }
    let config = Config {
        keep_insts: args.opt_keep_insts,
        keep_hyps: args.opt_keep_hyps,
        weaken_order: match args.opt_weaken_order {
            OrderName::Tree => WeakenOrder::Tree,
            OrderName::Deps => WeakenOrder::Deps,
            OrderName::DepsQueue => WeakenOrder::DepsQueue,
        },
        ..task.options.config()
    };
    let seed = task.options.random_seed;
    let timeout = args.timeout.map(Duration::from_secs);
    let start = timer("start-solver");
    let failed = match (args.solver, args.api) {
        (solver, false) => {
            let dialect = match solver {
                SolverName::Z3 => Dialect::Z3,
                SolverName::Cvc5 => Dialect::Cvc5,
            };
            let process = ProcessConfig {
                path: args.solver_path,
                seed,
                transcript: args.transcript,
                batch_checks: args.opt_batch_checks,
                ..ProcessConfig::new(dialect)
            };
            start_process(&process)
                .map_err(EncodeError::from)
                .and_then(|s| verify_and_stop(&task, &config, timeout, start, s))
        }
        #[cfg(feature = "z3-api")]
        (SolverName::Z3, true) => fixpoint_smt::Z3Cx::with(|cx| {
            let s = fixpoint_smt::Z3Solver::new(cx, seed)?;
            verify_and_stop(&task, &config, timeout, start, s)
        }),
        #[cfg(feature = "cvc5-api")]
        (SolverName::Cvc5, true) => fixpoint_smt::Cvc5Cx::with(|cx| {
            let s = fixpoint_smt::Cvc5Solver::new(cx, seed)?;
            verify_and_stop(&task, &config, timeout, start, s)
        }),
        #[allow(unreachable_patterns)]
        (solver, true) => {
            let name = solver.to_possible_value().expect("no value is skipped");
            let name = name.get_name();
            bail!(
                "this build can't run {name} through its API; build fixpoint-cli with the feature `{name}-api`"
            )
        }
    };
    let failed = failed.map_err(|err| match err {
        EncodeError::Unsupported {
            span: Some(span), ..
        } => at(syntax::Error::new(span, err.to_string())),
        err => anyhow!(err),
    })?;
    if failed.is_empty() {
        println!("safe");
        return Ok(true);
    }
    println!("unsafe");
    for tag in failed {
        println!("  {tag}");
    }
    Ok(false)
}

/// Starts the solver process of `config`. When timing, waits until it is ready, so that its start is timed apart
/// from the first check.
fn start_process(config: &ProcessConfig) -> Result<ProcessSolver, fixpoint_smt::Error> {
    let mut solver = ProcessSolver::new(config)?;
    if enabled() {
        solver.wait_ready()?;
    }
    Ok(solver)
}

/// Solves `task` in `solver`, which has nothing declared yet, as `config` says, with [`verify_task`], for at most
/// `timeout` if it is given, then stops `solver`. `start` times the solver's start, and ends here.
fn verify_and_stop<S: Solver>(
    task: &Task,
    config: &Config,
    timeout: Option<Duration>,
    start: Timer,
    mut solver: S,
) -> Result<Vec<String>, EncodeError> {
    drop(start);
    let failed = with_timeout(&mut solver, timeout, |s| verify_task(task, config, s));
    time_it("stop-solver", || drop(solver));
    failed
}

/// Solves `task` in `solver`, which has nothing declared yet, as `config` says. Returns how each head that doesn't hold is named: by its
/// tag, or by its position among the heads if it has none.
fn verify_task<S: Solver>(
    task: &Task,
    config: &Config,
    solver: &mut S,
) -> Result<Vec<String>, EncodeError> {
    let (mut encoder, assertions) = ArenaEncoder::new(task, solver.cx())?;
    for a in assertions {
        solver.assert(a)?;
    }
    let c = &task.constraint;
    let outcome = verify(
        &task.arena,
        c,
        &task.qualifiers,
        config,
        solver,
        &mut encoder,
    )?;
    let names = outcome.failed.iter().map(|&h| match &c.head(h).tag {
        Some(tag) => tag.to_string(),
        None => format!("head {}", h.index()),
    });
    Ok(names.collect())
}
