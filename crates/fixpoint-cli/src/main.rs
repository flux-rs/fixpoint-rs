//! The `fixpoint` command-line tool: solves the Horn constraints of a task file, and says whether they hold. Without a
//! file, it reads the task from stdin.
//!
//! Exits with 0 if the task is safe, 1 if it is unsafe, and 2 on an error. Options given on the command line
//! override those the file sets with `set-option`.

use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context as _, Result, anyhow, bail};
use clap::{Parser, ValueEnum};
use fixpoint_core::verify;
use fixpoint_data_structures::Idx;
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{ArenaEncoder, EncodeError, Task};
use fixpoint_lang::syntax::{self, TaskOption, parse};
use fixpoint_profile::{Level, Recorder, Timer, enabled, time, timer};
use fixpoint_smt::{Dialect, ProcessConfig, ProcessSolver, Solver};

/// Solves the Horn constraints of a task file, and says whether they hold.
#[derive(Parser)]
#[command(name = "fixpoint")]
struct Args {
    /// The task file. Without it, the task is read from stdin.
    file: Option<PathBuf>,
    /// The solver.
    #[arg(long, value_enum, default_value_t = SolverName::Z3)]
    solver: SolverName,
    /// The solver's binary. By default, the solver's name, looked up in `PATH`.
    #[arg(long, value_name = "PATH")]
    solver_path: Option<PathBuf>,
    /// How long the solver may take on a query, in seconds. A head it can't decide in time doesn't hold.
    #[arg(long, value_name = "SECONDS")]
    timeout: Option<u64>,
    /// Whether the kvars that aren't cut are eliminated.
    #[arg(long, value_name = "true|false", value_parser = task_option(":eliminate-non-cut"))]
    eliminate_non_cut: Option<TaskOption>,
    /// The padding of eliminated kvars.
    #[arg(long, value_name = "explicit|scope", value_parser = task_option(":padding"))]
    padding: Option<TaskOption>,
    /// Whether qualifiers range over function-sorted arguments.
    #[arg(long, value_name = "true|false", value_parser = task_option(":higher-order-qualifiers"))]
    higher_order_qualifiers: Option<TaskOption>,
    /// Whether what can't matter to the concrete heads is pruned: the heads that assume a bot kvar (one no head
    /// derives from facts), the heads of top kvars (those that don't flow into a concrete head), and the subtrees with
    /// no head left to check.
    #[arg(long, value_name = "true|false", value_parser = task_option(":prune-dead"))]
    prune_dead: Option<TaskOption>,
    /// The seed of the solver's random choices. By default, the solver's own.
    #[arg(long, value_name = "N", value_parser = task_option(":random-seed"))]
    random_seed: Option<TaskOption>,
    /// A file that gets every command sent to the solver, and its answers.
    #[arg(long, value_name = "PATH")]
    transcript: Option<PathBuf>,
    /// Runs the solver through its library API, inside this process, rather than as a separate process. The
    /// solver's API must be built in, with the feature `z3-api` or `cvc5-api`.
    #[arg(long, conflicts_with_all = ["solver_path", "transcript"])]
    api: bool,
    /// Times the phases of solving, and prints their times on stderr at the end; with `detail`, also each weakening
    /// of a head and each query to the solver.
    #[arg(long, value_enum, value_name = "phases|detail", num_args = 0..=1, require_equals = true)]
    #[arg(default_missing_value = "phases")]
    time: Option<TimeLevel>,
    /// A file that gets the times as JSON, at the level `--time` says, or of the phases without it.
    #[arg(long, value_name = "PATH")]
    time_json: Option<PathBuf>,
}

/// How fine the times of `--time` are.
#[derive(Clone, Copy, ValueEnum)]
enum TimeLevel {
    Phases,
    Detail,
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
    match timed(Args::parse()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(err) => {
            eprintln!("fixpoint: {err:#}");
            ExitCode::from(2)
        }
    }
}

/// Runs [`run`], timed as `--time` and `--time-json` say, and reports the times.
fn timed(args: Args) -> Result<bool> {
    let level = match (args.time, &args.time_json) {
        (Some(TimeLevel::Phases), _) | (None, Some(_)) => Level::Phase,
        (Some(TimeLevel::Detail), _) => Level::Detail,
        (None, None) => return run(args),
    };
    let print = args.time.is_some();
    let json = args.time_json.clone();
    let recorder = Recorder::install(level, "fixpoint");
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
        args.eliminate_non_cut,
        args.padding,
        args.higher_order_qualifiers,
        args.prune_dead,
        args.random_seed,
    ];
    for o in overrides.into_iter().flatten() {
        task.options.set(o);
    }
    let timeout = args.timeout.map(Duration::from_secs);
    let seed = task.options.random_seed;
    let start = timer(Level::Phase, "start-solver");
    let failed = match (args.solver, args.api) {
        (solver, false) => {
            let dialect = match solver {
                SolverName::Z3 => Dialect::Z3,
                SolverName::Cvc5 => Dialect::Cvc5,
            };
            let config = ProcessConfig {
                path: args.solver_path,
                timeout,
                seed,
                transcript: args.transcript,
                ..ProcessConfig::new(dialect)
            };
            start_process(&config)
                .map_err(EncodeError::from)
                .and_then(|s| verify_and_stop(&task, start, s))
        }
        #[cfg(feature = "z3-api")]
        (SolverName::Z3, true) => fixpoint_smt::Z3Cx::with(|cx| {
            let s = fixpoint_smt::Z3Solver::new(cx, timeout, seed)?;
            verify_and_stop(&task, start, s)
        }),
        #[cfg(feature = "cvc5-api")]
        (SolverName::Cvc5, true) => fixpoint_smt::Cvc5Cx::with(|cx| {
            let s = fixpoint_smt::Cvc5Solver::new(cx, timeout, seed)?;
            verify_and_stop(&task, start, s)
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
    if enabled(Level::Phase) {
        solver.wait_ready()?;
    }
    Ok(solver)
}

/// Solves `task` in `solver`, which has nothing declared yet, with [`verify_task`], then stops `solver`. `start`
/// times the solver's start, and ends here.
fn verify_and_stop<S: Solver>(
    task: &Task,
    start: Timer,
    mut solver: S,
) -> Result<Vec<String>, EncodeError> {
    drop(start);
    let failed = verify_task(task, &mut solver);
    time(Level::Phase, "stop-solver", || drop(solver));
    failed
}

/// Solves `task` in `solver`, which has nothing declared yet. Returns how each head that doesn't hold is named: by its
/// tag, or by its position among the heads if it has none.
fn verify_task<S: Solver>(task: &Task, solver: &mut S) -> Result<Vec<String>, EncodeError> {
    let (mut encoder, assertions) = ArenaEncoder::new(task, solver.cx())?;
    for a in assertions {
        solver.assert(a)?;
    }
    let c = &task.constraint;
    let outcome = verify(
        &task.arena,
        c,
        &task.qualifiers,
        &task.options.config(),
        solver,
        &mut encoder,
    )?;
    let names = outcome.failed.iter().map(|&h| match &c.head(h).tag {
        Some(tag) => tag.to_string(),
        None => format!("head {}", h.index()),
    });
    Ok(names.collect())
}
