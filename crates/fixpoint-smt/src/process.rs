//! [`ProcessSolver`]: a [`Solver`] that runs z3 or cvc5 as a child process and talks SMT-LIB 2.6 to it.
//!
//! Commands are sent as they are made, through a small buffer, so that the solver works on them while we make the next
//! ones. Its answers are read on a thread of their own, as soon as it writes them: it never blocks on writing an answer,
//! so it always gets to read the next command, and sending never blocks for good. An answer is waited for only once every
//! command is sent.
//!
//! Commands other than checks print nothing (`:print-success` is off), except an error, so an error is read before the
//! answer of the next check, and is reported there; that is also where an ill-sorted term, which [`TermArena`] doesn't
//! check, fails.
//! z3 goes on after an error and cvc5 exits; either way, the solver fails every call after one that failed.
//!
//! Declarations made through [`Solver::cx`] are sent before the next command. With `:global-declarations true`,
//! declarations and the names of shared terms ([`Names`]) survive `pop`, so each is sent once per session.

use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdin, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};

use crate::solver::{SatResult, Scopes, Solver};
use crate::{Error, Names, Result, TermArena, TermId};

/// The size of the buffer of commands: small, so that the solver gets them early.
const COMMANDS: usize = 1 << 10;

/// How much of a solver's stderr is kept, from the end, for the error when it exits.
const STDERR_TAIL: usize = 4096;

/// The solver a process runs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dialect {
    /// z3.
    Z3,
    /// cvc5.
    Cvc5,
}

impl Dialect {
    /// The solver's name, which is also the default name of its binary.
    pub fn name(self) -> &'static str {
        match self {
            Dialect::Z3 => "z3",
            Dialect::Cvc5 => "cvc5",
        }
    }

    /// The command-line arguments. cvc5 needs `arrays-exp` for constant arrays and `dt-nested-rec` for
    /// nested-recursive datatypes. `decision=internal` is much faster on chains of Boolean guards
    /// (`experiments/03-elim-encoding`).
    fn args(self) -> &'static [&'static str] {
        match self {
            Dialect::Z3 => &["-smt2", "-in"],
            Dialect::Cvc5 => &[
                "-L",
                "smtlib2",
                "--incremental",
                "--arrays-exp",
                "--term-db-mode=relevant",
                "--decision=internal",
                "--dt-nested-rec",
            ],
        }
    }

    /// The commands that start a session.
    fn preamble(self, seed: Option<u32>) -> String {
        let (options, seed_option, logic) = match self {
            Dialect::Z3 => (
                "(set-option :auto-config false)\n(set-option :smt.mbqi false)\n",
                // z3 accepts the standard `:random-seed`, but it doesn't change the seed of the SMT solver.
                "smt.random_seed",
                "",
            ),
            // Without a logic, cvc5 warns on stderr, and then enables every theory.
            Dialect::Cvc5 => ("", "seed", "(set-logic ALL)\n"),
        };
        let seed = seed.map_or(String::new(), |s| {
            format!("(set-option :{seed_option} {s})\n")
        });
        format!("{options}(set-option :global-declarations true)\n{seed}{logic}")
    }
}

/// How to start a [`ProcessSolver`].
#[derive(Clone, Debug)]
pub struct ProcessConfig {
    /// The solver.
    pub dialect: Dialect,
    /// Its binary; by default, the dialect's name, looked up in `PATH`.
    pub path: Option<PathBuf>,
    /// The seed of the solver's random choices; by default, the solver's own.
    pub seed: Option<u32>,
    /// A file that gets every command sent, and the solver's answers as comments.
    pub transcript: Option<PathBuf>,
    /// Whether to send all the checks of a batch ([`Solver::check_assuming_batch`]) before waiting for the answers. If
    /// not, waits for each answer before sending the next check. By default, `true`.
    pub batch_checks: bool,
}

impl ProcessConfig {
    /// The binary of `dialect` in `PATH`, without seed or transcript, with the checks of a batch sent together.
    pub fn new(dialect: Dialect) -> Self {
        ProcessConfig {
            dialect,
            path: None,
            seed: None,
            transcript: None,
            batch_checks: true,
        }
    }
}

/// A solver process, with the [`TermArena`] its terms are built in.
pub struct ProcessSolver {
    arena: TermArena,
    names: Names,
    /// The number of declarations of `arena` sent.
    sent: usize,
    scopes: Scopes,
    process: Process,
    /// Whether to send all the checks of a batch before waiting for the answers.
    batch_checks: bool,
    failed: bool,
}

impl ProcessSolver {
    /// Starts the solver of `config`, with an empty arena of its dialect.
    pub fn new(config: &ProcessConfig) -> Result<Self> {
        let arena = TermArena::new(config.dialect);
        let transcript = config.transcript.as_ref().map(File::create).transpose()?;
        let solver = config.dialect.name();
        let path = config.path.clone().unwrap_or_else(|| solver.into());
        let args = config.dialect.args();
        let mut process = Process::spawn(solver, &path, args, transcript).map_err(|source| {
            let path = path.clone();
            Error::Spawn {
                solver,
                path,
                source,
            }
        })?;
        process.write_all(config.dialect.preamble(config.seed).as_bytes())?;
        Ok(ProcessSolver {
            arena,
            names: Names::default(),
            sent: 0,
            scopes: Scopes::default(),
            process,
            batch_checks: config.batch_checks,
            failed: false,
        })
    }

    /// Waits until the solver answers, to time its start apart from the first check.
    pub fn wait_ready(&mut self) -> Result<()> {
        self.run(|s| {
            s.process.write_all(b"(get-info :name)\n")?;
            s.read_answer().map(drop)
        })
    }

    /// Runs `f`, which talks to the solver; after an error, every call fails.
    fn run<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.failed {
            return Err(Error::Failed(self.process.solver));
        }
        let r = f(self);
        self.failed = r.is_err();
        r
    }

    /// Sends the declarations not sent yet.
    fn declare(&mut self) -> Result<()> {
        self.sent = self
            .arena
            .write_decls(&mut self.process, self.sent, &mut self.names)?;
        Ok(())
    }

    /// Sends `(cmd (t..))`, after the declarations it may need.
    fn command(&mut self, cmd: &str, ts: &[TermId]) -> Result<()> {
        self.declare()?;
        write!(self.process, "({cmd} (")?;
        for (i, &t) in ts.iter().enumerate() {
            self.process.write_all(if i == 0 { b"" } else { b" " })?;
            self.arena
                .write_term(&mut self.process, t, &mut self.names)?;
        }
        Ok(self.process.write_all(b"))\n")?)
    }

    /// Waits for the next answer, once every command is sent: its text and its tokens.
    fn read_answer(&mut self) -> Result<(String, Vec<Token>)> {
        self.process.flush()?;
        let mut text = String::new();
        loop {
            let line = self.process.line()?;
            if let Some(t) = &mut self.process.transcript {
                writeln!(t, "; {line}")?;
                t.flush()?;
            }
            text = text + &line + "\n";
            match tokens(&text) {
                Some(tokens) if !tokens.is_empty() && depth(&tokens) <= 0 => {
                    return self.parsed(text, tokens);
                }
                _ => {}
            }
        }
    }

    /// A whole answer, unless it is an error.
    fn parsed(&self, text: String, tokens: Vec<Token>) -> Result<(String, Vec<Token>)> {
        match error_message(&tokens) {
            Some(message) => Err(Error::Reported {
                solver: self.process.solver,
                message,
            }),
            None => Ok((text, tokens)),
        }
    }

    /// Reads the answer to a check.
    fn read_result(&mut self) -> Result<SatResult> {
        let (text, tokens) = self.read_answer()?;
        match &tokens[..] {
            [Token::Atom(a)] if a == "sat" => Ok(SatResult::Sat),
            [Token::Atom(a)] if a == "unsat" => Ok(SatResult::Unsat),
            [Token::Atom(a)] if a == "unknown" => Ok(SatResult::Unknown),
            _ => Err(self.unexpected(text)),
        }
    }

    fn unexpected(&self, answer: String) -> Error {
        Error::Answer {
            solver: self.process.solver,
            answer,
        }
    }
}

/// A solver process. Writing to it sends it commands. Its stdout and its stderr are read on a thread each. It is killed
/// when dropped.
struct Process {
    solver: &'static str,
    /// Shared with the interrupters. It is locked only to kill the process, or to wait for it once it is killed.
    child: Arc<Mutex<Child>>,
    stdin: BufWriter<ChildStdin>,
    /// The lines of stdout, until it is closed.
    lines: Receiver<String>,
    /// Returns the end of stderr.
    stderr: Option<JoinHandle<Vec<u8>>>,
    transcript: Option<BufWriter<File>>,
}

impl Process {
    fn spawn(
        solver: &'static str,
        path: &Path,
        args: &[&str],
        transcript: Option<File>,
    ) -> std::io::Result<Self> {
        let mut child = Command::new(path)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let stdin = child.stdin.take().expect("stdin is piped");
        let stdout = child.stdout.take().expect("stdout is piped");
        let stderr = child.stderr.take().expect("stderr is piped");
        let stderr = Some(thread::spawn(move || drain(stderr)));
        let (tx, lines) = mpsc::channel();
        thread::spawn(move || {
            let mut lines = BufReader::new(stdout).lines().map_while(Result::ok);
            lines.try_for_each(|line| tx.send(line))
        });
        Ok(Process {
            solver,
            child: Arc::new(Mutex::new(child)),
            stdin: BufWriter::with_capacity(COMMANDS, stdin),
            lines,
            stderr,
            transcript: transcript.map(BufWriter::new),
        })
    }

    /// Waits for the next line of stdout.
    fn line(&mut self) -> Result<String> {
        self.lines.recv().map_err(|_| self.exited())
    }

    /// The error for a process that closed its stdout, after it is reaped.
    fn exited(&mut self) -> Error {
        let status = kill_and_wait(&self.child).map_or_else(|e| e.to_string(), |s| s.to_string());
        let stderr = self
            .stderr
            .take()
            .and_then(|h| h.join().ok())
            .unwrap_or_default();
        Error::Exited {
            solver: self.solver,
            status,
            stderr: String::from_utf8_lossy(&stderr).trim().to_string(),
        }
    }
}

impl Write for Process {
    /// Never fails because of the process: if it doesn't take the commands, it has probably exited, and reading its
    /// answer reports why.
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if let Some(t) = &mut self.transcript {
            t.write_all(bytes)?;
        }
        if self.stdin.write_all(bytes).is_err() {
            let _ = lock(&self.child).kill();
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        if let Some(t) = &mut self.transcript {
            t.flush()?;
        }
        if self.stdin.flush().is_err() {
            let _ = lock(&self.child).kill();
        }
        Ok(())
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        let _ = kill_and_wait(&self.child);
    }
}

/// Locks `child`.
fn lock(child: &Mutex<Child>) -> MutexGuard<'_, Child> {
    child.lock().expect("no thread panics with the lock")
}

/// Kills `child`, and reaps it.
fn kill_and_wait(child: &Mutex<Child>) -> std::io::Result<ExitStatus> {
    let mut child = lock(child);
    let _ = child.kill();
    child.wait()
}

impl Solver for ProcessSolver {
    type Cx = TermArena;

    fn cx(&mut self) -> &mut TermArena {
        &mut self.arena
    }

    fn push(&mut self) -> Result<()> {
        self.run(|s| {
            s.declare()?;
            s.scopes.push();
            Ok(s.process.write_all(b"(push 1)\n")?)
        })
    }

    fn pop(&mut self) -> Result<()> {
        self.scopes.pop()?;
        self.run(|s| Ok(s.process.write_all(b"(pop 1)\n")?))
    }

    fn assert(&mut self, t: TermId) -> Result<()> {
        self.run(|s| {
            s.declare()?;
            s.arena.write_assert(&mut s.process, t, &mut s.names)
        })
    }

    fn check_assuming(&mut self, assumptions: &[TermId]) -> Result<SatResult> {
        self.run(|s| {
            s.command("check-sat-assuming", assumptions)?;
            s.read_result()
        })
    }

    fn check_assuming_batch(&mut self, assumptions: &[TermId]) -> Result<Vec<SatResult>> {
        if !self.batch_checks {
            return assumptions
                .iter()
                .map(|&t| self.check_assuming(&[t]))
                .collect();
        }
        self.run(|s| {
            for &t in assumptions {
                s.command("check-sat-assuming", &[t])?;
            }
            assumptions.iter().map(|_| s.read_result()).collect()
        })
    }

    /// Kills the process, which unblocks a call that is reading from it or writing to it.
    fn interrupter(&self) -> Box<dyn Fn() + Send> {
        let child = self.process.child.clone();
        Box::new(move || {
            let _ = lock(&child).kill();
        })
    }
}

/// Reads `stderr` to its end, and returns the last [`STDERR_TAIL`] bytes.
fn drain(mut stderr: ChildStderr) -> Vec<u8> {
    let mut tail = Vec::new();
    let mut chunk = [0; 4096];
    while let Ok(n @ 1..) = stderr.read(&mut chunk) {
        tail.extend_from_slice(&chunk[..n]);
        tail.drain(..tail.len().saturating_sub(STDERR_TAIL));
    }
    tail
}

/// A token of a solver's answer.
#[derive(PartialEq, Debug)]
enum Token {
    Open,
    Close,
    Atom(String),
    /// A string literal, unquoted.
    Str(String),
}

/// The tokens of `text`, or `None` if it ends inside a string literal.
fn tokens(text: &str) -> Option<Vec<Token>> {
    let mut tokens = Vec::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '(' => tokens.push(Token::Open),
            ')' => tokens.push(Token::Close),
            '"' => {
                let mut s = String::new();
                loop {
                    match chars.next()? {
                        // `""` is a quote.
                        '"' if chars.next_if_eq(&'"').is_none() => break,
                        c => s.push(c),
                    }
                }
                tokens.push(Token::Str(s));
            }
            c if c.is_whitespace() => {}
            c => {
                let mut s = c.to_string();
                while let Some(c) = chars.next_if(|&c| !c.is_whitespace() && !"()\"".contains(c)) {
                    s.push(c);
                }
                tokens.push(Token::Atom(s));
            }
        }
    }
    Some(tokens)
}

/// How many more parentheses `tokens` opens than it closes.
fn depth(tokens: &[Token]) -> i64 {
    let delta = |t: &Token| match t {
        Token::Open => 1,
        Token::Close => -1,
        _ => 0,
    };
    tokens.iter().map(delta).sum()
}

/// The message of `(error "message")`.
fn error_message(tokens: &[Token]) -> Option<String> {
    match tokens {
        [Token::Open, Token::Atom(e), Token::Str(m), Token::Close] if e == "error" => {
            Some(m.clone())
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use std::io::ErrorKind;
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;
    use std::time::{Duration, Instant};

    use proptest::prelude::*;

    use super::*;
    use crate::test_util::random::{self, Gen, check_random};
    use crate::test_util::{
        answers, assert_problem, check_problem, check_solver, check_timeout, process,
    };
    use crate::{Lit, SmtContext, with_timeout};

    const DIALECTS: [Dialect; 2] = [Dialect::Z3, Dialect::Cvc5];

    #[test]
    fn same_answers() {
        for d in DIALECTS {
            let mut s = process(d);
            let goals: Vec<_> = assert_problem(&mut s).into_iter().map(|g| g.0).collect();
            check_problem(d, answers(&mut s, &goals));
        }
    }

    proptest! {
        #![proptest_config(random::config())]

        /// z3 and cvc5 agree on random terms where both decide.
        #[test]
        fn same_answers_on_random_terms(roots in random::roots()) {
            let mut s = process(Dialect::Z3);
            let goals = Gen::roots(s.cx(), &roots).map_err(random::fail)?;
            check_random(Dialect::Cvc5, &roots, answers(&mut s, &goals))?;
        }
    }

    #[test]
    fn solver() {
        for d in DIALECTS {
            check_solver(&mut process(d));
        }
    }

    #[test]
    fn timeout() {
        for d in DIALECTS {
            check_timeout(&mut process(d));
        }
    }

    /// Both solvers accept a seed.
    #[test]
    fn seed() {
        for d in DIALECTS {
            let config = ProcessConfig {
                seed: Some(3),
                ..ProcessConfig::new(d)
            };
            let mut s = ProcessSolver::new(&config).unwrap();
            assert_eq!(s.check().unwrap(), SatResult::Sat, "{d:?}");
        }
    }

    #[test]
    fn missing_binary() {
        let config = ProcessConfig {
            path: Some("/nonexistent/z3".into()),
            ..ProcessConfig::new(Dialect::Z3)
        };
        let e = ProcessSolver::new(&config).err().unwrap();
        assert!(matches!(e, Error::Spawn { .. }), "{e}");
        assert!(
            e.to_string()
                .starts_with("cannot start z3 (`/nonexistent/z3`): "),
            "{e}"
        );
    }

    /// An ill-sorted term is an error at the next check; the solver fails every call after.
    #[test]
    fn ill_sorted() {
        for d in DIALECTS {
            let mut s = process(d);
            let int = s.cx().int_sort().unwrap();
            let x = s.cx().declare_const("x", int).unwrap();
            let t = s.cx().and(&[x, x]).unwrap();
            s.assert(t).unwrap();
            let e = s.check().unwrap_err();
            assert!(matches!(e, Error::Reported { .. }), "{d:?}: {e}");
            assert!(matches!(s.check(), Err(Error::Failed(_))), "{d:?}");
        }
    }

    /// A batch gives the same answers if its checks are sent one at a time.
    #[test]
    fn unbatched() {
        for d in DIALECTS {
            let config = ProcessConfig {
                batch_checks: false,
                ..ProcessConfig::new(d)
            };
            let mut s = ProcessSolver::new(&config).unwrap();
            let yes = s.cx().lit(Lit::bool(true)).unwrap();
            let no = s.cx().lit(Lit::bool(false)).unwrap();
            let results = s.check_assuming_batch(&[yes, no, yes]).unwrap();
            assert_eq!(
                results,
                [SatResult::Sat, SatResult::Unsat, SatResult::Sat],
                "{d:?}"
            );
        }
    }

    /// More answers than a pipe holds, to one batch, don't block the solver and us on each other.
    #[test]
    fn many_answers() {
        for d in DIALECTS {
            let mut s = process(d);
            let t = s.cx().lit(Lit::bool(true)).unwrap();
            let results = s.check_assuming_batch(&[t; 20_000]).unwrap();
            assert_eq!(results, [SatResult::Sat; 20_000], "{d:?}");
        }
    }

    /// Neither do more errors than a pipe holds.
    #[test]
    fn many_errors() {
        for d in DIALECTS {
            let mut s = process(d);
            let one = s.cx().lit(Lit::int(1)).unwrap();
            for _ in 0..20_000 {
                s.assert(one).unwrap();
            }
            let e = s.check().unwrap_err();
            assert!(matches!(e, Error::Reported { .. }), "{d:?}: {e}");
        }
    }

    #[test]
    fn killed() {
        for d in DIALECTS {
            let mut s = process(d);
            assert_eq!(s.check().unwrap(), SatResult::Sat);
            lock(&s.process.child).kill().unwrap();
            let e = s.check().unwrap_err();
            assert!(matches!(e, Error::Exited { .. }), "{d:?}: {e}");
            assert!(e.to_string().contains("signal: 9"), "{e}");
        }
    }

    /// A path for a file `name` in a directory of this test run.
    fn temp(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("fixpoint-smt-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        dir.join(name)
    }

    /// An executable shell script `body`, as a solver binary.
    fn fake_solver(name: &str, body: &str) -> PathBuf {
        let path = temp(name);
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    fn fake(name: &str, body: &str) -> ProcessSolver {
        let config = ProcessConfig {
            path: Some(fake_solver(name, body)),
            ..ProcessConfig::new(Dialect::Z3)
        };
        loop {
            // Until it execs, a process another test forks holds the script open for writing.
            match ProcessSolver::new(&config) {
                Err(Error::Spawn { source, .. })
                    if source.kind() == ErrorKind::ExecutableFileBusy => {}
                r => return r.unwrap(),
            }
        }
    }

    #[test]
    fn exits_with_stderr() {
        let mut s = fake("exits", "echo oops >&2; exit 3");
        let e = s.check().unwrap_err().to_string();
        assert_eq!(e, r#"z3 exited (exit status: 3); stderr: "oops""#);
    }

    /// A timeout stops a call blocked sending commands, to a solver that doesn't read them.
    #[test]
    fn timeout_while_sending() {
        let mut s = fake("doesnt-read", "exec sleep 100");
        let t = s.cx().lit(Lit::bool(true)).unwrap();
        // More than a pipe holds.
        let start = Instant::now();
        let r = with_timeout(&mut s, Some(Duration::from_millis(50)), |s| {
            for _ in 0..20_000 {
                s.assert(t)?;
            }
            s.check()
        });
        assert!(matches!(r, Err(Error::Timeout(_))), "{r:?}");
        assert!(start.elapsed() < Duration::from_secs(20));
    }

    #[test]
    fn unexpected_answer() {
        let mut s = fake("garbage", "echo '(sat)'; exec sleep 100");
        let e = s.check().unwrap_err().to_string();
        assert_eq!(e, "unexpected answer from z3: `(sat)\n`");
    }

    #[test]
    fn transcript() {
        let path = temp("transcript.smt2");
        let config = ProcessConfig {
            transcript: Some(path.clone()),
            ..ProcessConfig::new(Dialect::Z3)
        };
        let mut s = ProcessSolver::new(&config).unwrap();
        let t = s.cx().lit(Lit::bool(true)).unwrap();
        s.assert(t).unwrap();
        assert_eq!(s.check().unwrap(), SatResult::Sat);
        let text = std::fs::read_to_string(Path::new(&path)).unwrap();
        assert!(
            text.ends_with("(assert true)\n(check-sat-assuming ())\n; sat\n"),
            "{text}"
        );
    }

    #[test]
    fn answers_are_read() {
        let error = tokens("(error \"line 1: \"\"x\"\" (is) bad\")").unwrap();
        assert_eq!(error_message(&error).unwrap(), "line 1: \"x\" (is) bad");
        assert_eq!(tokens("(error \"unterminated"), None);
    }
}
