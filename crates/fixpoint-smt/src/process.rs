//! [`ProcessSolver`]: a [`Solver`] that runs z3 or cvc5 as a child process and talks SMT-LIB 2.6 to it.
//!
//! Commands are buffered and sent when an answer is needed, at a check or a batch of them. Other commands print nothing
//! (`:print-success` is off), except an error, so an error is read before the answer of the next check, and is
//! reported there; that is also where an ill-sorted term, which [`TermArena`] doesn't check, fails.
//! z3 goes on after an error and cvc5 exits; either way, the solver fails every call after one that failed.
//!
//! Declarations made through [`Solver::cx`] are sent before the next command. With `:global-declarations true`,
//! declarations and the names of shared terms ([`Names`]) survive `pop`, so each is sent once per session.

use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use crate::solver::{SatResult, Scopes, Solver, millis};
use crate::watchdog::Watchdog;
use crate::{Error, Names, Result, TermArena, TermId};

/// How many bytes of a batch of checks are sent before reading their answers. It is less than what a pipe holds, so
/// that sending them doesn't wait for the solver to read.
const BATCH: usize = 1 << 15;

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
    fn preamble(self, timeout: Option<Duration>, seed: Option<u32>) -> String {
        let (options, limit, seed_option, logic) = match self {
            Dialect::Z3 => (
                "(set-option :auto-config false)\n(set-option :smt.mbqi false)\n",
                "timeout",
                // z3 accepts the standard `:random-seed`, but it doesn't change the seed of the SMT solver.
                "smt.random_seed",
                "",
            ),
            // Without a logic, cvc5 warns on stderr, and then enables every theory.
            Dialect::Cvc5 => ("", "tlimit-per", "seed", "(set-logic ALL)\n"),
        };
        let limit = timeout.map_or(String::new(), |t| {
            format!("(set-option :{limit} {})\n", millis(t))
        });
        let seed = seed.map_or(String::new(), |s| {
            format!("(set-option :{seed_option} {s})\n")
        });
        format!("{options}(set-option :global-declarations true)\n{limit}{seed}{logic}")
    }
}

/// How to start a [`ProcessSolver`].
#[derive(Clone, Debug)]
pub struct ProcessConfig {
    /// The solver.
    pub dialect: Dialect,
    /// Its binary; by default, the dialect's name, looked up in `PATH`.
    pub path: Option<PathBuf>,
    /// The solver gives up on a check after this long, and answers `unknown`. Nothing enforces it if the solver doesn't:
    /// that is what [`Solver::set_time_limit`] is for.
    pub timeout: Option<Duration>,
    /// The seed of the solver's random choices; by default, the solver's own.
    pub seed: Option<u32>,
    /// A file that gets every command sent, and the solver's answers as comments.
    pub transcript: Option<PathBuf>,
}

impl ProcessConfig {
    /// The binary of `dialect` in `PATH`, without timeout, seed or transcript.
    pub fn new(dialect: Dialect) -> Self {
        ProcessConfig {
            dialect,
            path: None,
            timeout: None,
            seed: None,
            transcript: None,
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
    /// Commands not sent yet.
    buf: Vec<u8>,
    process: Process,
    time_limit: Option<Watchdog>,
    transcript: Option<BufWriter<File>>,
    failed: bool,
}

impl ProcessSolver {
    /// Starts the solver of `config`, with an empty arena of its dialect.
    pub fn new(config: &ProcessConfig) -> Result<Self> {
        let arena = TermArena::new(config.dialect);
        let transcript = config.transcript.as_ref().map(File::create).transpose()?;
        let solver = config.dialect.name();
        let path = config.path.clone().unwrap_or_else(|| solver.into());
        let process = Process::spawn(solver, &path, config.dialect.args()).map_err(|source| {
            let path = path.clone();
            Error::Spawn {
                solver,
                path,
                source,
            }
        })?;
        Ok(ProcessSolver {
            arena,
            names: Names::default(),
            sent: 0,
            scopes: Scopes::default(),
            buf: config
                .dialect
                .preamble(config.timeout, config.seed)
                .into_bytes(),
            process,
            time_limit: None,
            transcript: transcript.map(BufWriter::new),
            failed: false,
        })
    }

    /// Waits until the solver answers, having sent it the commands buffered so far. Commands are sent only at a check,
    /// so without this the solver's start is counted in the first one: this is for timing it apart.
    pub fn wait_ready(&mut self) -> Result<()> {
        self.run(|s| {
            s.buf.extend_from_slice(b"(get-info :name)\n");
            s.answer().map(drop)
        })
    }

    /// Runs `f`, which talks to the solver; after an error, every call fails.
    fn run<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.failed {
            return Err(Error::Failed(self.process.solver));
        }
        let r = self.in_time().and_then(|()| f(self));
        self.failed = r.is_err();
        // A solver killed for its time limit fails in other ways too, e.g. it exits.
        r.map_err(|e| self.in_time().err().unwrap_or(e))
    }

    /// An error if the time limit was reached.
    fn in_time(&self) -> Result<()> {
        self.time_limit.as_ref().map_or(Ok(()), Watchdog::check)
    }

    /// Buffers the declarations not sent yet.
    fn declare(&mut self) -> Result<()> {
        self.sent = self
            .arena
            .write_decls(&mut self.buf, self.sent, &mut self.names)?;
        Ok(())
    }

    /// Buffers `(cmd (t..))`, after the declarations it may need.
    fn command(&mut self, cmd: &str, ts: &[TermId]) -> Result<()> {
        self.declare()?;
        write!(self.buf, "({cmd} (")?;
        for (i, &t) in ts.iter().enumerate() {
            self.buf.extend_from_slice(if i == 0 { b"" } else { b" " });
            self.arena.write_term(&mut self.buf, t, &mut self.names)?;
        }
        Ok(self.buf.write_all(b"))\n")?)
    }

    /// Sends the buffered commands, and reads the answer to the last one: its text and its tokens.
    fn answer(&mut self) -> Result<(String, Vec<Token>)> {
        self.send()?;
        self.read_answer()
    }

    /// Sends the buffered commands.
    fn send(&mut self) -> Result<()> {
        if let Some(t) = &mut self.transcript {
            t.write_all(&self.buf)?;
            t.flush()?;
        }
        self.process.send(&self.buf);
        self.buf.clear();
        Ok(())
    }

    /// Reads the next answer: its text and its tokens.
    fn read_answer(&mut self) -> Result<(String, Vec<Token>)> {
        let mut text = String::new();
        loop {
            let line = self.process.line()?;
            if let Some(t) = &mut self.transcript {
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

/// What can happen while an answer is waited for.
enum Event {
    /// The process wrote a line to its stdout.
    Line(String),
    /// The process closed its stdout.
    Closed,
    /// The time limit was reached, and the process was killed. Its stdout may stay open, if it started other processes.
    Killed,
}

/// Locks `child`. Nothing that could be left half done runs with the lock held, so a poisoned one is fine.
fn lock(child: &Mutex<Child>) -> MutexGuard<'_, Child> {
    child.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A solver process: its stdin, its stdout as lines, read on a thread, and the end of its stderr, drained on
/// another. It is killed when dropped.
struct Process {
    solver: &'static str,
    /// Shared with the watchdog, which kills it.
    child: Arc<Mutex<Child>>,
    stdin: ChildStdin,
    /// What the threads tell us, and where they send it.
    events: Receiver<Event>,
    sender: Sender<Event>,
    /// Returns the end of stderr.
    stderr: Option<JoinHandle<Vec<u8>>>,
}

impl Process {
    fn spawn(solver: &'static str, path: &Path, args: &[&str]) -> std::io::Result<Self> {
        let mut child = Command::new(path)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let stdin = child.stdin.take().expect("stdin is piped");
        let stdout = child.stdout.take().expect("stdout is piped");
        let stderr = child.stderr.take().expect("stderr is piped");
        let (sender, events) = mpsc::channel();
        let tx = sender.clone();
        thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if tx.send(Event::Line(line)).is_err() {
                    return;
                }
            }
            let _ = tx.send(Event::Closed);
        });
        let stderr = Some(thread::spawn(move || drain(stderr)));
        Ok(Process {
            solver,
            child: Arc::new(Mutex::new(child)),
            stdin,
            events,
            sender,
            stderr,
        })
    }

    /// Writes `bytes` to stdin.
    fn send(&mut self, bytes: &[u8]) {
        if self
            .stdin
            .write_all(bytes)
            .and_then(|()| self.stdin.flush())
            .is_err()
        {
            // The process has probably exited; reading reports why.
            let _ = lock(&self.child).kill();
        }
    }

    /// Starts a watchdog that kills the process after `limit`.
    fn kill_after(&self, limit: Duration) -> Watchdog {
        let child = Arc::clone(&self.child);
        let mut sender = Some(self.sender.clone());
        Watchdog::start(limit, move || {
            if let Some(sender) = sender.take() {
                let _ = lock(&child).kill();
                let _ = sender.send(Event::Killed);
            }
        })
    }

    /// The next line of stdout.
    fn line(&mut self) -> Result<String> {
        match self.events.recv() {
            Ok(Event::Line(line)) => Ok(line),
            Ok(Event::Closed) => Err(self.exited()),
            // `ProcessSolver::run` reports the time limit instead. We hold a sender, so the channel is never closed.
            Ok(Event::Killed) | Err(_) => Err(Error::Failed(self.solver)),
        }
    }

    /// The error for a process that closed its stdout, after it is reaped.
    fn exited(&mut self) -> Error {
        let mut child = lock(&self.child);
        let _ = child.kill();
        let status = child
            .wait()
            .map_or_else(|e| e.to_string(), |s| s.to_string());
        drop(child);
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

impl Drop for Process {
    fn drop(&mut self) {
        let mut child = lock(&self.child);
        let _ = child.kill();
        let _ = child.wait();
    }
}

impl Solver for ProcessSolver {
    type Cx = TermArena;

    fn set_time_limit(&mut self, limit: Option<Duration>) -> Result<()> {
        self.time_limit = limit.map(|l| self.process.kill_after(l));
        Ok(())
    }

    fn cx(&mut self) -> &mut TermArena {
        &mut self.arena
    }

    fn push(&mut self) -> Result<()> {
        self.run(|s| {
            s.declare()?;
            s.scopes.push();
            Ok(s.buf.write_all(b"(push 1)\n")?)
        })
    }

    fn pop(&mut self) -> Result<()> {
        self.scopes.pop()?;
        self.run(|s| Ok(s.buf.write_all(b"(pop 1)\n")?))
    }

    fn assert(&mut self, t: TermId) -> Result<()> {
        self.run(|s| {
            s.declare()?;
            s.arena.write_assert(&mut s.buf, t, &mut s.names)
        })
    }

    fn check_assuming(&mut self, assumptions: &[TermId]) -> Result<SatResult> {
        self.run(|s| {
            s.command("check-sat-assuming", assumptions)?;
            s.send()?;
            s.read_result()
        })
    }

    fn check_assuming_batch(&mut self, assumptions: &[TermId]) -> Result<Vec<SatResult>> {
        self.run(|s| {
            let mut results = Vec::with_capacity(assumptions.len());
            for (i, &t) in assumptions.iter().enumerate() {
                s.command("check-sat-assuming", &[t])?;
                if s.buf.len() >= BATCH || i + 1 == assumptions.len() {
                    s.send()?;
                    while results.len() <= i {
                        results.push(s.read_result()?);
                    }
                }
            }
            Ok(results)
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

    use proptest::prelude::*;

    use super::*;
    use crate::test_util::random::{self, Gen, check_random};
    use crate::test_util::{
        answers, assert_problem, check_limit_in_check, check_limit_lifted, check_limit_when_idle,
        check_problem, check_solver, hard, process,
    };
    use crate::{Lit, SmtContext};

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

    /// A check that reaches the solver's timeout is `unknown`.
    #[test]
    fn solver_timeout() {
        for d in DIALECTS {
            let config = ProcessConfig {
                timeout: Some(Duration::from_millis(100)),
                ..ProcessConfig::new(d)
            };
            let mut s = ProcessSolver::new(&config).unwrap();
            let t = hard(s.cx()).unwrap();
            assert_eq!(s.check_assuming(&[t]).unwrap(), SatResult::Unknown, "{d:?}");
        }
    }

    #[test]
    fn time_limit() {
        for d in DIALECTS {
            let new = || ProcessSolver::new(&ProcessConfig::new(d)).unwrap();
            check_limit_in_check(&mut new());
            check_limit_when_idle(&mut new());
            check_limit_lifted(&mut new());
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

    /// A limit of 50ms, which `s` reaches in `f`.
    fn reaches_limit<T: std::fmt::Debug>(
        s: &mut ProcessSolver,
        f: impl FnOnce(&mut ProcessSolver) -> Result<T>,
    ) {
        let limit = Duration::from_millis(50);
        s.set_time_limit(Some(limit)).unwrap();
        let e = f(s).unwrap_err();
        assert!(matches!(e, Error::Timeout(l) if l == limit), "{e}");
        assert!(matches!(s.check(), Err(Error::Failed(_))));
    }

    /// A solver that doesn't answer is killed at the time limit.
    #[test]
    fn hangs() {
        let mut s = fake("hangs", "exec sleep 100");
        reaches_limit(&mut s, |s| s.check());
        assert_eq!(
            lock(&s.process.child).wait().unwrap().to_string(),
            "signal: 9 (SIGKILL)"
        );
    }

    /// So is one that doesn't read what is sent, which is more than what a pipe holds.
    #[test]
    fn hangs_in_send() {
        let mut s = fake("hangs-in-send", "exec sleep 100");
        let t = s.cx().lit(Lit::bool(true)).unwrap();
        (0..20_000).for_each(|_| s.assert(t).unwrap());
        reaches_limit(&mut s, |s| s.check());
    }

    /// We don't wait for a process the solver started, which keeps its stdout open.
    #[test]
    fn hangs_in_child() {
        let mut s = fake("hangs-in-child", "sleep 5; exit 0");
        let start = std::time::Instant::now();
        reaches_limit(&mut s, |s| s.check());
        assert!(start.elapsed() < Duration::from_secs(4));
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
