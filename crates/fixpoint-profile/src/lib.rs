//! Timing the phases of fixpoint-rs: nested timers whose times are added up, per path of names, in a tree of the
//! current thread.
//!
//! A client installs a [`Recorder`] at a [`Level`], runs the code to time, and takes the [`Profile`] from it. Each
//! [`timer`] made while the recorder is installed, at a level it records, adds its time to the node of the tree at
//! the path of the timers open around it, and counts one entry. Without a recorder, or at a level it doesn't
//! record, a timer does nothing.
//!
//! The times are summed, not logged, and each recorded timer reads the clock twice, some tens of nanoseconds: time
//! phases and solver calls, not inner loops.

use std::cell::RefCell;
use std::fmt;
use std::marker::PhantomData;
use std::time::{Duration, Instant};

#[cfg(test)]
mod tests;

/// How fine the timers are. A recorder at a level records the timers at that level and at the coarser ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    /// The phases of solving: parsing, elaborating, partitioning, the fixpoint, the check.
    Phase,
    /// The steps inside the phases: each weakening of a head, each query to the solver.
    Detail,
}

/// A node of the tree a recorder fills.
struct Node {
    name: &'static str,
    total: Duration,
    count: u64,
    /// Indices in [`Tree::nodes`], in the order they were first entered.
    children: Vec<usize>,
}

/// The tree an installed recorder fills.
struct Tree {
    level: Level,
    /// The root is the first.
    nodes: Vec<Node>,
    /// The nodes of the open timers, the root first.
    open: Vec<usize>,
}

thread_local! {
    static TREE: RefCell<Option<Tree>> = const { RefCell::new(None) };
}

impl Node {
    fn new(name: &'static str) -> Node {
        Node {
            name,
            total: Duration::ZERO,
            count: 0,
            children: Vec::new(),
        }
    }
}

impl Tree {
    /// Opens the child `name` of the innermost open node, made if it isn't there. Returns its index.
    fn open(&mut self, name: &'static str) -> usize {
        let parent = *self.open.last().expect("the root is open");
        let nodes = &self.nodes;
        let found = nodes[parent]
            .children
            .iter()
            .find(|&&c| nodes[c].name == name);
        let child = match found {
            Some(&c) => c,
            None => {
                let c = self.nodes.len();
                self.nodes.push(Node::new(name));
                self.nodes[parent].children.push(c);
                c
            }
        };
        self.open.push(child);
        child
    }

    /// Closes `node`, the innermost open one, adding `elapsed` to its time.
    fn close(&mut self, node: usize, elapsed: Duration) {
        let top = self.open.pop();
        debug_assert_eq!(
            top,
            Some(node),
            "timers end in the reverse order they start"
        );
        self.nodes[node].total += elapsed;
        self.nodes[node].count += 1;
    }

    /// The profile of the subtree at `node`.
    fn profile(&self, node: usize) -> Profile {
        let n = &self.nodes[node];
        Profile {
            name: n.name,
            total: n.total,
            count: n.count,
            children: n.children.iter().map(|&c| self.profile(c)).collect(),
        }
    }
}

/// Times the code from its start to its drop, if the installed recorder records its level. Not `Send`: it belongs
/// to its thread's recorder.
#[must_use = "a timer times the code until it is dropped"]
pub struct Timer {
    /// The node it adds to and when it started, if it is recorded.
    recorded: Option<(usize, Instant)>,
    not_send: PhantomData<*const ()>,
}

/// Starts a timer named `name` at `level`, nested in the timers open on this thread.
pub fn timer(level: Level, name: &'static str) -> Timer {
    let node = TREE.with_borrow_mut(|tree| match tree {
        Some(tree) if level <= tree.level => Some(tree.open(name)),
        _ => None,
    });
    Timer {
        recorded: node.map(|n| (n, Instant::now())),
        not_send: PhantomData,
    }
}

/// Whether the recorder installed on this thread records the timers at `level`: to do, only when timing, what
/// makes the times right.
pub fn enabled(level: Level) -> bool {
    TREE.with_borrow(|tree| tree.as_ref().is_some_and(|t| level <= t.level))
}

/// Runs `f` in a timer named `name` at `level`.
pub fn time<R>(level: Level, name: &'static str, f: impl FnOnce() -> R) -> R {
    let _t = timer(level, name);
    f()
}

impl Drop for Timer {
    fn drop(&mut self) {
        let Some((node, start)) = self.recorded else {
            return;
        };
        let elapsed = start.elapsed();
        // The recorder is gone only if it was dropped first, unwinding a panic.
        TREE.with_borrow_mut(|tree| {
            if let Some(tree) = tree {
                tree.close(node, elapsed);
            }
        });
    }
}

/// Records the timers of this thread while it is installed. Not `Send`.
#[must_use = "a recorder is uninstalled when it is dropped"]
pub struct Recorder {
    start: Instant,
    not_send: PhantomData<*const ()>,
}

impl Recorder {
    /// Installs a recorder on this thread that records the timers at `level` and the coarser ones, under a root
    /// named `name` that times the recorder itself.
    ///
    /// # Panics
    ///
    /// If a recorder is already installed on this thread.
    pub fn install(level: Level, name: &'static str) -> Recorder {
        TREE.with_borrow_mut(|tree| {
            assert!(
                tree.is_none(),
                "a recorder is already installed on this thread"
            );
            *tree = Some(Tree {
                level,
                nodes: vec![Node::new(name)],
                open: vec![0],
            });
        });
        Recorder {
            start: Instant::now(),
            not_send: PhantomData,
        }
    }

    /// Uninstalls the recorder, and returns the times it recorded.
    ///
    /// # Panics
    ///
    /// If a timer it records is still open.
    pub fn finish(self) -> Profile {
        let elapsed = self.start.elapsed();
        let mut tree = TREE.take().expect("the recorder is installed");
        assert_eq!(tree.open, [0], "every timer has ended");
        tree.close(0, elapsed);
        tree.profile(0)
    }
}

impl Drop for Recorder {
    fn drop(&mut self) {
        TREE.take();
    }
}

/// The times of a timer, summed over its entries, and those of the timers nested in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The timer's name.
    pub name: &'static str,
    /// The time from the start of each entry to its end, added up.
    pub total: Duration,
    /// How many times it was entered.
    pub count: u64,
    /// The timers nested in it, in the order they were first entered.
    pub children: Vec<Profile>,
}

/// The text leaves out the timers whose total is under the root's divided by this: under 1%.
const SHOWN: u32 = 100;

impl Profile {
    /// Returns its time outside its children's.
    pub fn self_time(&self) -> Duration {
        let children = self.children.iter().map(|c| c.total).sum();
        self.total.saturating_sub(children)
    }

    /// Returns it as a JSON object, with the times in seconds:
    /// `{"name": .., "total": .., "self": .., "count": .., "children": [..]}`.
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out);
        out
    }

    fn write_json(&self, out: &mut String) {
        out.push_str("{\"name\":");
        write_json_str(self.name, out);
        let total = self.total.as_secs_f64();
        let own = self.self_time().as_secs_f64();
        out.push_str(&format!(
            ",\"total\":{total},\"self\":{own},\"count\":{},\"children\":[",
            self.count
        ));
        for (i, c) in self.children.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            c.write_json(out);
        }
        out.push_str("]}");
    }

    /// Writes its row, indented by `depth`, and its children's, leaving out those whose total is under `cutoff`.
    fn write_rows(
        &self,
        depth: usize,
        cutoff: Duration,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        let total = self.total.as_secs_f64() * 1000.0;
        let own = self.self_time().as_secs_f64() * 1000.0;
        let indent = 2 * depth;
        writeln!(
            f,
            "{total:10.3} {own:10.3} {:>9}  {:indent$}{}",
            self.count, "", self.name
        )?;
        for c in self.children.iter().filter(|c| c.total >= cutoff) {
            c.write_rows(depth + 1, cutoff, f)?;
        }
        Ok(())
    }
}

/// Writes `s` as a JSON string.
fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A table of the tree, one row a timer, nested under a header: its total and self times in milliseconds, and its
/// count. The timers whose total is under 1% of the root's are left out, with those nested in them.
impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "{:>10} {:>10} {:>9}", "total ms", "self ms", "count")?;
        self.write_rows(0, self.total / SHOWN, f)
    }
}
