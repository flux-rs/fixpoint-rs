use std::time::Duration;

use super::*;

/// The names and counts of `p`, nested as its tree: `name×count[children]`.
fn shape(p: &Profile) -> String {
    let children: Vec<String> = p.children.iter().map(shape).collect();
    if children.is_empty() {
        format!("{}×{}", p.name, p.count)
    } else {
        format!("{}×{}[{}]", p.name, p.count, children.join(" "))
    }
}

/// A profile of `total` milliseconds with no children.
fn leaf(name: &'static str, total: u64) -> Profile {
    Profile {
        name,
        total: Duration::from_millis(total),
        count: 1,
        children: Vec::new(),
    }
}

#[test]
fn timers_without_a_recorder_do_nothing() {
    let _t = timer(Level::Phase, "a");
    assert_eq!(time(Level::Detail, "b", || 1), 1);
}

#[test]
fn entries_at_the_same_path_are_summed() {
    let recorder = Recorder::install(Level::Detail, "root");
    for _ in 0..2 {
        let _a = timer(Level::Phase, "a");
        time(Level::Detail, "b", || {});
        time(Level::Detail, "c", || {});
        time(Level::Detail, "b", || {});
    }
    time(Level::Phase, "b", || {});
    assert_eq!(shape(&recorder.finish()), "root×1[a×2[b×4 c×2] b×1]");
}

#[test]
fn a_timer_finer_than_the_recorder_is_left_out_of_the_path() {
    let recorder = Recorder::install(Level::Phase, "root");
    time(Level::Phase, "a", || {
        time(Level::Detail, "b", || time(Level::Phase, "c", || {}))
    });
    assert_eq!(shape(&recorder.finish()), "root×1[a×1[c×1]]");
}

#[test]
fn a_finished_recorder_is_uninstalled() {
    let first = Recorder::install(Level::Phase, "first");
    first.finish();
    let second = Recorder::install(Level::Phase, "second");
    time(Level::Phase, "a", || {});
    assert_eq!(shape(&second.finish()), "second×1[a×1]");
}

#[test]
fn a_dropped_recorder_is_uninstalled() {
    drop(Recorder::install(Level::Phase, "first"));
    let _t = timer(Level::Phase, "a");
    let _second = Recorder::install(Level::Phase, "second");
}

#[test]
#[should_panic(expected = "already installed")]
fn recorders_do_not_nest() {
    let _first = Recorder::install(Level::Phase, "first");
    let _second = Recorder::install(Level::Phase, "second");
}

#[test]
fn self_time_is_the_time_outside_the_children() {
    let p = Profile {
        children: vec![leaf("a", 3), leaf("b", 4)],
        ..leaf("root", 10)
    };
    assert_eq!(p.self_time(), Duration::from_millis(3));
}

#[test]
fn the_text_leaves_out_timers_under_a_hundredth_of_the_root() {
    let quick = Profile {
        children: vec![leaf("inside-quick", 0)],
        ..leaf("quick", 9)
    };
    let p = Profile {
        children: vec![leaf("slow", 10), quick],
        ..leaf("root", 1000)
    };
    assert_eq!(
        p.to_string(),
        "  total ms    self ms     count\n\
         \x20 1000.000    981.000         1  root\n\
         \x20   10.000     10.000         1    slow\n"
    );
}

#[test]
fn enabled_says_which_levels_are_recorded() {
    assert!(!enabled(Level::Phase));
    let _recorder = Recorder::install(Level::Phase, "root");
    assert!(enabled(Level::Phase));
    assert!(!enabled(Level::Detail));
}

#[test]
fn json_has_every_timer() {
    let p = Profile {
        children: vec![leaf("a\"b", 0)],
        ..leaf("root", 500)
    };
    assert_eq!(
        p.to_json(),
        r#"{"name":"root","total":0.5,"self":0.5,"count":1,"children":[{"name":"a\"b","total":0,"self":0,"count":1,"children":[]}]}"#
    );
}
