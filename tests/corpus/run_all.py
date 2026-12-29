#!/usr/bin/env python3
"""Runs fixpoint-rs alone on every query of the corpora, and sums the statistics the runs report.

    ./run_all.py [--jobs n] [corpus...] [-- fixpoint-rs options]    e.g. ./run_all.py flux tock -- --solver cvc5
    ./run_all.py --help                                             prints this

It solves each query of the corpora named (default: all of flux, tock and lh, which ./gen.py makes) in our syntax
(<corpus>/<path>.smt2, gzipped in lh/), and writes a table to $TABLE with a line per query: the query, the verdict,
the seconds, and a column per statistic. A statistic is a line on stderr of the form `stat <name> <number>`: an
experiment can print such lines from fixpoint-rs to count things over the whole corpus. Repeated names are summed
within a run. At the end it prints, for each corpus, the verdicts, the total seconds, and the sum of each statistic.

`--jobs n` (or `-j n`) runs n queries at once (default: the number of CPUs); use `--jobs 1` to make the times
comparable. FIXPOINT_RS names the binary, TIMEOUT is in seconds (default 60), and CORPUS is the directory that holds
the corpora (default: this one). A query that times out or fails keeps the statistics it reported before.
"""

import argparse
import gzip
import os
import re
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FIXPOINT_RS = os.environ.get("FIXPOINT_RS", str(ROOT / "target/release/fixpoint"))
TIMEOUT = float(os.environ.get("TIMEOUT", "60"))
TABLE = Path(os.environ.get("TABLE", ROOT / "target/corpus-run-all.tsv"))
CORPUS = Path(os.environ.get("CORPUS", HERE))
CORPORA = ["flux", "tock", "lh"]
VERDICTS = ["safe", "unsafe", "error", "timeout"]
STAT = re.compile(r"stat (\S+) (-?\d+(?:\.\d+)?)")


def solve(rel, opts):
    """Solves the query `rel` with the options `opts`. Returns the verdict, the seconds and the statistics."""
    data = (CORPUS / rel).read_bytes()
    if rel.endswith(".gz"):
        data = gzip.decompress(data)
    start = time.perf_counter()
    p = subprocess.Popen([FIXPOINT_RS, *opts], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = p.communicate(data, timeout=TIMEOUT)
        code = p.returncode
    except subprocess.TimeoutExpired:
        # Kill the whole process group, so the solver it started goes too.
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        code = None
    secs = time.perf_counter() - start
    stats = {}
    for line in err.decode(errors="replace").splitlines():
        m = STAT.fullmatch(line.strip())
        if m:
            stats[m[1]] = stats.get(m[1], 0) + float(m[2])
    first = out.decode(errors="replace").split("\n", 1)[0]
    # fixpoint-rs exits with 3 at its own `--timeout`.
    if code in (None, 3):
        verdict = "timeout"
    elif first in ("safe", "unsafe"):
        verdict = first
    else:
        verdict = "error"
    return verdict, secs, stats


def queries(corpora):
    """Returns the queries of `corpora` in our syntax, as paths relative to $CORPUS, sorted."""
    return sorted(str(p.relative_to(CORPUS)) for c in corpora for p in (CORPUS / c).rglob("*")
                  if re.search(r"(?<!\.lf)\.smt2(\.gz)?$", p.name))


def number(x):
    """Writes `x` without a fraction if it is whole."""
    return str(int(x)) if x == int(x) else f"{x:.3f}"


def write_table(opts, results):
    """Writes $TABLE: the options, a header, then a line per query."""
    names = sorted({n for _, _, _, stats in results for n in stats})
    TABLE.parent.mkdir(parents=True, exist_ok=True)
    with open(TABLE, "w") as f:
        f.write(f"# options: {' '.join(opts)}\n")
        f.write("\t".join(["query", "verdict", "seconds", *names]) + "\n")
        for rel, verdict, secs, stats in results:
            f.write("\t".join([rel, verdict, f"{secs:.3f}", *(number(stats.get(n, 0)) for n in names)]) + "\n")
    return names


def summary(corpora, results, names):
    """Prints, for each corpus, its verdicts, its seconds and the sum of each statistic."""
    width = max([len(n) for n in names] + [len("seconds")])
    for c in corpora:
        rows = [r for r in results if r[0].split("/", 1)[0] == c]
        verdicts = ", ".join(f"{sum(r[1] == v for r in rows)} {v}" for v in VERDICTS
                             if any(r[1] == v for r in rows))
        print(f"{c}: {len(rows)} queries: {verdicts}")
        print(f"  {'seconds':<{width}}  {number(sum(r[2] for r in rows))}")
        for n in names:
            print(f"  {n:<{width}}  {number(sum(r[3].get(n, 0) for r in rows))}")


def show_progress(runs, start):
    """Shows on stderr how many of `runs` are done and the seconds since `start`, until all are done. Redraws the line
    several times a second, so that the clock ticks during slow queries too."""
    pending = runs
    while pending:
        _, pending = wait(pending, timeout=0.2)
        done = len(runs) - len(pending)
        print(f"\r\033[K{done}/{len(runs)} queries, {time.monotonic() - start:.0f}s", end="", file=sys.stderr,
              flush=True)
    print(file=sys.stderr)


def jobs(s):
    """Parses the value of `--jobs`."""
    n = int(s)
    if n < 1:
        raise ValueError
    return n


def main():
    args = sys.argv[1:]
    i = args.index("--") if "--" in args else len(args)
    args, opts = args[:i], args[i + 1:]
    if "-h" in args or "--help" in args:
        print(__doc__.strip())
        return
    parser = argparse.ArgumentParser(usage="./run_all.py [--jobs n] [corpus...] [-- fixpoint-rs options]",
                                     add_help=False, allow_abbrev=False)
    parser.add_argument("-j", "--jobs", type=jobs, default=os.cpu_count() or 1)
    parser.add_argument("corpora", nargs="*")
    args = parser.parse_intermixed_args(args)
    corpora = args.corpora or CORPORA
    unknown = [c for c in corpora if c not in CORPORA]
    if unknown:
        sys.exit(f"run_all.py: unknown corpus {' '.join(unknown)}; see --help")
    missing = [c for c in corpora if not (CORPUS / c).is_dir()]
    if missing:
        sys.exit(f"run_all.py: no corpus {' '.join(missing)} in {CORPUS}: ./gen.py {' '.join(missing)} makes it")
    qs = queries(corpora)
    start = time.monotonic()
    with ThreadPoolExecutor(args.jobs) as pool:
        runs = [pool.submit(solve, rel, opts) for rel in qs]
        try:
            if sys.stderr.isatty():
                show_progress(runs, start)
            results = [(rel, *run.result()) for rel, run in zip(qs, runs)]
        except BaseException:
            # Such as Ctrl-C: don't run the queries left before stopping.
            pool.shutdown(wait=False, cancel_futures=True)
            raise
    names = write_table(opts, results)
    summary(corpora, results, names)
    print(f"table: {TABLE}")


if __name__ == "__main__":
    main()
