#!/usr/bin/env python3
"""Compares liquid-fixpoint with fixpoint-rs on the corpora, and shows the results.

    ./compare.py run [corpus...] [-- fixpoint-rs options]    e.g. ./compare.py run tock -- --solver cvc5
    ./compare.py serve                                       serves the results on http://127.0.0.1:$PORT/
    ./compare.py --help                                      prints this

`run` solves each query of the corpora named (default: all of flux, tock and lh, which ./gen.py makes). LF solves it
in its own syntax (<corpus>/<path>.lf.smt2, gzipped in lh/), and, for LH's, also in its binary format, as LH wrote it
(lh/<path>.bfq.gz), with LH's options. fixpoint-rs solves the same query in ours (<corpus>/<path>.smt2), twice: with
the solver as a process, and with its API (`--api`). Options after `--` go to fixpoint-rs, in both runs.

`run` appends a line to $TABLE as each query is done, so the table holds the results so far, even if the run stops.
It reports its progress on stderr: for each corpus, the queries done and how many have different verdicts so far,
and the time taken and left. At the end it prints where the verdicts differ, the total times, and the queries where
LF on the .bfq or fixpoint-rs is much slower or faster than LF. It runs one query at a time, so the times are
comparable; JOBS=n runs n at once, faster but noisier. FIXPOINT and FIXPOINT_RS name the two binaries, and TIMEOUT is
in seconds (default 60).

`serve` serves a page with the times in $TABLE, read again on each request: reload it to see how a run is going. The
page draws the times and has a table of all the queries to sort and filter. PORT defaults to 8000.
"""

import gzip
import http.server
import json
import math
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FIXPOINT = os.environ.get("FIXPOINT", "fixpoint")
FIXPOINT_RS = os.environ.get("FIXPOINT_RS", str(ROOT / "target/release/fixpoint"))
TIMEOUT = float(os.environ.get("TIMEOUT", "60"))
JOBS = int(os.environ.get("JOBS", "1"))
TABLE = Path(os.environ.get("TABLE", ROOT / "target/corpus-compare.tsv"))
PORT = int(os.environ.get("PORT", "8000"))

# Queries that take both tools under this many seconds are left out of the ratios: their time is mostly start-up.
MIN_SECONDS = 0.1
COLUMNS = ["query", "lf", "lf_s", "bfq", "bfq_s", "rs", "rs_s", "api", "api_s"]
# The runs compared with LF on the `.lf.smt2`: their name, and the columns of their verdict and time.
RUNS = [("LF on .bfq", "bfq", "bfq_s"), ("fixpoint-rs", "rs", "rs_s"), ("fixpoint-rs --api", "api", "api_s")]
# The verdict and time of a run that has no query to solve: LF on the `.bfq` of a query that isn't LH's.
NONE = "-"


def run(cmd, cwd=None):
    """Runs `cmd` with the timeout; returns its exit code (None on timeout), output, and seconds. On timeout, kills
    its whole process group, so the solvers it started go too."""
    start = time.perf_counter()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    try:
        out, _ = p.communicate(timeout=TIMEOUT)
        code = p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, _ = p.communicate()
        code = None
    return code, out, time.perf_counter() - start


def lf_twin(rel):
    """The query `rel`, in our syntax, in LF's: the file beside it, `.lf.smt2` for `.smt2` (gzipped if `rel` is)."""
    return re.sub(r"\.smt2(\.gz)?$", r".lf.smt2\1", rel)


def unpacked(rel, tmp, name="q.smt2"):
    """A copy of the query `rel` in the directory `tmp`, as `name`, unzipped if it is gzipped."""
    q = Path(tmp) / name
    if rel.endswith(".gz"):
        q.write_bytes(gzip.decompress((HERE / rel).read_bytes()))
    else:
        shutil.copy(HERE / rel, q)
    return q


def lf(rel):
    """LF's verdict and seconds on the query `rel`. LF writes its cache, `.liquid/`, beside the file, so it gets a copy
    in a directory of its own."""
    with tempfile.TemporaryDirectory() as tmp:
        unpacked(lf_twin(rel), tmp)
        code, out, secs = run([FIXPOINT, "q.smt2"], cwd=tmp)
    return lf_verdict(code, out), secs


def lf_bfq(rel):
    """LF's verdict and seconds on the query `rel` in its binary format, the `.bfq` that LH writes beside its `.fq`,
    with LH's options; `NONE` for both if `rel` has no `.bfq`, as only LH's queries do."""
    bfq = re.sub(r"\.smt2\.gz$", ".bfq.gz", rel)
    if bfq == rel or not (HERE / bfq).exists():
        return NONE, NONE
    flags = lh_flags(rel)
    with tempfile.TemporaryDirectory() as tmp:
        unpacked(bfq, tmp, "q.bfq")
        code, out, secs = run([FIXPOINT, *flags, "q.bfq"], cwd=tmp)
    return lf_verdict(code, out), secs


def lh_flags(rel):
    """The LF flags of the options LH solved its query `rel` with. The `.lf.smt2` carries them, as `(fixpoint "--flag")`
    items before the rest, but `--non-lin-cuts`, which it has as cuts: that one is in the `.fq`'s first line, LH's
    `// Config {..}`, as `nonLinCuts = True` (see fq2horn.hs)."""
    flags = []
    with gzip.open(HERE / lf_twin(rel), "rt") as f:
        for line in f:
            m = re.fullmatch(r'\(fixpoint "([^"]*)"\)\s*', line)
            if not m:
                break
            flags.append(m[1])
    with gzip.open(HERE / re.sub(r"\.smt2\.gz$", ".fq.gz", rel), "rt") as f:
        if "nonLinCuts = True" in f.readline():
            flags.append("--non-lin-cuts")
    return flags


def lf_verdict(code, out):
    """LF's verdict, from its exit code (None on timeout) and output."""
    out = re.sub(r"\x1b\[[0-9;]*m", "", out)
    if code is None:
        return "timeout"
    if re.search(r"^Unsafe", out, re.M):
        return "unsafe"
    if re.search(r"^Safe", out, re.M):
        return "safe"
    return "error"


def rs(rel, opts):
    """fixpoint-rs's verdict and seconds on the query `rel`, with the options `opts`."""
    with tempfile.TemporaryDirectory() as tmp:
        unpacked(rel, tmp)
        code, out, secs = run([FIXPOINT_RS, *opts, "q.smt2"], cwd=tmp)
    # fixpoint-rs exits with 3 at its own `--timeout`.
    if code in (None, 3):
        return "timeout", secs
    first = out.splitlines()[0] if out else ""
    return (first if first in ("safe", "unsafe") else "error"), secs


def compare(rel, opts):
    """One row of the table: the query, then each tool's verdict and seconds."""
    row = [rel]
    for verdict, secs in (lf(rel), lf_bfq(rel), rs(rel, opts), rs(rel, [*opts, "--api"])):
        row += [verdict, secs if secs == NONE else f"{secs:.3f}"]
    return row


def differ(verdicts):
    """Whether the verdicts of the runs that had a query to solve differ."""
    return len(set(verdicts) - {NONE}) > 1


class Progress:
    """Reports on stderr, for each corpus, how many of its queries are done and in how many the verdicts differ, and
    how long all took and about how long the rest will: on a terminal one line for all the corpora, rewritten as each
    query is done and every second, so the clock keeps going during a slow query; otherwise a line for a corpus at each
    tenth of its queries, as in a log."""

    def __init__(self, queries):
        self.total = {}
        for q in queries:
            self.total[corpus(q)] = self.total.get(corpus(q), 0) + 1
        self.done = dict.fromkeys(self.total, 0)
        self.differ = dict.fromkeys(self.total, 0)
        self.start = time.monotonic()
        self.tty = sys.stderr.isatty()
        self.lock = threading.Lock()
        self.stop = threading.Event()
        if self.tty:
            threading.Thread(target=self.tick, daemon=True).start()

    def tick(self):
        """Redraws the line every second until `close`."""
        while not self.stop.wait(1):
            with self.lock:
                if not self.stop.is_set():
                    self.draw()

    def draw(self):
        """Rewrites the line on the terminal."""
        line = ", ".join(self.counts(k) for k in self.total)
        print(f"\r\033[K{line}; {self.times()}", end="", file=sys.stderr, flush=True)

    def finished(self, row):
        """Records the query of `row`, a row of the table, as done, and reports."""
        c = corpus(row[0])
        with self.lock:
            self.done[c] += 1
            self.differ[c] += differ(row[1::2])
            if self.tty:
                self.draw()
            elif self.done[c] * 10 // self.total[c] > (self.done[c] - 1) * 10 // self.total[c]:
                print(f"{self.counts(c)} ({100 * self.done[c] // self.total[c]}%); {self.times()}", file=sys.stderr,
                      flush=True)

    def counts(self, c):
        """The queries of the corpus `c` done, and with different verdicts."""
        return f"{c} {self.done[c]}/{self.total[c]}, {self.differ[c]} different"

    def times(self):
        """The time all the queries done took, and about how long the rest will."""
        done = sum(self.done.values())
        elapsed = time.monotonic() - self.start
        if not done:
            return f"{clock(elapsed)} taken"
        left = elapsed / done * (sum(self.total.values()) - done)
        return f"{clock(elapsed)} taken, about {clock(left)} left"

    def close(self):
        """Stops redrawing, and ends the line."""
        self.stop.set()
        with self.lock:
            if self.tty:
                print(file=sys.stderr)


def corpus(query):
    """The corpus of `query`, a path relative to this directory."""
    return query.split("/", 1)[0]


def clock(secs):
    """`secs` as minutes and seconds, `m:ss`."""
    return f"{int(secs) // 60}:{int(secs) % 60:02d}"


class Table:
    """$TABLE: a few `# key: value` lines, then a header line of column names, then a line per query done.

    The keys are `options`, the options of fixpoint-rs, `queries`, how many queries the run has, and `complete`, there
    once the run is done. `run` writes the table as it goes: the header first, then a line as each query is done, and
    at the end the whole table again, sorted, with `complete`."""

    def __init__(self, opts, total):
        self.lock = threading.Lock()
        self.meta = {"options": " ".join(opts), "queries": str(total)}
        TABLE.parent.mkdir(parents=True, exist_ok=True)
        self.file = TABLE.open("w")
        self.file.write(self.header())
        self.file.flush()

    def header(self):
        return "".join(f"# {k}: {v}\n" for k, v in self.meta.items()) + "\t".join(COLUMNS) + "\n"

    def append(self, row):
        """Adds the line of a query done."""
        with self.lock:
            self.file.write("\t".join(row) + "\n")
            self.file.flush()

    def finish(self, rows):
        """Writes the whole table again, sorted, and marks it complete. Replaces the file at once, so a reader never
        sees half of it."""
        self.file.close()
        self.meta["complete"] = "yes"
        tmp = TABLE.with_name(TABLE.name + ".tmp")
        tmp.write_text(self.header() + "".join("\t".join(r) + "\n" for r in sorted(rows)))
        os.replace(tmp, TABLE)


def read_table():
    """The rows of $TABLE, with the times as numbers, and None for a run's that had no query; and its `# key: value`
    lines. Goes by the columns its header names, so a table from before the `.bfq` runs reads too, as if they had had
    no query. Skips a last line not ended yet, which a run is writing. A table without `# key: value` lines, from before
    they were written, is complete."""
    lines = TABLE.read_text().split("\n")[:-1]
    meta = {}
    while lines and lines[0].startswith("# "):
        k, _, v = lines.pop(0)[2:].partition(": ")
        meta[k] = v
    if not meta:
        meta["complete"] = "yes"
    header = lines[0].split("\t") if lines else COLUMNS
    rows = []
    for line in lines[1:]:
        r = {k: NONE for k in COLUMNS} | dict(zip(header, line.split("\t")))
        for k in COLUMNS[2::2]:
            r[k] = None if r[k] == NONE else float(r[k])
        rows.append(r)
    return rows, meta


def counts(rows):
    """For each run, the queries it solved that take LF or the run 0.1 s or more, each with the run's time over LF's."""
    out = {}
    for name, _, secs in RUNS:
        out[name] = [(r, r[secs] / r["lf_s"]) for r in rows if r[secs] is not None
                     and (r["lf_s"] >= MIN_SECONDS or r[secs] >= MIN_SECONDS) and r["lf_s"] > 0 and r[secs] > 0]
    return out


def summary(rows):
    print(f"{len(rows)} queries; table in {TABLE}; `./compare.py serve` shows it")
    ratios = counts(rows)
    print_verdicts(rows)
    print_times(rows, ratios)
    print_outliers(ratios)


def print_verdicts(rows):
    """How the verdicts pair up, and the queries where they differ."""
    verdicts = COLUMNS[1::2]
    print("\nVerdicts (LF / LF on .bfq / fixpoint-rs / fixpoint-rs --api):")
    pairs = {}
    for r in rows:
        k = " / ".join(r[v] for v in verdicts)
        pairs[k] = pairs.get(k, 0) + 1
    for k, n in sorted(pairs.items(), key=lambda kv: -kv[1]):
        print(f"  {n:5d}  {k}")
    diff = [r for r in rows if differ(r[v] for v in verdicts)]
    if diff:
        print("\nDifferent verdicts (query, LF, LF on .bfq, fixpoint-rs, fixpoint-rs --api):")
        for r in diff:
            print("  " + "\t".join(r[k] for k in ["query", *verdicts]))


def print_times(rows, ratios):
    """Each run's total time, against LF's on the same queries, and its geometric mean speedup over LF."""
    print(f"\nTotal time: LF {sum(r['lf_s'] for r in rows):.1f}s")
    for name, _, secs in RUNS:
        mine = [r for r in rows if r[secs] is not None]
        some = "" if len(mine) == len(rows) else \
            f" on its {len(mine)} queries, where LF takes {sum(r['lf_s'] for r in mine):.1f}s"
        print(f"  {name} {sum(r[secs] for r in mine):.1f}s{some}")
    for name, rs_ in ratios.items():
        if rs_:
            g = math.exp(sum(math.log(x) for _, x in rs_) / len(rs_))
            print(f"Geometric mean speedup of {name} over LF (LF's time / its time, above 1 is faster), over the "
                  f"{len(rs_)} queries that take either {MIN_SECONDS}s or more: {1 / g:.2f}x")


def print_outliers(ratios):
    """For each run, the queries where it takes at least twice as long as LF, or half as long."""
    for name, rs_ in ratios.items():
        secs = dict((n, s) for n, _, s in RUNS)[name]
        for title, keep, shown in (("slower", lambda x: x >= 2, lambda x: x), ("faster", lambda x: x <= 0.5,
                                                                                lambda x: 1 / x)):
            sel = [(r, x) for r, x in rs_ if keep(x)]
            if sel:
                print(f"\n{name} 2x {title} or more (ratio, LF, {name}, query):")
                for r, x in sel:
                    print(f"  {shown(x):6.1f}x  {r['lf_s']:8.3f}s {r[secs]:8.3f}s  {r['query']}")


def page():
    """The page of the results in $TABLE."""
    if not TABLE.exists():
        return EMPTY.replace("/*TEXT*/", f"No results: {TABLE} doesn't exist. <code>./compare.py run</code> makes it.")
    rows, meta = read_table()
    if not rows:
        return EMPTY.replace("/*TEXT*/", f"No query done yet, of {meta.get('queries', '?')}. Reload to see more.")
    status = "" if "complete" in meta else \
        f"Incomplete: {len(rows)} of {meta.get('queries', '?')} queries, as a run is going on or was stopped."
    data = [[r[k] for k in COLUMNS] for r in rows]
    payload = {"rows": data, "opts": meta.get("options", ""), "min": MIN_SECONDS, "status": status}
    # `</` can't appear in a script element; JSON allows `\/` for `/`.
    return PAGE.replace("/*DATA*/", json.dumps(payload).replace("</", "<\\/"))


def serve():
    """Serves the page of $TABLE at / on 127.0.0.1:$PORT until interrupted. Reads the table on each request, so a
    reload shows the results so far."""

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            if self.path not in ("/", "/index.html"):
                self.send_error(404)
                return
            body = page().encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    with http.server.ThreadingHTTPServer(("127.0.0.1", PORT), Handler) as server:
        print(f"Serving {TABLE} at http://127.0.0.1:{PORT}/ (Ctrl-C to stop)", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


CORPORA = ("flux", "tock", "lh")


def main():
    args = sys.argv[1:]
    if not args or args[0] in ("-h", "--help"):
        print(__doc__.strip())
        return
    command, args = args[0], args[1:]
    if command == "serve":
        if args:
            sys.exit("compare.py: serve takes no arguments; see --help")
        serve()
    elif command == "run":
        i = args.index("--") if "--" in args else len(args)
        compare_all(args[:i] or list(CORPORA), args[i + 1:])
    else:
        sys.exit(f"compare.py: unknown command {command}; see --help")


def compare_all(corpora, opts):
    """Solves the queries of `corpora`, with the options `opts` for fixpoint-rs, writes $TABLE, and prints a summary."""
    unknown = [c for c in corpora if c not in CORPORA]
    if unknown:
        sys.exit(f"compare.py: unknown corpus {' '.join(unknown)}; see --help")
    missing = [c for c in corpora if not (HERE / c).is_dir()]
    if missing:
        sys.exit(f"compare.py: no corpus {' '.join(missing)}: ./gen.py {' '.join(missing)} makes it")
    # Without the solver's API built in, every `--api` run would be an error: stop before the long run instead.
    code, out, _ = run([FIXPOINT_RS, *opts, "--api", str(ROOT / "tests/horn/pos/icfp17-ex1.smt2")])
    if code != 0:
        sys.exit(f"compare.py: fixpoint-rs can't run with --api: {out.strip()}")
    queries = sorted(str(p.relative_to(HERE)) for c in corpora for p in (HERE / c).rglob("*")
                     if re.search(r"(?<!\.lf)\.smt2(\.gz)?$", p.name))
    table = Table(opts, len(queries))
    progress = Progress(queries)

    def compared(q):
        row = compare(q, opts)
        table.append(row)
        progress.finished(row)
        return row

    with ThreadPoolExecutor(JOBS) as pool:
        done = list(pool.map(compared, queries))
    progress.close()
    table.finish(done)
    summary(read_table()[0])


# The page: the data goes in place of /*DATA*/, and the script draws the charts from it.
PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>liquid-fixpoint and fixpoint-rs: times on the corpus</title>
<style>
.viz-root {
  color-scheme: light;
  --page: #f9f9f9; --surface-1: #ffffff;
  --text-primary: #191919; --text-secondary: #666666;
  --grid: #e7e7e7; --axis: #c2c2c2; --border: rgba(11,11,11,0.10);
  --series-1: #257de0; --series-2: #f47230; --series-3: #00b894; --series-4: #8e5bd6;
  --warn: #c62828; --good: #00875a;
}
@media (prefers-color-scheme: dark) {
  :root:where(:not([data-theme="light"])) .viz-root {
    color-scheme: dark;
    --page: #0b0b0b; --surface-1: #191919;
    --text-primary: #efefef; --text-secondary: #9c9c9c;
    --grid: #303030; --axis: #474747; --border: rgba(255,255,255,0.10);
    --series-1: #338ced; --series-2: #e76624; --series-3: #00a888; --series-4: #a57cf0;
    --warn: #ff6b6b; --good: #2fd39e;
  }
}
:root[data-theme="dark"] .viz-root {
  color-scheme: dark;
  --page: #0b0b0b; --surface-1: #191919;
  --text-primary: #efefef; --text-secondary: #9c9c9c;
  --grid: #303030; --axis: #474747; --border: rgba(255,255,255,0.10);
  --series-1: #338ced; --series-2: #e76624; --series-3: #00a888; --series-4: #a57cf0;
  --warn: #ff6b6b; --good: #2fd39e;
}
body { margin: 0; }
.viz-root { background: var(--page); color: var(--text-primary); min-height: 100vh; padding: 24px;
  box-sizing: border-box; font: 14px/1.45 system-ui, -apple-system, "Segoe UI", sans-serif; }
h1 { font-size: 20px; margin: 0 0 4px; font-weight: 600; }
.sub { color: var(--text-secondary); margin: 0 0 20px; }
.tiles { display: flex; flex-wrap: wrap; gap: 12px; margin-bottom: 16px; }
.tile { background: var(--surface-1); border: 1px solid var(--border); border-radius: 8px; padding: 12px 16px;
  min-width: 170px; }
.tile .label { color: var(--text-secondary); font-size: 13px; display: flex; align-items: center; gap: 6px; }
.tile .value { font-size: 24px; font-weight: 600; font-variant-numeric: tabular-nums; }
.tile .note { color: var(--text-secondary); font-size: 12px; }
.panels { display: grid; grid-template-columns: repeat(auto-fill, minmax(300px, 1fr)); gap: 16px; margin-top: 16px; }
.panel { background: var(--surface-1); border: 1px solid var(--border); border-radius: 8px; padding: 12px 12px 4px; }
.panel h2 { font-size: 15px; font-weight: 600; margin: 0 4px 2px; }
.panel .sub { margin: 0 4px 6px; font-size: 13px; }
.legend { display: flex; gap: 16px; color: var(--text-secondary); font-size: 13px; margin: 0 4px 6px; flex-wrap: wrap; }
.legend span { display: inline-flex; align-items: center; gap: 6px; }
svg text { fill: var(--text-secondary); font-size: 11px; font-variant-numeric: tabular-nums; }
.tip { position: fixed; pointer-events: none; background: var(--surface-1); border: 1px solid var(--border);
  border-radius: 6px; padding: 8px 10px; box-shadow: 0 4px 16px rgba(0,0,0,0.15); font-size: 12px; display: none;
  max-width: 420px; z-index: 10; }
.tip .q { color: var(--text-secondary); word-break: break-all; margin-bottom: 4px; }
.tip .row { display: flex; gap: 8px; align-items: center; }
.tip .row b { font-variant-numeric: tabular-nums; min-width: 64px; text-align: right; }
.tip .row span { color: var(--text-secondary); }
#queries { margin-top: 16px; padding-bottom: 12px; }
.controls { display: flex; flex-wrap: wrap; gap: 12px 20px; align-items: flex-end; margin: 6px 4px 10px; }
.controls label, .controls fieldset { display: flex; flex-direction: column; gap: 4px; color: var(--text-secondary);
  font-size: 12px; }
.controls fieldset { border: 0; padding: 0; margin: 0; }
.controls legend { padding: 0; margin-bottom: 4px; }
.chips { display: flex; flex-wrap: wrap; gap: 6px; }
.chips label { flex-direction: row; align-items: center; gap: 6px; color: var(--text-primary); font-size: 13px;
  border: 1px solid var(--border); border-radius: 6px; padding: 4px 8px; cursor: pointer; }
.controls input, .controls select, .controls button { font: inherit; font-size: 13px; color: var(--text-primary);
  background: var(--page); border: 1px solid var(--border); border-radius: 6px; padding: 4px 8px; }
.chips input { margin: 0; }
.controls input[type=search] { min-width: 280px; }
.controls input[type=number] { width: 80px; }
.controls button { cursor: pointer; }
.count { color: var(--text-secondary); font-size: 13px; margin: 0 4px 8px; font-variant-numeric: tabular-nums; }
.tablewrap { max-height: 75vh; overflow: auto; border-top: 1px solid var(--grid); }
table { border-collapse: collapse; width: 100%; font-size: 12px; font-variant-numeric: tabular-nums; }
th, td { padding: 3px 10px; text-align: right; border-bottom: 1px solid var(--grid); white-space: nowrap; }
th { position: sticky; top: 0; background: var(--surface-1); color: var(--text-secondary); font-weight: 500;
  padding: 0; z-index: 1; }
th button { all: unset; box-sizing: border-box; display: block; width: 100%; padding: 6px 10px; cursor: pointer;
  text-align: inherit; }
th button:hover, th button:focus-visible { color: var(--text-primary); }
th[aria-sort=ascending] button::after { content: ' ▲'; }
th[aria-sort=descending] button::after { content: ' ▼'; }
th.left, td.left { text-align: left; }
td.path { white-space: normal; word-break: break-all; min-width: 320px; }
td.differ { color: var(--warn); font-weight: 600; }
td.slower { color: var(--warn); }
td.faster { color: var(--good); }
</style>
</head>
<body>
<div class="viz-root">
  <h1>liquid-fixpoint and fixpoint-rs: times on the corpus</h1>
  <p class="sub" id="sub"></p>
  <div class="tiles" id="tiles"></div>
  <div class="panel" id="cumulative"></div>
  <div id="perquery" style="display: grid; gap: 16px; margin-top: 16px;"></div>
  <div class="panels" id="panels"></div>
  <div class="panel" id="queries">
    <h2>All queries</h2>
    <div class="sub">Click a column's header to sort by it, and again to reverse. A speedup is the old time over the
      new: above 1×, the new is faster. Speedups of 2× or more either way are colored, and verdicts that differ.
      The filters and the order are kept in the address, so a reload or a link shows the same view.</div>
    <div class="controls">
      <label>Name <input type="search" id="f-name" placeholder="words in the path, all must match"></label>
      <fieldset><legend>Corpus</legend><div class="chips" id="f-corpus"></div></fieldset>
      <label>Verdicts <select id="f-verdict"></select></label>
      <label>Slowest tool takes at least <span><input type="number" id="f-min" min="0" step="0.1"> s</span></label>
      <label>Speedup <select id="f-speed"></select></label>
      <button id="f-reset" type="button">Reset</button>
    </div>
    <div class="count" id="count"></div>
    <div class="tablewrap"><table id="table"><thead></thead><tbody></tbody></table></div>
  </div>
  <div class="tip" id="tip"></div>
</div>
<script type="application/json" id="data">/*DATA*/</script>
<script>
const D = JSON.parse(document.getElementById('data').textContent);
// A run's time is null where it had no query: LF's on the `.bfq` of a query that isn't LH's.
const rows = D.rows.map(r => ({q: r[0], lf: r[1], lf_s: r[2], bfq: r[3], bfq_s: r[4], rs: r[5], rs_s: r[6], api: r[7],
                               api_s: r[8]}));
const TOOLS = {
  lf_s: {name: 'liquid-fixpoint', short: 'LF', color: 'var(--series-1)'},
  bfq_s: {name: 'liquid-fixpoint on .bfq', short: 'LF .bfq', color: 'var(--series-4)'},
  rs_s: {name: 'fixpoint-rs', short: 'fixpoint-rs', color: 'var(--series-2)'},
  api_s: {name: 'fixpoint-rs --api', short: '--api', color: 'var(--series-3)'},
};
// The tools that solved any query: a table from before the `.bfq` runs has none of them.
const KEYS = Object.keys(TOOLS).filter(k => rows.some(r => r[k] != null));
// The tools that solved the query of `r`, and their times.
const ran = r => KEYS.filter(k => r[k] != null);
const times = r => ran(r).map(k => r[k]);
// Whether the verdicts of the tools that solved the query of `r` differ.
const differ = r => new Set(ran(r).map(k => r[k.slice(0, -2)])).size > 1;
const NS = 'http://www.w3.org/2000/svg';
const el = (tag, attrs = {}, parent) => {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  if (parent) parent.appendChild(e);
  return e;
};
const html = (tag, cls, text, parent) => {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  if (parent) parent.appendChild(e);
  return e;
};
// A short stroke of a tool's color, to key it in a legend, tile or tooltip.
const key = (color, parent) => {
  const s = el('svg', {width: 14, height: 10}, parent);
  el('line', {x1: 1, y1: 5, x2: 13, y2: 5, stroke: color, 'stroke-width': 3, 'stroke-linecap': 'round'}, s);
  return s;
};
const fmt = s => s < 1 ? `${(s * 1000).toFixed(s < 0.01 ? 1 : 0)} ms` : `${s.toFixed(2)} s`;
const sum = (k, rs = rows) => rs.reduce((a, r) => a + r[k], 0);
const solved = k => rows.filter(r => r[k] != null);
const median = k => { const v = solved(k).map(r => r[k]).sort((a, b) => a - b); return v[Math.floor(v.length / 2)]; };
const ratio = (y, x) => y >= x ? `${(y / x).toFixed(1)}× slower` : `${(x / y).toFixed(1)}× faster`;
const tip = document.getElementById('tip');
const showTip = (ev, fill) => {
  tip.replaceChildren(); fill(tip); tip.style.display = 'block';
  const tw = tip.offsetWidth, th = tip.offsetHeight;
  tip.style.left = `${Math.min(ev.clientX + 14, innerWidth - tw - 8)}px`;
  tip.style.top = `${Math.min(ev.clientY + 14, innerHeight - th - 8)}px`;
};
const tipRow = (parent, value, label, color) => {
  const d = html('div', 'row', null, parent);
  if (color) key(color, d);
  html('b', null, value, d); html('span', null, label, d);
};

document.getElementById('sub').textContent =
  `${rows.length} queries, each timed in one run` +
  (KEYS.includes('bfq_s') ? `; liquid-fixpoint on .bfq solves only LH's, ${solved('bfq_s').length} of them` : '') +
  (D.opts ? `; fixpoint-rs options: ${D.opts}` : '') + '.' + (D.status ? ` ${D.status}` : '');

// Headline figures: each tool's total, and against liquid-fixpoint's.
const tiles = document.getElementById('tiles');
for (const k of KEYS) {
  const t = html('div', 'tile', null, tiles), mine = solved(k);
  const label = html('div', 'label', null, t); key(TOOLS[k].color, label); label.append(`${TOOLS[k].name}, total`);
  html('div', 'value', `${sum(k, mine).toFixed(1)} s`, t);
  const pct = Math.round((1 - sum(k, mine) / sum('lf_s', mine)) * 100);
  const some = mine.length < rows.length ? ` on its ${mine.length} queries` : '';
  html('div', 'note', (k === 'lf_s' ? '' : `${pct >= 0 ? pct + '% less' : -pct + '% more'} than liquid-fixpoint` +
    `${some}; `) + `median query ${fmt(median(k))}`, t);
}

// Cumulative time: each tool's queries from its fastest to its slowest, and the time spent so far.
{
  const panel = document.getElementById('cumulative');
  html('h2', null, 'Where the time goes', panel);
  html('div', 'sub', "Each tool's queries sorted from its fastest to its slowest, against the time spent up to " +
    'that query. A line ends at the tool\'s total; a steep end means a few slow queries take much of it. ' +
    (KEYS.includes('bfq_s') ? 'liquid-fixpoint on .bfq solves only LH\'s queries, so its line is shorter.' : ''),
    panel);
  const legend = html('div', 'legend', null, panel);
  for (const k of KEYS) { const s = html('span', null, null, legend); key(TOOLS[k].color, s); s.append(TOOLS[k].name); }
  const W = 1000, H = 300, M = {l: 52, r: 16, t: 8, b: 36};
  const PW = W - M.l - M.r, PH = H - M.t - M.b, n = rows.length;
  const series = {};
  for (const k of KEYS) {
    const v = solved(k).map(r => r[k]).sort((a, b) => a - b);
    let c = 0; series[k] = {each: v, cum: v.map(x => (c += x))};
  }
  const ymax = Math.max(...KEYS.map(k => series[k].cum.at(-1) || 0));
  const step = [1, 2, 5, 10, 20, 50, 100].find(s => ymax / s <= 6) || 200;
  const top = Math.ceil(ymax / step) * step;
  const sx = i => M.l + i / n * PW, sy = y => M.t + PH - y / top * PH;
  const svg = el('svg', {viewBox: `0 0 ${W} ${H}`, width: '100%', role: 'img',
    'aria-label': 'Cumulative time per tool over its queries sorted by time'}, panel);
  for (let y = 0; y <= top + 1e-9; y += step) {
    el('line', {x1: M.l, x2: M.l + PW, y1: sy(y), y2: sy(y), stroke: 'var(--grid)'}, svg);
    el('text', {x: M.l - 6, y: sy(y) + 4, 'text-anchor': 'end'}, svg).textContent = `${y} s`;
  }
  const xstep = [100, 200, 250, 500, 1000, 2000].find(s => n / s <= 8) || 5000;
  for (let i = 0; i <= n; i += xstep)
    el('text', {x: sx(i), y: M.t + PH + 16, 'text-anchor': 'middle'}, svg).textContent = i;
  el('line', {x1: M.l, x2: M.l + PW, y1: M.t + PH, y2: M.t + PH, stroke: 'var(--axis)'}, svg);
  el('text', {x: M.l + PW / 2, y: H - 4, 'text-anchor': 'middle'}, svg).textContent =
    'queries, each tool sorted from its fastest';
  for (const k of KEYS) {
    const d = series[k].cum.map((y, i) => `${i ? 'L' : 'M'}${sx(i + 1).toFixed(1)} ${sy(y).toFixed(1)}`).join('');
    el('path', {d: `M${sx(0)} ${sy(0)}` + d.replace(/^M/, 'L'), fill: 'none', stroke: TOOLS[k].color,
      'stroke-width': 2, 'stroke-linejoin': 'round', 'stroke-linecap': 'round'}, svg);
  }
  // Crosshair: snaps to a query rank and reads every tool there.
  const hair = el('line', {y1: M.t, y2: M.t + PH, stroke: 'var(--text-secondary)', 'stroke-width': 1,
    visibility: 'hidden'}, svg);
  const dots = KEYS.map(k => el('circle', {r: 4, fill: TOOLS[k].color, stroke: 'var(--surface-1)', 'stroke-width': 2,
    visibility: 'hidden'}, svg));
  svg.addEventListener('pointermove', ev => {
    const b = svg.getBoundingClientRect();
    const x = (ev.clientX - b.left) * W / b.width;
    const i = Math.max(1, Math.min(n, Math.round((x - M.l) / PW * n)));
    hair.setAttribute('x1', sx(i)); hair.setAttribute('x2', sx(i)); hair.setAttribute('visibility', 'visible');
    // A tool with fewer than i queries isn't read.
    const there = KEYS.filter(k => i <= series[k].each.length);
    KEYS.forEach((k, j) => {
      dots[j].setAttribute('cx', sx(i)); dots[j].setAttribute('cy', sy(series[k].cum[i - 1] || 0));
      dots[j].setAttribute('visibility', there.includes(k) ? 'visible' : 'hidden');
    });
    showTip(ev, t => {
      html('div', 'q', `The ${i} fastest queries of each tool`, t);
      for (const k of there)
        tipRow(t, `${series[k].cum[i - 1].toFixed(2)} s`, `${TOOLS[k].name}; the ${i}th takes ${fmt(series[k].each[i - 1])}`,
               TOOLS[k].color);
    });
  });
  svg.addEventListener('pointerleave', () => {
    tip.style.display = 'none'; hair.setAttribute('visibility', 'hidden');
    dots.forEach(d => d.setAttribute('visibility', 'hidden'));
  });
}

// Helpers for the charts of each query's times.
const logScale = (lo, hi, a, b) => v => a + (Math.log10(Math.max(v, lo)) - Math.log10(lo)) /
  (Math.log10(hi) - Math.log10(lo)) * (b - a);
const decades = (lo, hi) => { const v = []; for (let x = lo; x <= hi * 1.001; x *= 10) v.push(x); return v; };
const timeLabel = v => v < 1 ? `${+(v * 1000).toPrecision(3)} ms` : `${v} s`;
const allTimes = rows.flatMap(times).filter(x => x > 0);
const tlo = Math.pow(10, Math.floor(Math.log10(Math.max(1e-3, Math.min(...allTimes)))));
const thi = Math.pow(10, Math.ceil(Math.log10(Math.max(...allTimes))));
const shortName = q => q.replace(/^.*\//, '').replace(/\.smt2(\.gz)?$/, '');
const legendFor = panel => {
  const legend = html('div', 'legend', null, panel);
  for (const k of KEYS) {
    const s = html('span', null, null, legend);
    const sw = el('svg', {width: 10, height: 10}, s);
    el('circle', {cx: 5, cy: 5, r: 4, fill: TOOLS[k].color}, sw);
    s.append(TOOLS[k].name);
  }
};
// The slowest queries, one row each, with the tools' times on a shared log scale.
{
  const slowest = rows.filter(r => Math.max(...times(r)) >= D.min)
    .sort((a, b) => Math.max(...times(b)) - Math.max(...times(a)));
  if (slowest.length) {
    const panel = html('div', 'panel', null, document.getElementById('perquery'));
    html('h2', null, `The ${slowest.length} slowest queries, every tool's time on each`, panel);
    html('div', 'sub', `The queries that take any tool ${D.min} s or more, slowest first. A line spans the ` +
      "times; hover a row for the query's full name.", panel);
    legendFor(panel);
    const ROW = 22, LABEL = 360, W = 1000, M = {t: 4, b: 30, r: 16};
    const H = M.t + slowest.length * ROW + M.b, PW = W - LABEL - M.r;
    const lo = Math.pow(10, Math.floor(Math.log10(Math.max(1e-3, Math.min(...slowest.flatMap(times))))));
    const sx = logScale(lo, thi, LABEL, LABEL + PW);
    const svg = el('svg', {viewBox: `0 0 ${W} ${H}`, width: '100%', role: 'img',
      'aria-label': 'Each tool\'s time on the slowest queries'}, panel);
    for (const v of decades(lo, thi)) {
      el('line', {x1: sx(v), x2: sx(v), y1: M.t, y2: H - M.b, stroke: 'var(--grid)'}, svg);
      el('text', {x: sx(v), y: H - M.b + 16, 'text-anchor': 'middle'}, svg).textContent = timeLabel(v);
    }
    slowest.forEach((r, i) => {
      const y = M.t + i * ROW + ROW / 2;
      const g = el('g', {}, svg);
      const hit = el('rect', {x: 0, y: y - ROW / 2, width: W, height: ROW, fill: 'transparent'}, g);
      const label = el('text', {x: LABEL - 10, y: y + 4, 'text-anchor': 'end'}, g);
      const name = shortName(r.q);
      // Long names differ at the end (the function), so keep that and cut the start.
      label.textContent = name.length > 46 ? '…' + name.slice(-45) : name;
      const ts = times(r);
      el('line', {x1: sx(Math.min(...ts)), x2: sx(Math.max(...ts)), y1: y, y2: y, stroke: 'var(--axis)',
        'stroke-width': 2}, g);
      for (const k of ran(r))
        el('circle', {cx: sx(r[k]), cy: y, r: 5, fill: TOOLS[k].color, stroke: 'var(--surface-1)', 'stroke-width': 2}, g);
      g.addEventListener('pointermove', ev => {
        hit.setAttribute('fill', 'var(--grid)');
        showTip(ev, t => {
          html('div', 'q', r.q, t);
          for (const k of ran(r)) tipRow(t, fmt(r[k]), TOOLS[k].name, TOOLS[k].color);
        });
      });
      g.addEventListener('pointerleave', () => { hit.setAttribute('fill', 'transparent'); tip.style.display = 'none'; });
    });
  }
}

// One scatter per pair of tools, on the same log axes.
const all = rows.flatMap(times).filter(x => x > 0);
const lo = Math.pow(10, Math.floor(Math.log10(Math.max(1e-3, Math.min(...all)))));
const hi = Math.pow(10, Math.ceil(Math.log10(Math.max(...all))));
const W = 316, H = 316, M = {l: 62, r: 12, t: 8, b: 40};
const PW = W - M.l - M.r, PH = H - M.t - M.b;
const lg = v => (Math.log10(Math.max(v, lo)) - Math.log10(lo)) / (Math.log10(hi) - Math.log10(lo));
const sx = x => M.l + lg(x) * PW, sy = y => M.t + PH - lg(y) * PH;
const tickLabel = v => v < 1 ? `${+(v * 1000).toPrecision(3)} ms` : `${v} s`;

const PLOTTED = [['lf_s', 'rs_s'], ['lf_s', 'api_s'], ['rs_s', 'api_s'], ['lf_s', 'bfq_s'], ['bfq_s', 'rs_s'],
                 ['bfq_s', 'api_s']].filter(ks => ks.every(k => KEYS.includes(k)));
for (const [xk, yk] of PLOTTED) {
  const X = TOOLS[xk], Y = TOOLS[yk];
  const panel = html('div', 'panel scatter', null, document.getElementById('panels'));
  html('h2', null, `${Y.short} against ${X.short}`, panel);
  const both = rows.filter(r => r[xk] != null && r[yk] != null);
  html('div', 'sub', `One dot per query that both solve, ${both.length}: x is ${X.name}, y is ${Y.name}. The middle ` +
       `dashed line is the same time; below it, ${Y.short} is faster.`, panel);
  const svg = el('svg', {viewBox: `0 0 ${W} ${H}`, width: '100%', role: 'img',
                       'aria-label': `${Y.name} time against ${X.name} time`}, panel);
  for (let v = lo; v <= hi * 1.001; v *= 10) {
    el('line', {x1: sx(v), x2: sx(v), y1: M.t, y2: M.t + PH, stroke: 'var(--grid)'}, svg);
    el('line', {x1: M.l, x2: M.l + PW, y1: sy(v), y2: sy(v), stroke: 'var(--grid)'}, svg);
    el('text', {x: sx(v), y: M.t + PH + 16, 'text-anchor': 'middle'}, svg).textContent = tickLabel(v);
    el('text', {x: M.l - 6, y: sy(v) + 4, 'text-anchor': 'end'}, svg).textContent = tickLabel(v);
  }
  el('line', {x1: M.l, x2: M.l + PW, y1: M.t + PH, y2: M.t + PH, stroke: 'var(--axis)'}, svg);
  el('line', {x1: M.l, x2: M.l, y1: M.t, y2: M.t + PH, stroke: 'var(--axis)'}, svg);
  el('text', {x: M.l + PW / 2, y: H - 4, 'text-anchor': 'middle'}, svg).textContent = X.name;
  el('text', {x: 10, y: M.t + PH / 2, 'text-anchor': 'middle', transform: `rotate(-90 10 ${M.t + PH / 2})`}, svg)
    .textContent = Y.name;
  const clipId = `clip-${xk}-${yk}`;
  el('rect', {x: M.l, y: M.t, width: PW, height: PH}, el('clipPath', {id: clipId}, el('defs', {}, svg)));
  // Reference lines: the same time, and 2x either way. The outer two are named on their outer side, near the top
  // right, on the line log y = log x + log k where log x + log y = c.
  const c = 2 * Math.log10(hi) - 1.4;
  for (const [k, name, dy] of [[1, null, 0], [2, '2× slower', -4], [0.5, '2× faster', 11]]) {
    el('line', {x1: sx(lo), y1: sy(lo * k), x2: sx(hi), y2: sy(hi * k), stroke: 'var(--text-secondary)',
      'stroke-width': 1.5, 'stroke-dasharray': '6 4', 'clip-path': `url(#${clipId})`}, svg);
    if (!name) continue;
    const lx = Math.pow(10, (c - Math.log10(k)) / 2), px = sx(lx), py = sy(lx * k);
    el('text', {x: px, y: py, dy, 'text-anchor': 'middle', transform: `rotate(-45 ${px} ${py})`}, svg)
      .textContent = name;
  }
  const pts = both.map(r => ({r, x: sx(r[xk]), y: sy(r[yk])}));
  for (const p of pts)
    el('circle', {cx: p.x, cy: p.y, r: 4, fill: Y.color, stroke: 'var(--surface-1)', 'stroke-width': 1}, svg);
  // Hover: the nearest query within 24px.
  const ring = el('circle', {r: 7, fill: 'none', stroke: 'var(--text-primary)', 'stroke-width': 2,
    visibility: 'hidden'}, svg);
  svg.addEventListener('pointermove', ev => {
    const b = svg.getBoundingClientRect(), scale = W / b.width;
    const mx = (ev.clientX - b.left) * scale, my = (ev.clientY - b.top) * scale;
    let best = null, bd = (24 * scale) ** 2;
    for (const p of pts) {
      const d = (p.x - mx) ** 2 + (p.y - my) ** 2;
      if (d < bd) { bd = d; best = p; }
    }
    if (!best) { tip.style.display = 'none'; ring.setAttribute('visibility', 'hidden'); return; }
    ring.setAttribute('cx', best.x); ring.setAttribute('cy', best.y); ring.setAttribute('visibility', 'visible');
    showTip(ev, t => {
      html('div', 'q', best.r.q, t);
      for (const k of ran(best.r)) tipRow(t, fmt(best.r[k]), TOOLS[k].name, TOOLS[k].color);
      tipRow(t, ratio(best.r[yk], best.r[xk]), `${Y.name} than ${X.name}`);
    });
  });
  svg.addEventListener('pointerleave', () => { tip.style.display = 'none'; ring.setAttribute('visibility', 'hidden'); });
}

// The table of all queries, with controls to filter and sort it. The view is kept in the address's hash.
{
  const corpusOf = q => q.split('/', 1)[0];
  // The speedups shown: their id, and the old tool and the new.
  const PAIRS = [['rs_lf', 'lf_s', 'rs_s'], ['api_lf', 'lf_s', 'api_s'], ['api_rs', 'rs_s', 'api_s'],
                 ['bfq_lf', 'lf_s', 'bfq_s'], ['rs_bfq', 'bfq_s', 'rs_s'], ['api_bfq', 'bfq_s', 'api_s']]
    .filter(([, old, nw]) => KEYS.includes(old) && KEYS.includes(nw));
  // The speedup of the new over the old: the old time over the new; null if either had no query.
  const speedup = (old, nw) => old == null || nw == null ? null : nw > 0 ? old / nw : old > 0 ? Infinity : 1;
  const verdicts = r => differ(r) ? KEYS.map(k => r[k.slice(0, -2)]).join(' / ') : r.lf;
  const items = rows.map(r => ({
    r, corpus: corpusOf(r.q), path: r.q.slice(corpusOf(r.q).length + 1), lower: r.q.toLowerCase(),
    verdicts: verdicts(r), differ: differ(r), slowest: Math.max(...times(r)),
    ...Object.fromEntries(PAIRS.map(([id, old, nw]) => [id, speedup(r[old], r[nw])])),
  })).sort((a, b) => a.r.q < b.r.q ? -1 : a.r.q > b.r.q ? 1 : 0);
  const fmtSpeedup = x => x == null ? '-' : x === Infinity ? '∞' : `${x.toFixed(2)}×`;
  const COLS = [
    {id: 'corpus', label: 'corpus', text: true},
    {id: 'path', label: 'query', text: true},
    {id: 'verdicts', label: 'verdicts', text: true,
     title: 'All agree, or ' + KEYS.map(k => TOOLS[k].short).join(' / ') + "; - where a tool had no query"},
    ...KEYS.map(k => ({id: k, label: TOOLS[k].name, get: it => it.r[k], show: x => x == null ? '-' : fmt(x)})),
    {id: 'slowest', label: 'slowest', show: fmt, title: 'The slowest of the times'},
    ...PAIRS.map(([id, old, nw]) => ({id, label: `${TOOLS[nw].short} over ${TOOLS[old].short}`, speed: true})),
  ];
  for (const c of COLS) c.get = c.get || (it => it[c.id]);
  // A speedup is colored only if a tool takes D.min s or more, as the summary's ratios have it.
  const big = (it, ks) => ks.some(k => it.r[k] >= D.min);
  const SPEED_KEYS = Object.fromEntries(PAIRS.map(([id, old, nw]) => [id, [old, nw]]));
  const VERDICTS = {
    all: ['All', () => true],
    same: ['All agree', it => !it.differ],
    differ: ['Any differ', it => it.differ],
    error: ['An error from any tool', it => KEYS.some(k => it.r[k.slice(0, -2)] === 'error')],
    timeout: ['A timeout from any tool', it => KEYS.some(k => it.r[k.slice(0, -2)] === 'timeout')],
    safe: ['All safe', it => !it.differ && it.r.lf === 'safe'],
    unsafe: ['All unsafe', it => !it.differ && it.r.lf === 'unsafe'],
  };
  const SPEEDS = {all: ['Any', () => true]};
  for (const [id, old, nw] of PAIRS) {
    const name = TOOLS[nw].short, than = TOOLS[old].short;
    SPEEDS[`${id}-slower`] = [`${name} 2× slower than ${than} or more`,
                              it => it[id] != null && big(it, SPEED_KEYS[id]) && it[id] <= 0.5];
    SPEEDS[`${id}-faster`] = [`${name} 2× faster than ${than} or more`,
                              it => it[id] != null && big(it, SPEED_KEYS[id]) && it[id] >= 2];
  }
  const corpora = [...new Set(items.map(it => it.corpus))];
  const DEFAULT = {name: '', corpus: corpora, verdict: 'all', min: 0, speed: 'all', sort: 'slowest', dir: 'desc'};

  // The view, read from the hash, whatever it holds that makes sense.
  const read = () => {
    const p = new URLSearchParams(location.hash.slice(1)), v = {...DEFAULT};
    if (p.has('name')) v.name = p.get('name');
    if (p.has('corpus')) v.corpus = p.get('corpus').split(',').filter(c => corpora.includes(c));
    if (VERDICTS[p.get('verdict')]) v.verdict = p.get('verdict');
    if (+p.get('min') > 0) v.min = +p.get('min');
    if (SPEEDS[p.get('speed')]) v.speed = p.get('speed');
    if (COLS.some(c => c.id === p.get('sort'))) v.sort = p.get('sort');
    if (['asc', 'desc'].includes(p.get('dir'))) v.dir = p.get('dir');
    return v;
  };
  const write = v => {
    const p = new URLSearchParams();
    for (const [k, d] of Object.entries(DEFAULT)) {
      const x = k === 'corpus' ? v.corpus.join(',') : String(v[k]);
      if (x !== (k === 'corpus' ? d.join(',') : String(d))) p.set(k, x);
    }
    const hash = p.toString();
    history.replaceState(null, '', hash ? `#${hash}` : location.pathname + location.search);
  };
  let view = read();

  // The controls.
  const name = document.getElementById('f-name'), verdict = document.getElementById('f-verdict');
  const min = document.getElementById('f-min'), speed = document.getElementById('f-speed');
  const chips = document.getElementById('f-corpus');
  for (const [sel, opts] of [[verdict, VERDICTS], [speed, SPEEDS]])
    for (const [id, [label]] of Object.entries(opts)) html('option', null, label, sel).value = id;
  const boxes = corpora.map(c => {
    const l = html('label', null, null, chips), box = html('input', null, null, l);
    box.type = 'checkbox'; box.value = c;
    l.append(`${c} (${items.filter(it => it.corpus === c).length})`);
    return box;
  });
  const sync = () => {
    name.value = view.name; verdict.value = view.verdict; speed.value = view.speed;
    min.value = view.min || ''; boxes.forEach(b => { b.checked = view.corpus.includes(b.value); });
  };

  // The table: a row per query, made once, and reordered.
  const table = document.getElementById('table');
  const headRow = html('tr', null, null, table.tHead);
  const ths = COLS.map(c => {
    const th = html('th', c.text ? 'left' : null, null, headRow), b = html('button', null, c.label, th);
    b.type = 'button';
    if (c.title) b.title = c.title;
    b.addEventListener('click', () => {
      view = {...view, dir: view.sort === c.id ? (view.dir === 'asc' ? 'desc' : 'asc') : c.text ? 'asc' : 'desc',
              sort: c.id};
      update();
    });
    return th;
  });
  for (const it of items) {
    const tr = it.tr = document.createElement('tr');
    for (const c of COLS) {
      const x = c.get(it), td = html('td', null, null, tr);
      if (c.text) td.className = c.id === 'path' ? 'left path' : 'left';
      if (c.id === 'verdicts' && it.differ) td.classList.add('differ');
      if (c.speed) {
        td.textContent = fmtSpeedup(x);
        if (x != null && big(it, SPEED_KEYS[c.id]) && x >= 2) td.className = 'faster';
        if (x != null && big(it, SPEED_KEYS[c.id]) && x <= 0.5) td.className = 'slower';
      } else td.textContent = c.show ? c.show(x) : x;
    }
  }
  const body = table.tBodies[0], count = document.getElementById('count');
  const update = () => {
    write(view);
    const terms = view.name.toLowerCase().split(/\s+/).filter(Boolean);
    const shown = items.filter(it =>
      view.corpus.includes(it.corpus) && terms.every(t => it.lower.includes(t)) && it.slowest >= view.min &&
      VERDICTS[view.verdict][1](it) && SPEEDS[view.speed][1](it));
    const col = COLS.find(c => c.id === view.sort), sign = view.dir === 'asc' ? 1 : -1;
    // The sort is stable, and the items are in the order of their paths, so ties stay in that order. A tool's time
    // or speedup where it had no query goes last, either way.
    shown.sort((a, b) => {
      const x = col.get(a), y = col.get(b);
      if (x == null || y == null) return (x == null) - (y == null);
      return sign * (col.text ? x.localeCompare(y) : x - y || 0);
    });
    const frag = document.createDocumentFragment();
    for (const it of shown) frag.appendChild(it.tr);
    body.replaceChildren(frag);
    ths.forEach((th, i) => {
      if (COLS[i].id === view.sort) th.setAttribute('aria-sort', view.dir === 'asc' ? 'ascending' : 'descending');
      else th.removeAttribute('aria-sort');
    });
    const total = k => shown.reduce((a, it) => a + it.r[k], 0).toFixed(1);
    count.textContent = `${shown.length} of ${items.length} queries shown; in all, ` +
      KEYS.map(k => `${TOOLS[k].name} ${total(k)} s`).join(', ') + '.';
  };

  let timer;
  name.addEventListener('input', () => {
    clearTimeout(timer);
    timer = setTimeout(() => { view = {...view, name: name.value}; update(); }, 120);
  });
  verdict.addEventListener('change', () => { view = {...view, verdict: verdict.value}; update(); });
  speed.addEventListener('change', () => { view = {...view, speed: speed.value}; update(); });
  min.addEventListener('input', () => { view = {...view, min: Math.max(0, +min.value || 0)}; update(); });
  for (const b of boxes)
    b.addEventListener('change', () => {
      view = {...view, corpus: boxes.filter(x => x.checked).map(x => x.value)};
      update();
    });
  document.getElementById('f-reset').addEventListener('click', () => { view = {...DEFAULT}; sync(); update(); });
  addEventListener('hashchange', () => { view = read(); sync(); update(); });
  sync();
  update();
}
</script>
</body>
</html>
"""

# The page when there is nothing to draw: the text goes in place of /*TEXT*/.
EMPTY = """<!DOCTYPE html>
<html lang="en">
<head><meta charset="utf-8"><title>liquid-fixpoint and fixpoint-rs: times on the corpus</title></head>
<body style="font-family: system-ui, sans-serif; margin: 2rem;"><p>/*TEXT*/</p></body>
</html>
"""

if __name__ == "__main__":
    main()
