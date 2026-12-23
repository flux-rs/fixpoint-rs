#!/usr/bin/env python3
"""Compares liquid-fixpoint with fixpoint-rs on the corpora named (default: all).

LF solves each query in its own syntax (<corpus>/<path>.lf.smt2, gzipped in lh/), and fixpoint-rs the same query in ours
(<corpus>/<path>.smt2), twice: with the solver as a process, and with its API (`--api`). Writes one line per query to
$TABLE, prints where the verdicts differ, the total times, and the queries where fixpoint-rs is much slower or faster
than LF, and draws the times in $PLOT, an HTML page, which also has a table of all the queries to sort and filter.

    ./compare.py [corpus...] [-- fixpoint-rs options]    e.g. ./compare.py tock -- --solver cvc5
    ./compare.py --replot                                 redraws $PLOT from $TABLE, without running anything
    ./compare.py --serve [...]                            then serves $PLOT on 127.0.0.1:$PORT (default 8000)
    ./compare.py --help                                   prints this

The corpora are flux, tock and lh, which ./gen.py makes. `--replot` and `--serve` combine, and go before `--`. Options
after `--` go to fixpoint-rs, in both runs. Runs one query at a time, so the times are comparable; JOBS=n runs n at
once, faster but noisier. While it runs, it reports its progress on stderr: for each corpus, the queries done and
how many have different verdicts so far, and the time taken and left. FIXPOINT and FIXPOINT_RS name the two
binaries, and TIMEOUT is in seconds (default 60).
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
PLOT = Path(os.environ.get("PLOT", TABLE.with_suffix(".html")))
PORT = int(os.environ.get("PORT", "8000"))

# Queries that take both tools under this many seconds are left out of the ratios: their time is mostly start-up.
MIN_SECONDS = 0.1
COLUMNS = ["query", "lf", "lf_s", "rs", "rs_s", "api", "api_s"]
# The two fixpoint-rs runs: their name, and the columns of their verdict and time.
RUNS = [("fixpoint-rs", "rs", "rs_s"), ("fixpoint-rs --api", "api", "api_s")]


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


def unpacked(rel, tmp):
    """A copy of the query `rel` in the directory `tmp`, as `q.smt2`, unzipped if it is gzipped."""
    q = Path(tmp) / "q.smt2"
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
    out = re.sub(r"\x1b\[[0-9;]*m", "", out)
    if code is None:
        return "timeout", secs
    if re.search(r"^Unsafe", out, re.M):
        return "unsafe", secs
    if re.search(r"^Safe", out, re.M):
        return "safe", secs
    return "error", secs


def rs(rel, opts):
    """fixpoint-rs's verdict and seconds on the query `rel`, with the options `opts`."""
    with tempfile.TemporaryDirectory() as tmp:
        unpacked(rel, tmp)
        code, out, secs = run([FIXPOINT_RS, *opts, "q.smt2"], cwd=tmp)
    if code is None:
        return "timeout", secs
    first = out.splitlines()[0] if out else ""
    return (first if first in ("safe", "unsafe") else "error"), secs


def compare(rel, opts):
    """One row of the table: the query, then each tool's verdict and seconds."""
    row = [rel]
    for verdict, secs in (lf(rel), rs(rel, opts), rs(rel, [*opts, "--api"])):
        row += [verdict, f"{secs:.3f}"]
    return row


class Progress:
    """Reports on stderr, for each corpus, how many of its queries are done and in how many the verdicts differ, and
    how long all took and about how long the rest will: on a terminal one line for all the corpora, rewritten as each
    query is done, and otherwise a line for a corpus at each tenth of its queries, as in a log."""

    def __init__(self, queries):
        self.total = {}
        for q in queries:
            self.total[corpus(q)] = self.total.get(corpus(q), 0) + 1
        self.done = dict.fromkeys(self.total, 0)
        self.differ = dict.fromkeys(self.total, 0)
        self.start = time.monotonic()
        self.tty = sys.stderr.isatty()
        self.lock = threading.Lock()

    def finished(self, row):
        """Records the query of `row`, a row of the table, as done, and reports."""
        c = corpus(row[0])
        with self.lock:
            self.done[c] += 1
            self.differ[c] += len(set(row[1::2])) > 1
            if self.tty:
                line = ", ".join(self.counts(k) for k in self.total)
                print(f"\r\033[K{line}; {self.times()}", end="", file=sys.stderr, flush=True)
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
        left = elapsed / done * (sum(self.total.values()) - done)
        return f"{clock(elapsed)} taken, about {clock(left)} left"

    def close(self):
        if self.tty and any(self.done.values()):
            print(file=sys.stderr)


def corpus(query):
    """The corpus of `query`, a path relative to this directory."""
    return query.split("/", 1)[0]


def clock(secs):
    """`secs` as minutes and seconds, `m:ss`."""
    return f"{int(secs) // 60}:{int(secs) % 60:02d}"


def read_table():
    lines = TABLE.read_text().splitlines()
    rows = []
    for line in lines[1:]:
        r = dict(zip(COLUMNS, line.split("\t")))
        for k in ("lf_s", "rs_s", "api_s"):
            r[k] = float(r[k])
        rows.append(r)
    return rows


def counts(rows):
    """For each run, the queries that take LF or the run 0.1 s or more, each with the run's time over LF's."""
    out = {}
    for name, _, secs in RUNS:
        out[name] = [(r, r[secs] / r["lf_s"]) for r in rows
                     if (r["lf_s"] >= MIN_SECONDS or r[secs] >= MIN_SECONDS) and r["lf_s"] > 0 and r[secs] > 0]
    return out


def summary(rows):
    print(f"{len(rows)} queries; table in {TABLE}, plot in {PLOT}\n")
    print("Verdicts (LF / fixpoint-rs / fixpoint-rs --api):")
    pairs = {}
    for r in rows:
        k = f"{r['lf']} / {r['rs']} / {r['api']}"
        pairs[k] = pairs.get(k, 0) + 1
    for k, n in sorted(pairs.items(), key=lambda kv: -kv[1]):
        print(f"  {n:5d}  {k}")
    total = {k: sum(r[k] for r in rows) for k in ("lf_s", "rs_s", "api_s")}
    print(f"\nTotal time: LF {total['lf_s']:.1f}s, fixpoint-rs {total['rs_s']:.1f}s, "
          f"fixpoint-rs --api {total['api_s']:.1f}s")
    ratios = counts(rows)
    for name, rs_ in ratios.items():
        if rs_:
            g = math.exp(sum(math.log(x) for _, x in rs_) / len(rs_))
            print(f"Geometric mean speedup of {name} over LF (LF's time / its time, above 1 is faster), over the "
                  f"{len(rs_)} queries that take either {MIN_SECONDS}s or more: {1 / g:.2f}x")
    diff = [r for r in rows if not r["lf"] == r["rs"] == r["api"]]
    if diff:
        print("\nDifferent verdicts (query, LF, fixpoint-rs, fixpoint-rs --api):")
        for r in diff:
            print(f"  {r['query']}\t{r['lf']}\t{r['rs']}\t{r['api']}")
    for name, rs_ in ratios.items():
        secs = dict((n, s) for n, _, s in RUNS)[name]
        for title, keep, shown in (("slower", lambda x: x >= 2, lambda x: x), ("faster", lambda x: x <= 0.5,
                                                                                lambda x: 1 / x)):
            sel = [(r, x) for r, x in rs_ if keep(x)]
            if sel:
                print(f"\n{name} 2x {title} or more (ratio, LF, {name}, query):")
                for r, x in sel:
                    print(f"  {shown(x):6.1f}x  {r['lf_s']:8.3f}s {r[secs]:8.3f}s  {r['query']}")


def plot(rows, opts):
    data = [[r["query"], r["lf"], r["lf_s"], r["rs"], r["rs_s"], r["api"], r["api_s"]] for r in rows]
    # `</` can't appear in a script element; JSON allows `\/` for `/`.
    payload = json.dumps({"rows": data, "opts": " ".join(opts), "min": MIN_SECONDS}).replace("</", "<\\/")
    PLOT.parent.mkdir(parents=True, exist_ok=True)
    PLOT.write_text(PAGE.replace("/*DATA*/", payload))


def serve():
    """Serves $PLOT at / on 127.0.0.1:$PORT until interrupted. Reads the page on each request, so a later run that
    redraws it shows on reload."""

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            if self.path not in ("/", "/index.html"):
                self.send_error(404)
                return
            body = PLOT.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    with http.server.ThreadingHTTPServer(("127.0.0.1", PORT), Handler) as server:
        print(f"\nServing {PLOT} at http://127.0.0.1:{PORT}/ (Ctrl-C to stop)", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


CORPORA = ("flux", "tock", "lh")


def main():
    args = sys.argv[1:]
    i = args.index("--") if "--" in args else len(args)
    if {"-h", "--help"} & set(args[:i]):
        print(__doc__.strip())
        return
    flags = {"--replot", "--serve"}
    replot, serving = "--replot" in args[:i], "--serve" in args[:i]
    corpora = [a for a in args[:i] if a not in flags] or list(CORPORA)
    opts = args[i + 1:]
    unknown = [c for c in corpora if c not in CORPORA]
    if unknown:
        sys.exit(f"compare.py: unknown corpus or option {' '.join(unknown)}; see --help")
    missing = [c for c in corpora if not (HERE / c).is_dir()]
    if missing and not replot:
        sys.exit(f"compare.py: no corpus {' '.join(missing)}: ./gen.py {' '.join(missing)} makes it")

    if not replot:
        # Without the solver's API built in, every `--api` run would be an error: stop before the long run instead.
        code, out, _ = run([FIXPOINT_RS, *opts, "--api", str(ROOT / "tests/horn/pos/icfp17-ex1.smt2")])
        if code != 0:
            sys.exit(f"compare.py: fixpoint-rs can't run with --api: {out.strip()}")
        queries = sorted(str(p.relative_to(HERE)) for c in corpora for p in (HERE / c).rglob("*")
                         if re.search(r"(?<!\.lf)\.smt2(\.gz)?$", p.name))
        progress = Progress(queries)

        def compared(q):
            row = compare(q, opts)
            progress.finished(row)
            return row

        with ThreadPoolExecutor(JOBS) as pool:
            table = list(pool.map(compared, queries))
        progress.close()
        TABLE.parent.mkdir(parents=True, exist_ok=True)
        TABLE.write_text("\n".join("\t".join(r) for r in [COLUMNS, *table]) + "\n")
    rows = read_table()
    summary(rows)
    plot(rows, opts)
    if serving:
        serve()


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
  --series-1: #257de0; --series-2: #f47230; --series-3: #00b894;
  --warn: #c62828; --good: #00875a;
}
@media (prefers-color-scheme: dark) {
  :root:where(:not([data-theme="light"])) .viz-root {
    color-scheme: dark;
    --page: #0b0b0b; --surface-1: #191919;
    --text-primary: #efefef; --text-secondary: #9c9c9c;
    --grid: #303030; --axis: #474747; --border: rgba(255,255,255,0.10);
    --series-1: #338ced; --series-2: #e76624; --series-3: #00a888;
    --warn: #ff6b6b; --good: #2fd39e;
  }
}
:root[data-theme="dark"] .viz-root {
  color-scheme: dark;
  --page: #0b0b0b; --surface-1: #191919;
  --text-primary: #efefef; --text-secondary: #9c9c9c;
  --grid: #303030; --axis: #474747; --border: rgba(255,255,255,0.10);
  --series-1: #338ced; --series-2: #e76624; --series-3: #00a888;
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
const rows = D.rows.map(r => ({q: r[0], lf: r[1], lf_s: r[2], rs: r[3], rs_s: r[4], api: r[5], api_s: r[6]}));
const TOOLS = {
  lf_s: {name: 'liquid-fixpoint', short: 'LF', color: 'var(--series-1)'},
  rs_s: {name: 'fixpoint-rs', short: 'fixpoint-rs', color: 'var(--series-2)'},
  api_s: {name: 'fixpoint-rs --api', short: '--api', color: 'var(--series-3)'},
};
const KEYS = Object.keys(TOOLS);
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
const sum = k => rows.reduce((a, r) => a + r[k], 0);
const median = k => { const v = rows.map(r => r[k]).sort((a, b) => a - b); return v[Math.floor(v.length / 2)]; };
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
  `${rows.length} queries, each timed in one run` + (D.opts ? `; fixpoint-rs options: ${D.opts}` : '') + '.';

// Headline figures: each tool's total, and against liquid-fixpoint's.
const tiles = document.getElementById('tiles');
for (const k of KEYS) {
  const t = html('div', 'tile', null, tiles);
  const label = html('div', 'label', null, t); key(TOOLS[k].color, label); label.append(`${TOOLS[k].name}, total`);
  html('div', 'value', `${sum(k).toFixed(1)} s`, t);
  const pct = Math.round((1 - sum(k) / sum('lf_s')) * 100);
  html('div', 'note', (k === 'lf_s' ? '' : `${pct >= 0 ? pct + '% less' : -pct + '% more'} than liquid-fixpoint; `) +
    `median query ${fmt(median(k))}`, t);
}

// Cumulative time: each tool's queries from its fastest to its slowest, and the time spent so far.
{
  const panel = document.getElementById('cumulative');
  html('h2', null, 'Where the time goes', panel);
  html('div', 'sub', "Each tool's queries sorted from its fastest to its slowest, against the time spent up to " +
    'that query. A line ends at the tool\'s total; a steep end means a few slow queries take much of it.', panel);
  const legend = html('div', 'legend', null, panel);
  for (const k of KEYS) { const s = html('span', null, null, legend); key(TOOLS[k].color, s); s.append(TOOLS[k].name); }
  const W = 1000, H = 300, M = {l: 52, r: 16, t: 8, b: 36};
  const PW = W - M.l - M.r, PH = H - M.t - M.b, n = rows.length;
  const series = {};
  for (const k of KEYS) {
    const v = rows.map(r => r[k]).sort((a, b) => a - b);
    let c = 0; series[k] = {each: v, cum: v.map(x => (c += x))};
  }
  const ymax = Math.max(...KEYS.map(k => series[k].cum[n - 1]));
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
    KEYS.forEach((k, j) => {
      dots[j].setAttribute('cx', sx(i)); dots[j].setAttribute('cy', sy(series[k].cum[i - 1]));
      dots[j].setAttribute('visibility', 'visible');
    });
    showTip(ev, t => {
      html('div', 'q', `The ${i} fastest queries of each tool`, t);
      for (const k of KEYS)
        tipRow(t, `${series[k].cum[i - 1].toFixed(2)} s`, `${TOOLS[k].name}; the ${i}th takes ${fmt(series[k].each[i - 1])}`,
               TOOLS[k].color);
    });
  });
  svg.addEventListener('pointerleave', () => {
    tip.style.display = 'none'; hair.setAttribute('visibility', 'hidden');
    dots.forEach(d => d.setAttribute('visibility', 'hidden'));
  });
}

// Helpers for the charts of each query's three times.
const logScale = (lo, hi, a, b) => v => a + (Math.log10(Math.max(v, lo)) - Math.log10(lo)) /
  (Math.log10(hi) - Math.log10(lo)) * (b - a);
const decades = (lo, hi) => { const v = []; for (let x = lo; x <= hi * 1.001; x *= 10) v.push(x); return v; };
const timeLabel = v => v < 1 ? `${+(v * 1000).toPrecision(3)} ms` : `${v} s`;
const allTimes = rows.flatMap(r => KEYS.map(k => r[k])).filter(x => x > 0);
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
// The slowest queries, one row each, with the three tools' times on a shared log scale.
{
  const slowest = rows.filter(r => Math.max(...KEYS.map(k => r[k])) >= D.min)
    .sort((a, b) => Math.max(...KEYS.map(k => b[k])) - Math.max(...KEYS.map(k => a[k])));
  if (slowest.length) {
    const panel = html('div', 'panel', null, document.getElementById('perquery'));
    html('h2', null, `The ${slowest.length} slowest queries, three tools each`, panel);
    html('div', 'sub', `The queries that take any tool ${D.min} s or more, slowest first. A line spans the three ` +
      "times; hover a row for the query's full name.", panel);
    legendFor(panel);
    const ROW = 22, LABEL = 360, W = 1000, M = {t: 4, b: 30, r: 16};
    const H = M.t + slowest.length * ROW + M.b, PW = W - LABEL - M.r;
    const lo = Math.pow(10, Math.floor(Math.log10(Math.max(1e-3, Math.min(...slowest.flatMap(r => KEYS.map(k => r[k])))))));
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
      const ts = KEYS.map(k => r[k]);
      el('line', {x1: sx(Math.min(...ts)), x2: sx(Math.max(...ts)), y1: y, y2: y, stroke: 'var(--axis)',
        'stroke-width': 2}, g);
      for (const k of KEYS)
        el('circle', {cx: sx(r[k]), cy: y, r: 5, fill: TOOLS[k].color, stroke: 'var(--surface-1)', 'stroke-width': 2}, g);
      g.addEventListener('pointermove', ev => {
        hit.setAttribute('fill', 'var(--grid)');
        showTip(ev, t => {
          html('div', 'q', r.q, t);
          for (const k of KEYS) tipRow(t, fmt(r[k]), TOOLS[k].name, TOOLS[k].color);
        });
      });
      g.addEventListener('pointerleave', () => { hit.setAttribute('fill', 'transparent'); tip.style.display = 'none'; });
    });
  }
}

// One scatter per pair of tools, on the same log axes.
const all = rows.flatMap(r => KEYS.map(k => r[k])).filter(x => x > 0);
const lo = Math.pow(10, Math.floor(Math.log10(Math.max(1e-3, Math.min(...all)))));
const hi = Math.pow(10, Math.ceil(Math.log10(Math.max(...all))));
const W = 316, H = 316, M = {l: 62, r: 12, t: 8, b: 40};
const PW = W - M.l - M.r, PH = H - M.t - M.b;
const lg = v => (Math.log10(Math.max(v, lo)) - Math.log10(lo)) / (Math.log10(hi) - Math.log10(lo));
const sx = x => M.l + lg(x) * PW, sy = y => M.t + PH - lg(y) * PH;
const tickLabel = v => v < 1 ? `${+(v * 1000).toPrecision(3)} ms` : `${v} s`;

for (const [xk, yk] of [['lf_s', 'rs_s'], ['lf_s', 'api_s'], ['rs_s', 'api_s']]) {
  const X = TOOLS[xk], Y = TOOLS[yk];
  const panel = html('div', 'panel scatter', null, document.getElementById('panels'));
  html('h2', null, `${Y.short} against ${X.short}`, panel);
  html('div', 'sub', `One dot per query: x is ${X.name}, y is ${Y.name}. The middle dashed line is the same time; ` +
       `below it, ${Y.short} is faster.`, panel);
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
  const pts = rows.map(r => ({r, x: sx(r[xk]), y: sy(r[yk])}));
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
      for (const k of KEYS) tipRow(t, fmt(best.r[k]), TOOLS[k].name, TOOLS[k].color);
      tipRow(t, ratio(best.r[yk], best.r[xk]), `${Y.name} than ${X.name}`);
    });
  });
  svg.addEventListener('pointerleave', () => { tip.style.display = 'none'; ring.setAttribute('visibility', 'hidden'); });
}

// The table of all queries, with controls to filter and sort it. The view is kept in the address's hash.
{
  const corpusOf = q => q.split('/', 1)[0];
  // The speedup of the new over the old: the old time over the new.
  const speedup = (old, nw) => nw > 0 ? old / nw : old > 0 ? Infinity : 1;
  const verdicts = r => r.lf === r.rs && r.rs === r.api ? r.lf : `${r.lf} / ${r.rs} / ${r.api}`;
  const items = rows.map(r => ({
    r, corpus: corpusOf(r.q), path: r.q.slice(corpusOf(r.q).length + 1), lower: r.q.toLowerCase(),
    verdicts: verdicts(r), differ: !(r.lf === r.rs && r.rs === r.api),
    slowest: Math.max(...KEYS.map(k => r[k])),
    rs_lf: speedup(r.lf_s, r.rs_s), api_lf: speedup(r.lf_s, r.api_s), api_rs: speedup(r.rs_s, r.api_s),
  })).sort((a, b) => a.r.q < b.r.q ? -1 : a.r.q > b.r.q ? 1 : 0);
  const fmtSpeedup = x => x === Infinity ? '∞' : `${x.toFixed(2)}×`;
  const COLS = [
    {id: 'corpus', label: 'corpus', text: true},
    {id: 'path', label: 'query', text: true},
    {id: 'verdicts', label: 'verdicts', text: true, title: 'All three agree, or LF / fixpoint-rs / --api'},
    ...KEYS.map(k => ({id: k, label: TOOLS[k].name, get: it => it.r[k], show: fmt})),
    {id: 'slowest', label: 'slowest', show: fmt, title: 'The slowest of the three times'},
    {id: 'rs_lf', label: 'fixpoint-rs over LF', speed: true},
    {id: 'api_lf', label: '--api over LF', speed: true},
    {id: 'api_rs', label: '--api over fixpoint-rs', speed: true},
  ];
  for (const c of COLS) c.get = c.get || (it => it[c.id]);
  // A speedup is colored only if a tool takes D.min s or more, as the summary's ratios have it.
  const big = (it, ks) => ks.some(k => it.r[k] >= D.min);
  const SPEED_KEYS = {rs_lf: ['lf_s', 'rs_s'], api_lf: ['lf_s', 'api_s'], api_rs: ['rs_s', 'api_s']};
  const VERDICTS = {
    all: ['All', () => true],
    same: ['All three agree', it => !it.differ],
    differ: ['Any differ', it => it.differ],
    error: ['An error from any tool', it => KEYS.some(k => it.r[k.slice(0, -2)] === 'error')],
    timeout: ['A timeout from any tool', it => KEYS.some(k => it.r[k.slice(0, -2)] === 'timeout')],
    safe: ['All three safe', it => !it.differ && it.r.lf === 'safe'],
    unsafe: ['All three unsafe', it => !it.differ && it.r.lf === 'unsafe'],
  };
  const SPEEDS = {all: ['Any', () => true]};
  for (const [id, name] of [['rs_lf', 'fixpoint-rs'], ['api_lf', '--api'], ['api_rs', '--api']]) {
    const than = id === 'api_rs' ? 'fixpoint-rs' : 'LF';
    SPEEDS[`${id}-slower`] = [`${name} 2× slower than ${than} or more`, it => big(it, SPEED_KEYS[id]) && it[id] <= 0.5];
    SPEEDS[`${id}-faster`] = [`${name} 2× faster than ${than} or more`, it => big(it, SPEED_KEYS[id]) && it[id] >= 2];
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
        if (big(it, SPEED_KEYS[c.id]) && x >= 2) td.className = 'faster';
        if (big(it, SPEED_KEYS[c.id]) && x <= 0.5) td.className = 'slower';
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
    // The sort is stable, and the items are in the order of their paths, so ties stay in that order.
    shown.sort((a, b) => {
      const x = col.get(a), y = col.get(b);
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

if __name__ == "__main__":
    main()
