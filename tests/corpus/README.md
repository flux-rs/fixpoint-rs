# Generated corpus

Queries that flux and liquid-haskell generate, each in two syntaxes, so liquid-fixpoint and fixpoint-rs can be
compared on them. They aren't tracked (see `.gitignore`): `gen.py` makes them, as described below. A directory per
source holds each query's forms side by side; the extension says which is which:

| File | Syntax | For |
|---|---|---|
| `<path>.smt2` | ours | fixpoint-rs |
| `<path>.lf.smt2` | liquid-fixpoint's Horn syntax: as flux wrote it, or, for LH, fq2horn's conversion | liquid-fixpoint |
| `<path>.fq` | LH only: the query as LH wrote it, in liquid-fixpoint's other syntax, LH's flags in its first line | liquid-fixpoint |
| `<path>.bfq` | LH only: the same query in liquid-fixpoint's binary format, as LH wrote it; liquid-fixpoint reads it faster | liquid-fixpoint |

LH's queries are big, up to 80 MB, so in `lh/` every file is gzipped, `.gz`, which makes them some 30 times smaller.
Every system has gzip, and both tools read a query from stdin:

    gzip -dc lh/pos/Map0.smt2.gz | fixpoint                   # fixpoint-rs
    gzip -dc lh/pos/Map0.lf.smt2.gz | fixpoint --stdin        # liquid-fixpoint

liquid-fixpoint reads only its Horn syntax from stdin, so a `.fq` or `.bfq` goes through a file:
`gzip -dc lh/pos/Map0.bfq.gz > Map0.bfq && fixpoint <flags> Map0.bfq`, with the flags of the `.fq`'s first line.

As last generated:

| Directory | Source | Queries |
|---|---|---|
| `flux/` | flux's regression tests, `tests/tests/{pos,neg}`, at flux commit `94a2273`; one directory per test | 1241 |
| `tock/` | the crates of verified tock that enable flux (`kernel`, `cortexm`, `rv32i`, `flux_support`), at tock commit `a866423` | 231 |
| `lh/` | liquid-haskell's tests, `tests/`, at liquid-haskell commit `6ceb3e4`, except those that need PLE; one directory per test directory | 1172 |

A flux query is one function's, named after flux's dump: `<crate>.<item path>.smt2`. An LH query is one module's,
named after it: `<test directory>/<module>.smt2.gz`. An LH query's `.fq` is kept to run liquid-fixpoint on as LH wrote it,
with the flags in its first line, and so check fq2horn's conversion. Its `.bfq`, which LH writes beside it, is kept
too: liquid-fixpoint reads it faster, and some queries only from it, as liquid-fixpoint writes some `.fq` in forms its
own parser rejects (24 here, e.g. `classes/pos/RealProps0`).

Nothing here was edited by hand: `gen.py` regenerates it all. The sources are flux (MIT), tock
(Apache-2.0 or MIT) and liquid-haskell (BSD-3-Clause); see their licenses.

## How it is made

`./gen.py flux tock lh` (or any of the three) clones each source at the latest commit of its default branch,
`flux-rs/flux`, `PLSysSec/tock` and `ucsd-progsys/liquidhaskell`, and builds what it needs from the clone: flux, with
`cargo xtask dist`, which bundles the solvers flux runs, for `flux` and `tock`; liquid-haskell's libraries, for `lh`;
and, for every corpus, `fq2horn.hs` against liquid-haskell's liquid-fixpoint, which converts the queries. All of it
goes to a temporary directory, or to `KEEP_WORK`, which is kept and reused: there the clones are in `src/`, flux's
build in `flux-dist/sysroot/`, and each corpus's queries in `<corpus>/dump/`. Then, for each corpus, two steps:

1. **Dump.** flux checks the source with `-Fdump-constraint`, which writes one query per function, in
   liquid-fixpoint's Horn syntax. flux's tests run one at a time through `flux-driver`, as flux's compiletest runs
   them; the 15 that need an auxiliary crate (`//@aux-build`) and the ignored ones are left out. tock's crates go
   through `cargo flux`; each crate dumps its dependencies' queries too, and only its own are kept. LH's tests are
   compiled with its plugin and `--save`, which writes each module's query, one test group of `tests/tests.cabal` at a
   time, as LH's test driver does. ghc is stopped as soon as the query is written: what LH does next, solving it and
   writing a prettified copy, takes most of the time and on some modules hangs. A module that others of its group
   import is then checked again without `--save`, as LH's tests check it, to write the interface they need.
2. **Convert.** The flux and tock query is kept as `.lf.smt2`, with the source paths in its comments made relative:
   `flux/` and `tock/` for the clones, `~/` for the home directory, and with the options that flux passes LF on its
   command line, `--allowho` and `--allowhoqs`, written first as `(fixpoint "--allowho")` and
   `(fixpoint "--allowhoqs")`, so LF solves it as flux does; `fq2horn --smt` (see `Lf2Smt.hs`) reads it with
   liquid-fixpoint's own parsers and writes it in our syntax, as `.smt2`, with the rewrites `tests/horn/README.md`
   lists. The LH query is kept as `.fq` and `.bfq`, as LH wrote it, and fq2horn converts it, in one run, to the Horn
   syntax, as `.lf.smt2` (see `fq2horn.hs` for how; a query that needs PLE is left out), and from the query in
   memory, with the same rewrites, to ours, as `.smt2`, where the sort variables of qualifiers are holes, not sort
   parameters. Only the query in memory has the type variables that each kvar's applications instantiate, LF's
   `$k[@a:=int]`, which are the kvar's sort parameters in ours: LF's Horn reader drops such substitutions, so
   `fq2horn --smt` on the `.lf.smt2` would give a kvar none. A form either doesn't know is an error, so no file is
   half-converted. The LH files are gzipped, without a time stamp, so the same query gives the same bytes.

At the end it prints each clone's commit and the queries that fq2horn can't convert. Its docstring
lists the environment variables, for timeouts, memory and parallelism.

`gen.py` needs Python 3, git and network access; rustup (for flux's toolchain) and cargo for `flux` and `tock`; and
ghcup's `ghc` of the version liquid-haskell's `cabal.project` names, and cabal, for every corpus.

**Recorded environment.** 2026-12-20; flux `94a2273` (2026-12-17); tock `a866423` (2026-10-27); liquid-haskell
`6ceb3e4` (2026-12-20).

Of the 1501 queries LH wrote, 251 need PLE and are left out, 2 have a form fq2horn can't convert, and 76 one that
`Lf2Smt.hs` can't (mostly `Set_card`, `coerce` and `lit`). Every flux and tock query converts. `./gen.py lh` takes
about 3.5 minutes on 32 cores, with the cabal store filled: ghc checks all of LH's tests in about 75 seconds; with the
dumps kept, converting all three corpora again takes 2 minutes, most of it the biggest LH query,
`esop2013-submission/Base`.

## Comparing

`./compare.py` runs liquid-fixpoint on each query's `.lf.smt2`, and on an LH query's `.bfq` too, and fixpoint-rs twice
on its `.smt2`: with the solver as a separate process, and through its API (`--api`). liquid-fixpoint solves the `.bfq`
with LH's options: the `.lf.smt2`'s `(fixpoint "--flag")` items, and `--non-lin-cuts` if the `.fq`'s first line has
`nonLinCuts = True`, as the `.lf.smt2` has it as cuts. It takes the corpora named, or all three. It times all four. It
writes a line per query to `target/corpus-compare.tsv` (or `TABLE`), and prints a summary: how the verdicts pair up, the
queries whose verdicts differ, the total times, and the queries where liquid-fixpoint on the `.bfq` or fixpoint-rs takes
at least twice as long as liquid-fixpoint on the `.lf.smt2`, or half as long. A query without a `.bfq`, flux's and
tock's, has `-` for that run's verdict and time. Queries that take both tools under 0.1 s, mostly process start-up, are
left out of the ratios. Options after `--` go to fixpoint-rs, in both runs. fixpoint-rs must be built with the solver's
API (the features `z3-api` and `cvc5-api`); the script checks before it starts. It runs one query at a time; `JOBS=n`
runs n at once, faster but with noisier times.

It also draws the times in `target/corpus-compare.html` (or `PLOT`), a page that needs nothing but a browser: each
tool's total time; a cumulative plot of the four, each tool's queries sorted from its fastest against the time spent so
far, which shows whether the time goes to the many fast queries or the few slow ones; the times of each query that takes
any tool 0.1 s or more, a row each; and a scatter plot per pair of tools (fixpoint-rs and `--api` against
liquid-fixpoint, `--api` against fixpoint-rs, liquid-fixpoint on the `.bfq` against it on the `.lf.smt2`, and
fixpoint-rs and `--api` against liquid-fixpoint on the `.bfq`), one point per query on log scales. Hovering names the
query, and a table below lists the slow queries' times and speedups. `./compare.py --replot` redraws the page from the
table, without running anything; a table from before the `.bfq` runs gives the page without them. `--serve`, after
either, then serves the page at `http://127.0.0.1:8000/` (or `PORT`) until interrupted; it reads the page on each
request, so a later run shows on reload.

On 2026-12-20, before the LH corpus, one at a time, with z3 for both: liquid-fixpoint takes 17.1 s for flux and tock and
fixpoint-rs 48.9 s. Most of the difference is in a few tock queries, the ones that are slowest for liquid-fixpoint too:

| Query | liquid-fixpoint | fixpoint-rs |
|---|---|---|
| `tock/rv32i/rv32i.pmp-simple-{impl#1}-configure_pmp-configure_region_pair` | 0.62 s | 22.4 s |
| `tock/kernel/kernel.allocator-{impl#1}-allocate_app_memory` | 0.17 s | 5.0 s |
| `tock/kernel/kernel.allocator-{impl#1}-allocate_ipc_region` | 0.08 s | 4.8 s |
| `tock/cortexm/cortexm.mpu-{impl#5}-configure_mpu` | 0.04 s | 3.2 s |

fixpoint-rs is faster on two: `tock/kernel/kernel.process_standard-{impl#1}-create` (liquid-fixpoint 1.9 s,
fixpoint-rs 0.44 s) and `tock/rv32i/rv32i.pmp-permissions_to_pmpcfg` (0.41 s, 0.03 s).
