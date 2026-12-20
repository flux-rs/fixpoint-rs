# Generated corpus

Queries that flux generates, each in two syntaxes, so liquid-fixpoint and fixpoint-rs can be compared on them:
`lf/<corpus>/<path>` is the query as flux wrote it, in liquid-fixpoint's syntax, and `<corpus>/<path>` is the same
query in ours, with liquid-fixpoint's verdict as its directive. Each file is one function's query, named after flux's
dump: `<crate>.<item path>.smt2`.

| Directory | Source | Queries |
|---|---|---|
| `flux/` | flux's regression tests, `tests/tests/{pos,neg}`, at flux commit `bc25ad7`; one directory per test | 1228 |
| `tock/` | the crates of verified tock that enable flux (`kernel`, `cortexm`, `rv32i`, `flux_support`), at tock commit `a866423` | 231 |

Unlike `tests/horn`, nothing here was edited by hand: `gen.sh` regenerates it all. The sources are flux (MIT) and
tock (Apache-2.0 or MIT); see their licenses.

## How it is made

`./gen.sh flux` and `./gen.sh tock` each do three steps:

1. **Dump.** The installed flux checks the source with `-Fdump-constraint`, which writes one query per function, in
   liquid-fixpoint's syntax. flux's tests run one at a time through `flux-driver`, as flux's compiletest runs them;
   the 15 that need an auxiliary crate (`//@aux-build`) and the ignored ones are left out. tock's crates go through
   `cargo flux`; each crate dumps its dependencies' queries too, and only its own are kept.
2. **Label.** The query is kept in `lf/`, with the source paths in its comments made relative: `flux/` for the
   flux checkout, `~/` for the home directory. liquid-fixpoint's `fixpoint` solves it. Its verdict, read from its
   output, is the directive: `;@ safe` or `;@ unsafe`, or `;@ error: ...` if it fails or takes over 60 s (none does).
3. **Convert.** `lf2smt.py` rewrites the query in our syntax, with the rewrites `tests/horn/README.md` lists. A form
   it doesn't know is an error, so no file is half-converted; today every query converts.

`gen.sh` needs flux installed (`~/.flux/sysroot`, or `FLUX_SYSROOT`), its toolchain, liquid-fixpoint's `fixpoint`
and `z3` on `PATH`, and checkouts of flux and tock beside this repository (or `FLUX_DIR` and `TOCK_DIR`). tock's
dependencies must be in cargo's cache, as it runs offline.

**Recorded environment.** 2026-12-20; flux `3c94519` (2026-11-26) installed; liquid-fixpoint 0.9.6.3.9; z3 5.0.0.

In the flux corpus, 574 queries are unsafe: all but 3 come from `neg/` tests. The 3 come from the `pos/` tests
`should_fail`, `macro-expansion` and `polymorphic_qualifier`. Every tock query is safe.

## Comparing

`./compare.py` runs liquid-fixpoint on each query of `lf/` and fixpoint-rs twice on the same query in ours: with the
solver as a separate process, and through its API (`--api`). It times all three. It writes a line per query to
`target/corpus-compare.tsv` (or `TABLE`), and prints a summary: how the verdicts pair up, the queries whose verdicts
differ, the total times, and the queries where fixpoint-rs takes at least twice as long as liquid-fixpoint, or half
as long. Queries that take both tools under 0.1 s, mostly process start-up, are left out of the ratios. Options after
`--` go to fixpoint-rs, in both runs. fixpoint-rs must be built with the solver's API (the features `z3-api` and
`cvc5-api`); the script checks before it starts. It runs one query at a time; `JOBS=n` runs n at once, faster but
with noisier times.

It also draws the times in `target/corpus-compare.html` (or `PLOT`), a page that needs nothing but a browser: each
tool's total time; a cumulative plot of the three, each tool's queries sorted from its fastest against the time spent so
far, which shows whether the time goes to the many fast queries or the few slow ones; the three times of each query that
takes any tool 0.1 s or more, a row each; and a scatter plot per pair of tools (fixpoint-rs and `--api` against
liquid-fixpoint, and `--api` against fixpoint-rs), one point per query on log scales. Hovering names the query, and a
table below lists the slow queries' times and speedups. `./compare.py --replot` redraws the page from the table, without
running anything. `--serve`, after either, then serves the page at `http://127.0.0.1:8000/` (or `PORT`) until
interrupted; it reads the page on each request, so a later run shows on reload.

On 2026-12-20, one at a time, with z3 for both: liquid-fixpoint takes 17.1 s for the whole corpus and fixpoint-rs
48.9 s. Most of the difference is in a few tock queries, the ones that are slowest for liquid-fixpoint too:

| Query | liquid-fixpoint | fixpoint-rs |
|---|---|---|
| `tock/rv32i/rv32i.pmp-simple-{impl#1}-configure_pmp-configure_region_pair` | 0.62 s | 22.4 s |
| `tock/kernel/kernel.allocator-{impl#1}-allocate_app_memory` | 0.17 s | 5.0 s |
| `tock/kernel/kernel.allocator-{impl#1}-allocate_ipc_region` | 0.08 s | 4.8 s |
| `tock/cortexm/cortexm.mpu-{impl#5}-configure_mpu` | 0.04 s | 3.2 s |

fixpoint-rs is faster on two: `tock/kernel/kernel.process_standard-{impl#1}-create` (liquid-fixpoint 1.9 s,
fixpoint-rs 0.44 s) and `tock/rv32i/rv32i.pmp-permissions_to_pmpcfg` (0.41 s, 0.03 s).

## Checking

`./check.sh` checks fixpoint-rs alone against the directives, in parallel: it runs fixpoint-rs
(`target/release/fixpoint`, or `FIXPOINT_RS`) on every query and prints each whose outcome differs from its directive.
Options after `--` go to fixpoint-rs: `./check.sh tock -- --solver cvc5`.

On 2026-12-20, 1435 of 1459 queries agree. The 24 others have known causes:

| Queries | Cause |
|---|---|
| 18 in `flux/` | Function sorts, which the lang rejects until L6. |
| 5 in `flux/` (`scrape00`, `scrape01`, `ptr_to_ref_join`) | They set `:scrape both`, and scraping (F5) isn't implemented. |
| `flux/pos/user_qualifiers/wildcard00` | A wildcard qualifier (F6). |
