# Experiments

Measurements behind design choices of fixpoint-rs. Each directory has a `run.sh`, its inputs, and the `results.txt`
it produced. Most experiments run liquid-fixpoint (LF) on its own Horn tests, or compare SMT encodings on z3 and
cvc5.

## Running

```sh
export LF_DIR=/path/to/liquid-fixpoint   # a checkout; its tests/horn are the inputs
export FIXPOINT=fixpoint                 # the liquid-fixpoint binary (default: fixpoint on PATH)
export TIMEOUT=60                        # seconds per run (default: 60)
./run-all.sh                             # runs every experiment and rewrites every results.txt
bash 03-elim-encoding/run.sh             # runs one experiment and prints to stdout
```

The scripts need `z3`, `cvc5`, `python3` and `awk`. Experiments 03 and 07 measure time: run them on an idle machine.

The recorded results are from 2026-12-17, with liquid-fixpoint commit `6e57b83`, z3 4.15.3 and cvc5 1.2.1. Every
`results.txt` starts with the versions it used. Timings are single runs on one machine: read them as orders of
magnitude. LF's verdict is read from its output (`Safe`, `Unsafe` or an error), not from its exit code, because it
exits with 1 both for errors and for unsafe results.

## 01. Verdicts on the Horn tests

Runs LF on every Horn test with z3 and cvc5. Both solvers agree on every file. All `pos` files are safe, and 23 `neg`
files are unsafe. The other four `neg` files are errors: three are rejected as intended, and `neg/test03` crashes LF
with `--eliminate=horn` but is unsafe without it.

This is why the test directives in `tests/horn` record the expected outcome rather than an exit code.

## 02. Tests that depend on implicit padding

With `Padding::Scope`, an eliminated kvar sees every binder in scope at all its occurrences. `clausify.py` rewrites a
file into clause form, where every head gets its own copy of the binders and guards on its path. That doesn't change
the meaning of Horn clauses, but it removes the sharing of binders that padding relies on.

`padding-example.smt2` is safe for LF, but unsafe for LF once clausified, and unsafe for z3's Horn engine. Across the
tests, only `pos/constant` and `pos/icfp17-ex2` change verdict. They are the only tests that need `Padding::Scope`;
`Padding::Explicit` agrees with the standard meaning of Horn clauses.

## 03. Encoding the solutions of eliminated kvars

`gen.py` builds a chain of kvars in which each kvar has two cubes that both use the previous kvar, so the expanded
solution of the last one has 2ⁿ cubes. It compares three encodings:

| Encoding | Meaning |
|---|---|
| LF | LF itself, with z3 |
| define-fun | one `define-fun` per kvar, with `exists` over its cubes' binders |
| shared instances | each kvar used through one Boolean guard, with constants instead of existentials |

Seconds on the valid variant (the invalid variant takes similar times):

| n | LF | z3 define-fun | cvc5 define-fun | z3 shared | cvc5 shared | cvc5 shared, `--decision=internal` |
|---|---|---|---|---|---|---|
| 12 | 30.6 | 5.5 | 0.005 | 0.005 | 0.094 | 0.007 |
| 16 | timeout | timeout | 0.006 | 0.006 | 2.9 | 0.008 |
| 128 | not run | not run | 0.058 | 0.21 | not run | 0.29 |

Expanding solutions is exponential, and so is `define-fun` with `exists` on z3. Shared instances are fast on z3, and
on cvc5 with `--decision=internal`, which is why cvc5 runs with that option. This is one synthetic family.

## 04. When uses may share an instance

In `two-uses.smt2`, two guards on the same path use the eliminated kvar `$k` with different arguments, and the right
verdict is unsafe. With one instance shared by both uses, both solvers answer `unsat`, which is unsound. With one
instance per use, they answer `sat`. Uses that hold at the same time need separate instances; only uses in different
cubes, which are alternatives, may share one.

## 05. Solver features

Both solvers support `check-sat-assuming` followed by `get-value` on the assumed literals, which batched weakening
would use to drop several candidates after one query. Both also keep declarations made inside `push`/`pop` after the
`pop` with `:global-declarations`, which lets the backends declare symbols when they are first needed.

## 06. What LF sends to the solver

Runs LF with `--save` on a few tests and counts the queries and bytes it sends. LF sends one `check-sat` per candidate,
each in its own `push`/`pop`, and asserts the whole left-hand side of a constraint again for every query. The files are
small, so this shows the pattern rather than the cost.

## 07. Sharing repeated subterms

`run.py` compares `let`, `define-fun` and `:named` for sharing repeated subterms, and the plain tree as a baseline:

- Inside one assertion, the three take the same time on both solvers.
- Across queries that repeat a large hypothesis, keeping its subterms named across `pop` is 3 to 4 times faster than
  sending them again. `:named` is the fastest way on cvc5, ties with `define-fun` on z3, and needs no sort.
- Names that pile up slow z3 down by about 2x after 320K unused names, and don't slow cvc5 down.
- cvc5 expands a shared arithmetic sum into a tree internally, whatever the encoding.

So repeated closed subterms are shared with `:named`, and the names are kept across `pop` with
`:global-declarations`. cvc5 rejects `:named` inside a binder, but names introduced earlier can be used there.
