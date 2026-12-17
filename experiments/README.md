# Experiments behind PLAN.md

These are the measurements behind the decisions in `PLAN.md`. Each directory has a `run.sh`, its inputs, and the
`results.txt` it produced. The sections below summarize what each result shows and which decision it supports.

## Running

```sh
export LF_DIR=/path/to/liquid-fixpoint   # checkout; its tests/horn is the corpus
export FIXPOINT=fixpoint                 # liquid-fixpoint binary (default: fixpoint on PATH)
export TIMEOUT=60                        # seconds per run (default 60)
./run-all.sh                             # about 15 minutes; rewrites every results.txt
bash 03-elim-encoding/run.sh             # or one experiment, printing to stdout
```

Needs `z3`, `cvc5`, `python3` and `awk`. Run `03-elim-encoding` alone on an idle machine, since it measures time.

**Recorded environment.** 2026-12-17; liquid-fixpoint commit `6e57b83`, binary 0.9.6.3.9; z3 4.15.3; cvc5 1.2.1;
60 s timeout. Every `results.txt` starts with these versions.

**Limits.** Timings are single runs on one machine. Treat the order of magnitude as the result, not the digits.
Verdicts are read from liquid-fixpoint's output (`Safe`, `Unsafe`, or an error), not from its exit code, because it
exits with 1 for errors as well as for unsafe results.

## Summary

| Decision in PLAN.md | Evidence |
|---|---|
| Expected outcomes in the test manifest (P1) | 01 |
| `Padding::Explicit` by default; `pos/constant` and `pos/icfp17-ex2` run with `Padding::Scope` (1.5, Part 3 item 1) | 02 |
| Shared-instance encoding of eliminated kvars, with `define-fun` as a fallback (1.6, Z2) | 03 |
| cvc5 runs with `--decision=internal` (S2) | 03 |
| Uses that hold at the same time get separate instances (1.6, Z2) | 04 |
| Batched weakening via `check-sat-assuming` and models (F3); lazy declarations through `:global-declarations` (S2) | 05 |
| Batched weakening (F3) and scope reuse (F4) are worth doing | 06 |

Some decisions don't rest on an experiment, so this directory doesn't cover them:
- candidate generation and how self arguments are used, taken from LF's source;
- LF's cut heuristic (Part 3 item 4);
- starting kvars with self arguments from all candidates (Part 3 item 3), which follows `pos/self02`'s comment;
- the suspected bitvector width bug, which comes from reading LF's `Smt/Theories.hs`: `bv8_to_int` and `bv16_to_int`
  are built with `bv2i cfg 32` and `bv2i cfg 64`.

---

## 01. Baseline verdicts on the regression suite

**Question.** What does liquid-fixpoint actually conclude on each of the 88 files in `tests/horn`, and which features
does each use?

**Method.** Run every file on z3 and cvc5. Record the verdict and the features found by grepping the file.

**Result.** z3 and cvc5 agree on every file.

| Group | Count | Verdict |
|---|---|---|
| `pos` | 61 | safe |
| `neg` | 23 | unsafe |
| `neg` | 4 | error |

The four errors are not unsafe verdicts:

| File | LF's error | Cause |
|---|---|---|
| `neg/irregular_adt_00` | Non-regular datatype | The test intends this |
| `neg/T523` | Constraint with free vars | The test intends this |
| `neg/test04` | Cannot unify | The test intends this |
| `neg/test03` | `called elim on cyclic constraint` | LF crashes because of `--eliminate=horn`. Without that line it is unsafe. |

**Supports.** The manifest in P1. It records outcomes rather than exit codes: `error` for `T523` and `test04`,
`unsafe` for `test03`. It also gives the list of PLE files (the 11 `ple*` files use `--rewrite`) and of
`irregular_adt_00`, which uses `define`.

## 02. Which tests depend on implicit padding

**Question.** LF lets an eliminated kvar see every binder in scope at all its occurrences. Which tests rely on that?

**Method.** `clausify.py` rewrites a file into clause form: every head gets its own fresh-named copy of the binders
and guards on its path. Under the standard meaning of Horn clauses this changes nothing. What it does remove is
sharing of binders between occurrences, which is all that padding can use. Each test was solved before and after.

`padding-example.smt2` is a minimal case. It is checked three ways: LF on the original file, LF on the clausified
file, and z3's own Horn engine on the same clauses (`padding-example.chc.smt2`).

**Result.**

| Run on `padding-example` | Verdict |
|---|---|
| LF, original | safe |
| LF, clausified | unsafe |
| z3 Horn engine | unsat, i.e. unsafe |

Across the suite, 2 of 88 files change verdict: `pos/constant.smt2` and `pos/icfp17-ex2.smt2`, both safe → unsafe.

**Supports.** `Padding::Explicit` agrees with the standard Horn semantics (z3's engine) and keeps 86 of 88 verdicts.
The other two need `Padding::Scope`.

**Caveat.** Clausifying could change LF's behaviour in other ways too, for example which kvars are cut or which
candidates are generated. That only one kind of change appears, and that the example agrees with z3's Horn engine,
suggests nothing else interferes. It is strong evidence, not a proof.

## 03. Encoding solutions of eliminated kvars

**Question.** Expanding solutions as trees is exponential when solutions share sub-solutions. Which encoding avoids
that, on each solver?

**Method.** `gen.py` builds a chain: `k0(z)` holds for `z = 0`, and each `k(i)` has two clauses `k(i-1)(y) ⇒ k(i)(y+1)`
and `k(i-1)(y) ⇒ k(i)(y+2)`. The check `k(n)(y) ⇒ y ≤ B` is valid for `B = 2n` and invalid for `B = 2n-1`. All kvars
are acyclic, and expanded solutions have 2^n cubes. Each encoding was run on both variants:

| Encoding | Meaning |
|---|---|
| liquid-fixpoint | LF itself, with z3 |
| define-fun+exists | one `define-fun` per kvar, whose body has `exists` over the cube binders |
| shared instances | existentials replaced by constants, each kvar used through one Boolean guard (PLAN.md 1.6) |

**Result** (seconds, valid variant; the invalid variant has similar times and was always answered correctly):

| n | LF | z3 define-fun | cvc5 define-fun | z3 shared | cvc5 shared | cvc5 shared, `--decision=internal` |
|---|---|---|---|---|---|---|
| 8 | 0.16 | 0.04 | 0.004 | 0.005 | 0.008 | 0.005 |
| 10 | 1.4 | 0.35 | 0.005 | 0.006 | 0.024 | 0.007 |
| 12 | 30.6 | 5.5 | 0.005 | 0.005 | 0.094 | 0.007 |
| 14 | timeout | timeout | 0.005 | 0.005 | 0.44 | 0.008 |
| 16 | timeout | timeout | 0.006 | 0.006 | 2.9 | 0.008 |
| 64 | not run | not run | 0.020 | 0.035 | not run | 0.067 |
| 128 | not run | not run | 0.058 | 0.21 | not run | 0.29 |

The second table varies cvc5's options on the shared-instance encoding, n=16:

| Option | Time | Speedup |
|---|---|---|
| default, `--decision=justification`, `--no-static-learning` | about 2.8 s | none |
| `--decision=internal` | 0.009 s | yes |
| `--arith-rewrite-equalities` | 0.005 s | yes |

**Supports.**
- LF's expansion is exponential. Sharing solutions in our own data structures is not enough: the SMT encoding has to
  share too.
- `define-fun` with `exists` is fine for cvc5 but exponential for z3.
- Shared instances are fast on z3, and on cvc5 with `--decision=internal`. Together these give the default encoding,
  with `define-fun` as the fallback (Z2), and cvc5's option (S2).

`--arith-rewrite-equalities` would also work. `--decision=internal` was preferred because it isn't specific to
arithmetic, but neither has been tried on real constraints yet: that's task B1.

**Caveat.** This is one synthetic family, chosen to show the blow-up. B1 repeats the comparison on real constraints.

## 04. When uses may share an instance

**Question.** With shared instances, may two uses of the same eliminated kvar share one instance?

**Method.** In `two-uses.smt2`, `$k` holds of 1 and of 2, and two guards on the same path use it with different
arguments, so the correct verdict is unsafe. Two encodings of the check are given to both solvers: one instance shared
by both uses (`two-uses-shared.smt2`) and one instance per use (`two-uses-separate.smt2`).

**Result.**

| Run | Result | Meaning |
|---|---|---|
| LF on `two-uses.smt2` | unsafe | correct |
| One shared instance, z3 and cvc5 | `unsat` | claims safe: **unsound** |
| One instance per use, z3 and cvc5 | `sat` | unsafe: correct |

**Supports.** The rule in PLAN.md 1.6: uses that hold at the same time need separate instances. Only uses in
different cubes, which are alternatives, may share one. This example is also one of Z2's acceptance tests.

## 05. Solver features

**Question.** Do both solvers support what batched weakening and lazy declarations need?

**Method and result.**
- `check-sat-assuming.smt2`: assumes candidate literals, then reads the model's value for each candidate with
  `get-value`. Both solvers answer `unsat`, `sat`, and a model in which `(> x 1)` is false. That is the
  information F3 uses to drop several candidates after one query.
- `global-declarations.smt2`: declares a function, a definition and a polymorphic datatype inside `push`/`pop`, then
  uses them after the `pop`. Both solvers accept it and answer `unsat`.

**Supports.** F3's design, and S2's use of `:global-declarations` so that symbols can be declared when first needed,
at any scope depth.

## 06. What liquid-fixpoint sends to the solver

**Question.** How many queries does LF make, and how much does it resend?

**Method.** Run LF with `--save` and count the `check-sat` commands and bytes in the saved transcript. The transcript
of `pos/self01` is included in full.

**Result.**

| File | `check-sat` count | Bytes sent |
|---|---|---|
| `pos/self01` | 8 | 3,716 |
| `pos/sum-rec` | 5 | 3,399 |
| `pos/scrape02` | 6 | 11,490 |
| `pos/scrape03` | 3 | 3,904 |
| `pos/flux-no-anf-dup` | 1 | 15,695 |
| `pos/arbitrary-kvar-arg-cyclic` | 84 | 22,335 |

The `self01` transcript shows one `push`/`assert (not q)`/`check-sat`/`pop` per candidate, and each constraint
asserting its whole left-hand side again.

**Supports.** That batching (F3) and scope reuse (F4) address real costs. These files are small, so the numbers show
the pattern, not the size of the gain; B1 measures that.
