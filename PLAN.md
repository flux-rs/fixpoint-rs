# fixpoint-rs: remaining work

A clean Rust rewrite of [liquid-fixpoint](https://github.com/ucsd-progsys/liquid-fixpoint) (LF). This lists what is
left to do, divided into PR-sized tasks; what is implemented is documented in the code.

**References**

| Name | Where |
|---|---|
| Paper | <https://arxiv.org/pdf/2607.12226>. Source of the algorithms: `Scope`, `Dep`, `Partition`, `Sol`, `Elim`, `Red`, `PredAbs`, `Weaken`, scraping. Ignore the proof-producing parts (certificates, Lean). |
| LF | commit `6e57b83`. Paths below are relative to `src/Language/Fixpoint/`. Source of the details. |
| flux | <https://github.com/flux-rs/flux>, commit `bc25ad7`. `lib/liquid-fixpoint` and `crates/flux-infer/src/fixpoint_encoding.rs`. Example of an external expression language. |

The experiments behind the decisions below are in `experiments/`; its README maps each decision to its evidence.

**Out of scope:** PLE and everything that only serves it (the `define` and `match` items, `--rewrite`, `--fuel`, the
interpreter), LF's `(fixpoint "--flag")` option lines, the `.fq` format, `--eliminate=existentials`, and proof
certificates.

Size is the expected diff including tests: **S** under 300 lines, **M** 300 to 600, **L** 600 to 900. Every L task
lists the commits it must be split into, each compiling and passing tests by itself.

**Rules for every task**

- Implement only what the task says. If an interface doesn't work, stop and report it; don't work around it.
- Public items are documented. No `unwrap`/`panic!` on input-dependent paths.
- Cloning an expression, sort list or constraint node in `fixpoint-core` needs a comment saying why.
- Tests that start a solver run on both z3 and cvc5.
- No new dependency unless the task names it or the PR description justifies it.
- The repository uses `jj`.

---

## Encoding eliminated kvars

### Design: shared instances

Sharing solutions in our own data structures is not sufficient: the SMT encoding must avoid the blow-up too. Measured
on a chain where each `κ_i` has two cubes that both use `κ_{i-1}` (z3 4.15.3, cvc5 1.2.1, 60s limit):

| Encoding | n=12 | n=16 | n=64 |
|---|---|---|---|
| LF (z3) | 31s | timeout | not run |
| z3, one `define-fun` with `exists` per kvar | 5.6s | timeout | not run |
| cvc5, same | 0.005s | 0.006s | 0.02s |
| z3, **shared instances** | 0.005s | 0.006s | 0.03s |
| cvc5, shared instances | 0.1s | 2.8s | timeout |
| cvc5, shared instances, `--decision=internal` | not run | 0.008s | 0.08s |

(Every finished run was also checked on an invalid variant, with correct answers and similar times. This is one
synthetic family; B1 repeats the comparison on real constraints. Scripts and full results:
`experiments/03-elim-encoding`.)

**Shared instances are the default encoding.** The win is not that existentials become constants: the solvers
skolemize `exists` in hypotheses anyway. It is that one instance is shared between alternatives, where substituting
solutions, as LF and the naive encoder (`Hyps` in `core::encode`) do, copies `κ_{i-1}` into both cubes of `κ_i`, 2ⁿ
times in all. Sharing can also be written inside a `define-fun`, by applying `κ_{i-1}` once to an existential
argument outside the disjunction of `κ_i`'s cubes; measure that *factored* form against instances on the chain before
Z2's encoder. An *instance* of `κ` is a Boolean guard `g`, constants for its arguments and for its cubes' binders, and
the assertion `g ⇒ (cube_1 ∨ .. ∨ cube_m)`. Inside a cube, a use of `κ'` is the guard of an instance of `κ'` plus
argument equalities.

- Uses in **different cubes** of one instance are alternatives, so they share an instance of `κ'`.
- Uses in the **same cube**, or on the same path, hold simultaneously and need separate instances, unless their
  arguments are identical terms. Sharing here would be **unsound**. Example, which must be *unsafe*:

  ```
  (var $k (Int))
  (constraint (and ($k 1) ($k 2)
    (forall ((x Int)) (=> ($k x) (forall ((y Int)) (=> ($k y) ((= x y))))))))
  ```

- An instance also captures the constants it uses for the binders above `ρ(κ)`, and may be shared only by uses that
  agree on them. They differ only when a use is inside another kvar's cube, where those binders may be fresh copies.

Constraints that repeatedly use a kvar twice in one cube still need exponentially many instances. Above a
configurable limit, fall back to the `define-fun` encoding, which loses no precision.

### Z2. Shared-instance encoding — L
*This is the hardest task to get right; reviewers should read the design above first. Commits:*

1. Instance allocation as a pure function from a set of uses to a list of instances, with no solver involved.
2. The encoder.
3. The `define-fun` encoder and the fallback limit. If its `exists` bodies get large, add the printer's `let`s
   inside binders: bind a node that repeats inside a binder with a `let` at the innermost binder enclosing all its
   occurrences, found from the DAG, with no change to `SmtContext`. Today a subterm that mentions bound variables is
   printed in full.
4. Differential tests.

*Accept:*
- A property test on random acyclic small constraints: naive, shared and `define-fun` encoders give the same verdict,
  under both paddings.
- The chain above with n=64 takes under a second on both solvers.
- The two-uses example above is unsafe.

### Z3. Fusion as a standalone operation — S
*Depends on: Z2.*

Public `zap::eliminate(constraint, kvars, padding)`, giving the solutions and a view of the residual constraint: which
heads remain, which guards are solved, and which kvars are left. It must work without `fix`. If all kvars were
eliminated, the residual can be checked directly. Fail cleanly if the requested kvars are cyclic. Clients can fold a
solution (`AcyclicSolutions`) into their own language.

*Accept:* a documented example calling only `zap`; a test eliminating a subset of the acyclic kvars.

### Z4. Drop redundant hypotheses from cubes — S
*Depends on: Z2. Optimization.*

When `ρ(κ)` is above the LCA (`Padding::Explicit` on input that isn't well-scoped), a cube copies the binders and
guards between `ρ(κ)` and the LCA. A group of those guards can be dropped if it shares no variables with the kvar's
arguments or with the rest of the cube: it is satisfiable on its own. This needs a `Lang` method listing the
variables of an expression. A group containing kvar guards can't be dropped this way.

*Accept:* Z2's property tests pass with this on and off; a test shows the query getting smaller.

---

## Predicate abstraction

### F1. Deduplicating candidates — S

Candidates of a kvar are deduplicated by encoded term, as LF does: terms are hash-consed handles, so equal terms are
equal handles, and no result may depend on the iteration order of a hash map keyed by handles.

*Accept:* duplicate removal on candidates that differ only in the qualifier they come from.

### F3. Batched weakening — M

An option, off by default: whether it pays off is unmeasured, and B1 decides. LF never reads a model: it sends one
query per candidate, as `fix::solve` does.

With the option on, ask whether *any* remaining candidate of a head fails: assert the hypotheses and
`(or (not q1) .. (not qn))`. `unsat` proves them all at once. `sat` gives a model, which falsifies at least one
candidate; every candidate false in it is dropped before asking again. For example, with hypotheses `x >= 0` and
`y = x + 1` and candidates `y >= 0`, `y > 0`, `y = 0`, `y < 0`, `y = 1`, `y <= 10`, `y >= x`, `y = x`, a model
`x = 0, y = 1` drops `y = 0`, `y < 0` and `y = x` at once. On `unknown`, or if the model drops nothing (it may
leave a candidate undecided under quantifiers), use one query per candidate, so results never get weaker.

Adds reading Boolean values from a model to `Solver`. The process backends print `get-value` terms without
introducing names: cvc5 rejects `:named` there.

*Accept:* same solutions with the option on and off, on random small constraints; a test with a quantified
hypothesis that takes the `unknown` path; query counts in the statistics. B1 measures it against one query per
candidate (queries, solver time, total time, per solver) and sets the default from the result.

### F4. Reusing solver context — M
*Depends on: F3.*

Today weakening a head asserts the hypotheses on its path in a new scope, and pops. Instead, keep the solver scopes
of the current tree path, so sibling heads share their prefix: to visit another head, pop to the lowest common
ancestor and push down. A scope records the versions of the cut kvars it depends on (including through eliminated
kvars), and is rebuilt if any of them changed.

*Accept:* same solutions as F3 on random constraints; a test in which a stale scope would give a wrong answer; fewer
bytes sent.

### F5. Scraping qualifiers — M

`trait Inspect: Lang { /* conjuncts(e), literals(e), build a qualifier body from an expression */ }`, implemented by
the lang's `Arena`, and scraping from nothing, heads, or heads and guards, as the option `:scrape none|head|both`
(already parsed) says. At most 3 parameters, as in LF. Deduplicate up to renaming of parameters.

*Refs:* LF `Horn/Info.hs`. The paper describes additional levels; leave room in the option type but don't build them.
*Accept:* small versions of `scrape00` to `scrape03`; `pos/scrape00` and `pos/scrape01` leave `NOT_PROVED_YET` in
`crates/fixpoint-lang/tests/check.rs`.

### F6. Wildcard parameters — S
*Depends on: F5.*

Wildcard parameters (`x#`) range over the constraint's literals of matching sort. They are rejected today.

*Accept:* small versions of `wild_lits00` and `wild_lits01`, which leave `NOT_PROVED_YET`.

---

## Driver

### D1. Driver — S

`core::verify` lacks limits, statistics, and the solutions of eliminated kvars in its `Outcome`. The caller still
sets the solver up (`ArenaEncoder::new` and its assertions).

*Accept:* small constraints mixing cut and eliminated kvars, in particular a cut kvar whose readers see it only through
an eliminated one; with elimination on or off, a verdict never goes from safe to unsafe by turning it on.

### D2. Independent parts in parallel — M
*Depends on: D1. Optional.*

Split the constraint into parts that share no kvars, and solve them on several threads with one solver each, through
a factory the caller passes, since the caller makes solvers today. Results must not depend on scheduling.

*Refs:* LF `Graph/Partition.hs`.
*Accept:* same outcome for 1 and N threads.

---

## Language

### L6. Higher-order values — M

Function-sorted values are encoded through one `apply` per argument and result sort. Missing:

- `lam`, an `Unsupported` error today: a fresh symbol with a defining axiom, handed to the core through `Env`, which
  asserts it and asserts it again after a `pop` removes it. LF's fixed limit on lambda arguments isn't needed.
- A global applied to fewer arguments than it takes, as a value (`a function-sorted value` in `ir/encode.rs`).
- A definition applied in its own body, directly or not, is an error only when encoded; rejecting it in
  elaboration, with a span, would be better.

*Refs:* LF `Defunctionalize.hs`, `elabApply` in `SortCheck.hs`.
*Accept:* `hof_qual` leaves `NOT_PROVED_YET`, `qual-poly-constant`, and new lambda tests (no Horn test uses `lam`).

### L8. Higher-kinded sorts: what is left — S

- Tests in `tests/horn`: a kvar instantiated at a declared sort; partial application at `(Either Int)`; wrong-arity
  errors; a higher-kinded placeholder that escapes.
- A hole written applied, `(?m Int)`, is an error.
- `FieldSort::Param(n, args)` describes a parameter applied to sorts for `declare_const`, but no backend uses the
  arguments, and the client can't tell what they mean. Find a description of a polymorphic declaration that doesn't
  need it.
- Two polymorphic sorts unify only if their parameters are in the same order: popl18's `Solver` has
  `(par ((A 1) B) ..)` against `(par (A (B 1)) ..)`, which LF unifies.
- T1613 and T1120A: LH passes values of sort `MyId a` to a kvar whose parameter has the bare sort `MyId`, its
  refinement of the head, which LF never checks.

---

## Integration

### T1. Regression harness — S

The CLI is done. The harness runs every test file on z3 and cvc5 and compares the **outcome kind**. It passes no
options: files set their own. Files that need an unmerged task go in `tests/horn/pending/`, and the harness fails if
one of them passes.

*Accept:* everything outside `tests/horn/pending/` passes.

### T2. Printing solutions, and JSON — M
*Depends on: T1, D1.*

Print cut and eliminated solutions as readable formulas, through `Printer`, the core's printing trait. JSON
output with status, failing tags, solutions and statistics, close to what flux reads today (`VerificationResult` in
its `lib/liquid-fixpoint/src/lib.rs`).

*Accept:* snapshot tests; a solution that is exponential when expanded prints with sharing.

### T3. An external language, modelled on flux — M

An example crate implementing `Lang` for a cut-down version of flux's expressions: structured variables (local,
global, constructor), application with sort arguments, quantifiers. No string names and no use of `fixpoint-lang`.

This is the real test of the `Lang` and `Encoder` interfaces. Changes it forces in `Lang` go in separate PRs.

*Accept:* it solves a task with cut and eliminated kvars; the PR lists every place where the trait was awkward.

### B1. Benchmarks and encoding defaults — M
*Depends on: T1.*

Synthetic families (the chain above, wide conjunctions, deep nesting, many qualifiers) and the `.smt2` files in
[LeanHorn/flex-benchmarks](https://github.com/LeanHorn/flex-benchmarks), downloaded by a script rather than copied:
check its license first. Report time, query count and bytes, against LF when a `fixpoint` binary is available.

- Confirm or change the per-solver defaults of the shared-instance encoding, which come from experiments run on older
  solver versions (z3 4.15.3, cvc5 1.2.1).
- Check transcripts for trivial `true`/`false` structure (empty cubes, kvars solved to `false`), and measure whether
  simplifying it when terms are built helps; terms are built as given today.
- Check binder bodies for large repeated subterms, which would call for the printer's `let`s inside binders.
- Measure F3's batched weakening against one query per candidate, and set its default.
- Sibling binders could share one SMT constant; measure whether it pays off.

### B2. Differential testing against LF — M
*Depends on: T1.*

Generate random well-sorted `.smt2` tasks, compare with LF using `Padding::Scope`, and shrink disagreements. Known
and intended differences are listed in the repository with reasons. Before it, check `Partition`'s choice of cut
kvars against LF's `Graph/Deps.hs`: it was written from memory of it.

---

## Later, if needed

- If an arena is ever shared across queries, roll a failed query back to a checkpoint: the arena is append-only,
  except that `apply_def` gives an earlier definition its body, which needs an undo entry. Handles made after the
  checkpoint dangle after a rollback, and the name table (`Names`) and the solver (`pop`) must roll back with the
  arena.
- Freeing inside a living `SmtContext` (scoped sessions that release what they made), if profiling asks for it.
- The solvers' own higher-order features (z3's arrays, cvc5's higher-order logic), as a backend setting.
- Bags, finite fields, `concat` of bitvectors, and `set.complement`, when a test needs them.
