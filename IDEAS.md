# Efficiency ideas

Eleven ideas for making fixpoint-rs faster are still open. They come from the last version of `PLAN.md`, removed in
commit `9e1741fb`. Reusing solver scopes across heads (the weakener's cursor) is already implemented and left out.

The biggest expected win is the shared-instance encoding of eliminated kvars. It is the only idea backed by a
measurement: it turns a timeout into milliseconds on a synthetic chain. The rest are unmeasured.
`tests/corpus/run_all.py` runs fixpoint-rs over the whole corpus and sums `stat` lines, so each idea can be measured
there before it lands.

## Encoding eliminated kvars

### Shared-instance encoding

Today `Hyps` substitutes each eliminated kvar's solution where it is used. On a chain where each `κ_i` has two cubes
that both use `κ_{i-1}`, that copies `κ_{i-1}` into both cubes, 2ⁿ times in all. The fix is to share one *instance*
of `κ_{i-1}` between alternatives.

An instance of `κ` is a Boolean guard `g`, constants for its arguments and for its cubes' binders, and the assertion
`g ⇒ (cube_1 ∨ .. ∨ cube_m)`. Inside a cube, a use of `κ'` is the guard of an instance of `κ'` plus equalities for
the arguments.

- Uses in different cubes of one instance are alternatives, so they share an instance of `κ'`.
- Uses in the same cube, or on the same path, hold at once and need separate instances, unless their arguments are
  identical terms. Sharing them is unsound.
- An instance also captures the constants for the binders above `ρ(κ)`. Only uses that agree on them may share it;
  they differ only inside another kvar's cube.
- Above a configurable number of instances, fall back to one `define-fun` with `exists` per kvar, which loses no
  precision.

This example must stay unsafe, because sharing the two uses of `$k` would make it safe:

```
(var $k (Int))
(constraint (and ($k 1) ($k 2)
  (forall ((x Int)) (=> ($k x) (forall ((y Int)) (=> ($k y) ((= x y))))))))
```

Measured on the chain (`experiments/03-elim-encoding`, z3 4.15.3, cvc5 1.2.1, 60 s limit):

| Encoding | n=12 | n=16 | n=64 |
| --- | --- | --- | --- |
| LF (z3) | 31 s | timeout | not run |
| z3, one `define-fun` with `exists` per kvar | 5.6 s | timeout | not run |
| cvc5, same | 0.005 s | 0.006 s | 0.02 s |
| z3, shared instances | 0.005 s | 0.006 s | 0.03 s |
| cvc5, shared instances | 0.1 s | 2.8 s | timeout |
| cvc5, shared instances, `--decision=internal` | not run | 0.008 s | 0.08 s |

The gain comes from sharing, not from turning `exists` into constants: solvers skolemize `exists` in hypotheses
anyway. This is one synthetic family, so the defaults per solver still need confirming on the corpus.

Suggested commits: instance allocation as a pure function from uses to instances; the encoder; the `define-fun`
fallback and its limit; differential tests. Done when random acyclic constraints get the same verdict from the naive,
shared and `define-fun` encoders under both paddings, and the chain at n=64 takes under a second on both solvers.

### Factored `define-fun` form

Sharing can also be written inside a `define-fun`: apply `κ_{i-1}` once to an existential argument, outside the
disjunction of `κ_i`'s cubes. Measure it against instances on the chain before building the instance encoder; if it
is as fast, it is simpler.

### `let`s inside binders

The printer names repeated subterms only outside binders, so a subterm that mentions bound variables is printed in
full each time. Bind a node that repeats inside a binder with a `let` at the innermost binder enclosing all its
occurrences, found from the DAG. This matters if the `define-fun` bodies get large; check transcripts for large
repeated subterms first.

### Drop redundant hypotheses from cubes

With `Padding::Explicit` on input that isn't well-scoped, `ρ(κ)` sits above the LCA, and a cube copies the binders
and guards between them. A group of those guards that shares no variables with the kvar's arguments or the rest of
the cube is satisfiable on its own and can be dropped. This needs a `Lang` method listing an expression's variables.
A group with a kvar guard can't be dropped this way.

## Predicate abstraction

### Deduplicate candidates

Deduplicate a kvar's candidates by their encoded term, as LF does. Terms are hash-consed, so equal terms are equal
handles. No result may depend on the iteration order of a hash map keyed by handles. Done when candidates that differ
only in the qualifier they come from are merged.

### Batched weakening

Today the weakener sends one query per candidate, as LF does. Instead, ask once whether any remaining candidate of a
head fails: assert the hypotheses and `(or (not q1) .. (not qn))`.

- `unsat` proves every candidate at once.
- `sat` gives a model that falsifies at least one candidate. Drop every candidate false in the model, then ask again.
- On `unknown`, or if the model drops nothing (possible under quantifiers), fall back to one query per candidate, so
  results never get weaker.

For example, with hypotheses `x >= 0` and `y = x + 1`, the model `x = 0, y = 1` drops `y = 0`, `y < 0` and `y = x`
in one query.

This needs reading Boolean values from a model in `Solver`. z3 has `Z3_solver_get_model` and `Z3_model_eval`; cvc5
has `cvc5_get_value`, which needs `produce-models` set before the first check. The process backend sends `get-value`,
printed without `:named`, which cvc5 rejects there.

Ship it behind an option, off by default, and set the default from measurements: queries, solver time and total
time, per solver. Done when the option gives the same solutions on random small constraints, and a test with a
quantified hypothesis takes the `unknown` path.

## Driver

### Solve independent parts in parallel

Split the constraint into parts that share no kvars, and solve each on its own thread with its own solver. The caller
makes solvers today, so it would pass a factory. Results must not depend on scheduling: the outcome with one thread
and with N must be the same. LF does the split in `Graph/Partition.hs`.

## Small changes to measure first

These two are cheap to try, but nobody knows whether they pay off.

- **Simplify trivial structure when terms are built.** Transcripts may carry empty cubes and kvars solved to
  `false`. Terms are built exactly as given today, so `true` and `false` survive into the query.
- **Let sibling binders share one SMT constant.** Today every binder gets its own constant for the whole solve, so
  siblings under an `and` declare separate constants.

## Later, if profiling asks for it

- **Free memory inside a living `SmtContext`.** Scoped sessions would release the terms they made. Today the arena
  only grows during a solve.
- **Share an arena across queries.** A failed query would then roll back to a checkpoint. The arena is append-only,
  except that `apply_def` gives an earlier definition its body, which needs an undo entry. Handles made after the
  checkpoint dangle after a rollback, and the names (`Names`) and the solver (`pop`) must roll back with the arena.
