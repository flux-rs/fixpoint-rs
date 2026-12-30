# Horn regression tests

Each `.smt2` file here is a task with an expected outcome. The test suite solves every file in `pos/`, `neg/` and
`examples/`, and checks its outcome. The files in `examples/` are the examples of the web page (`web/`). The files in `pending/` need a
feature that isn't supported yet.

## Origin

Most tests are the Horn tests of [liquid-fixpoint](https://github.com/ucsd-progsys/liquid-fixpoint) at commit
`6e57b83`, used under its license (`LICENSE`). They were translated to this syntax with the rules in
`tests/corpus/Lf2Smt.hs`. The tests that need PLE were left out.

These tests are new:

- `pos/ord-sort`, `neg/ord-sort` and `pos/sort-params` declare sorts with `declare-sort` and `declare-ord-sort`.
- `pos/kvar-sort-params` and `neg/kvar-sort-params` declare kvars with sort parameters.
- `neg/stale-scope` checks that weakening a head drops the guards of a kvar that was weakened since they were
  asserted.
- `pos/kvar-repeated-arg` has heads that pass a binder twice, which must still make the two arguments equal.
- `neg/kvar-two-uses` uses an eliminated kvar twice on one path, which must not share the values of its cubes' binders.
- `pos/fn-values` and `neg/fn-values` apply functions taken out of a datatype and an array, and use a polymorphic
  function at two instances.
- `neg/fn-sort-collapse` checks that values of different function sorts aren't confused, as one `apply` per pair of
  encoded sorts, LF's, would confuse them.
- `examples/` has short tasks written to be read. The web page shows them without the directive.
- `pos/bags` and `neg/bags` use each operation of the bag theory, and `pos/bags` a kvar whose solution needs a qualifier
  over bags.

## Directives

Each file starts with a directive: a comment line of the form `;@ name` or `;@ name: note`. The directive gives the
expected outcome.

| Directive | Meaning |
|---|---|
| `safe` | The constraint holds. |
| `unsafe` | The constraint doesn't hold. |
| `error` | The task must be rejected. |

Every file has exactly one directive. The note is free text, for example `;@ error: unbound variable`. An unknown
directive is an error.

## Pending tests

A test in `pending/` must not get its expected outcome yet. The test suite fails when one does: then move it to `pos/`
or `neg/`.
