# Horn regression tests

`pos/` and `neg/` are the Horn tests of [liquid-fixpoint](https://github.com/ucsd-progsys/liquid-fixpoint) at commit
`6e57b83`, under its license (`LICENSE`), and a few of our own, for what LF doesn't have: `pos/ord-sort`,
`neg/ord-sort` and `pos/sort-params` declare sorts with `declare-sort` and `declare-ord-sort`, and
`pos/kvar-sort-params` and `neg/kvar-sort-params` declare kvars with sort parameters, and `neg/stale-scope` checks
that a weakening doesn't keep the guards of a kvar that was weakened since they were asserted. We have changed LF's:

- Each file starts with a directive line (below).
- The PLE tests (`ple*`) are removed, since PLE is out of scope (PLAN.md), and so is the `define` in
  `neg/irregular_adt_00`, which only PLE uses.
- LF's command-line options in `(fixpoint "--flag")` lines are rewritten as our options, `(set-option :name value)`,
  or removed: `--scrape=X` is `:scrape X`, `--allowhoqs` is `:higher-order-qualifiers true`, `--eliminate=none` is
  `:eliminate-non-cut false`, `--eliminate=horn` and `--eliminate=some` are the default, and `--allowho` is
  removed, as higher-order values are always allowed here. Without `--allowho`, LF drops the parameters of each kvar
  whose sort is a function sort (polymorphic ones included), except its self parameters, and their arguments in its
  applications; the generated corpus drops them too. `pos/constant` and `pos/icfp17-ex2` set `:padding scope` (PLAN.md
  1.5). The generated corpus (`tests/corpus`) also drops the options that only choose how LF solves:
  `--non-lin-cuts`, `--auto-kuts`, `--no-env-reduction`, `--noslice`, `--explicit-kvars`, `--solver`, `--smtTimeout`
  and `--elimBound`; and `--no-string-theory`, as a query that holds with uninterpreted strings holds with SMT-LIB's.
- LF's `constant`, `define_fun` and `datatype` items are written with SMT-LIB's names, `declare-const`, `define-fun`
  and `declare-datatype`, and a datatype with SMT-LIB's syntax: `(declare-datatype List (par (T) ((nil) (cons (head T)
  (tail (List T))))))` for LF's `(datatype (List 1) ((nil ()) (cons ((head @(0)) (tail (List @(0)))))))`.
- LF's `(cast e sort)` is `e` in the generated corpus: LF's encoding erases it, and each of LH's annotates a value
  of that sort (see `LF.md`).
- LF's unsorted equality `(~~ a b)` is `(= a b)` in the generated corpus if `a` and `b` have one sort, and `(= a
  (unpack b))` if `a` is a list of `Char` and `b` a string, with `(declare-const unpack (func (String) (list
  Char)))`: LF encodes both as strings. Other uses, and `!~`, aren't converted.
- A qualifier names its sort parameters with `par`, as a datatype does: `(qualif Q (par (T0) ((v T0) (xs (List
  T0)))) e)` for LF's `(qualif Q ((v @(0)) (xs (List @(0)))) e)`. The generated LH corpus writes them as holes
  instead, `((v ?0) (xs (List ?0)))`, which are inferred from the body, as LF checks each instance of a qualifier
  and drops those that don't sort, where a sort parameter named by `par` is abstract. The generated corpus leaves
  out a qualifier that is the same as an earlier one but for its name and the names of its parameters: LH writes a
  qualifier again under another name for each module that has it, so Base's 822 qualifiers are 202.
- LF's `(distinct x sort)` declares `x`, as `constant` does, and makes it distinct from the other `distinct`
  constants of its sort, unless the sort is a function sort (polymorphic ones included). Here `x` is declared by one
  `declare-const`, even if a `constant` declares it too, and the `distinct` constants of each sort that isn't a
  function sort, if there are two or more, are one SMT-LIB-style `(distinct x y..)` item, after LF's last
  `distinct`.
- LF's map theory is written with SMT-LIB's array names, uncurried: `(Array k v)` for `(Map_t k v)`, `(select m i)`
  for `((Map_select m) i)`, `(store m i v)` for `(Map_store m i v)`, and `((as const (Array k v)) x)` for
  `(Map_default x)`.
- LF's sets are written with cvc5's names: `(Set a)` for `(Set_Set a)`, `set.empty` for `(Set_empty 0)`, and
  `set.singleton`, `set.union`, `set.inter`, `set.minus`, `set.member` and `set.subset` for `Set_sng`, `Set_cup`,
  `Set_cap`, `Set_dif`, `Set_mem` and `Set_sub`; `(Set_emp s)` is `(= s set.empty)`.
- LF's strings are written with SMT-LIB's names: `String` for `Str`, and `str.len`, `str.++`, `str.prefixof`,
  `str.suffixof` and `str.contains` for `strLen`, `strConcat`, `strPrefixOf`, `strSuffixOf` and `strContains`.
- LF's bitvectors are written with SMT-LIB's names: `(_ BitVec 32)` for `(BitVec Size32)`, `((_ int_to_bv 32) x)`
  for `(int_to_bv32 x)`, `(ubv_to_int x)` for `(bv32_to_int x)`, `#x01` for `(lit "#x01" (BitVec Size8))`, and
  `((_ rotate_right 7) x)` for `(app (_ rotate_right 7) x)`. Curried calls of the `bv` functions are uncurried.
- A sort that LF takes as uninterpreted because it doesn't know the name is declared, with SMT-LIB's `declare-sort`:
  `(declare-sort MUnit 0)` in `pos/scrape01`. The generated corpus declares every such sort with `declare-ord-sort`,
  as LF's sort checking lets `<`, `<=`, `>` and `>=` compare the values of any of them: a kvar's sort parameter
  instantiated at one that weren't ordered couldn't take a qualifier that compares values of the parameter's sort. A
  kvar's own sort parameters aren't declared. A sort that LF applies to different numbers of arguments, as LH does
  its abstract refinements, `Pred`, and the sorts it uses unapplied, is one sort per number of arguments: `Pred$2`
  for `Pred` applied to two.
- LH marks a type variable `a` that a class constraint makes numeric with a binder `a` of sort `num`, or `frac` if
  fractional, which LF looks up by name to let `a` unify with `int`, and LH makes every binder in scope a kvar's
  parameter. In the generated corpus such an `a` is `Int`, or `Real` (`numericSorts` in `tests/corpus/Lf2Smt.hs`),
  and its marks are dropped: the constants, binders and kvar parameters of sort `num` or `frac`, and their arguments
  in the kvars' applications. Nothing else mentions a mark, so no qualifier instance that takes one could be proved.
- LH declares a datatype's constructors, selectors and testers as constants too, which the datatype declares here: the
  generated corpus leaves those constants out.
- `_` is reserved, as in SMT-LIB, so a variable named `_` is named `_$`.
- A `forall` of a constraint binds its variable only, and its guard is an implication of its own:
  `(forall ((x Int)) (=> p c))` for LF's `(forall ((x Int) p) c)`, and `(forall ((x Int)) c)` where `p` is `(true)`.

## Directives

A directive is a comment line starting with `;@`, in the form `;@ name` or `;@ name: value`. In the spirit of rustc's
compiletest, they say what a file should do:

| Directive | Meaning |
|---|---|
| `safe`, `unsafe` | The expected verdict. |
| `error` | The input must be rejected. |

Every file has exactly one of these directives. Its value is a free-text note, e.g. `;@ error: unbound variable`.
Unknown directives are an error.

LF only checks exit codes, and it exits with 1 for both "unsafe" and errors, so several `neg/` files pass there through
an error. The directives record the outcome each file should actually have. For example `neg/test03` is `unsafe` here,
although LF crashes on it.

## Pending tests

`pending/pos` and `pending/neg` hold tests that need something not supported: LF's `numeric` sorts. A pending test must not have its expected outcome yet, so the tests fail when it
does: then move it back to `pos/` or `neg/`.
