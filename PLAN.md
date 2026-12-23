# fixpoint-rs: implementation plan

A clean Rust rewrite of [liquid-fixpoint](https://github.com/ucsd-progsys/liquid-fixpoint) (LF), divided into
PR-sized tasks that can be delegated independently.

- **Part 1** is the design every task must follow.
- **Part 2** is the task list.
- **Part 3** records decisions that can still be changed cheaply.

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

---

# Part 1. Design

## 1.1 Crates

```
crates/
  fixpoint-smt/    SmtContext trait, term arena and printer, solver trait, z3/cvc5 process backends, z3 and cvc5
                   bindings (features)
  fixpoint-core/   Lang trait, constraint tree, graph, zap (fusion), fix (predicate abstraction), driver
  fixpoint-lang/   built-in language: .smt2 parser, sorts, sort checking/elaboration, impl of Lang
  fixpoint-cli/    the `fixpoint` binary and the regression harness
```

`fixpoint-core` depends on `fixpoint-smt`, never on `fixpoint-lang`. A client such as flux depends only on
`fixpoint-core`. Inside `fixpoint-core`, `zap` and `fix` don't depend on each other: each can be called alone, and only
`driver` uses both.

## 1.2 LF's mistakes and what replaces them

| LF today | Here |
|---|---|
| The nested constraint is flattened to `BindEnv` + `SubC` + `WfC`; each constraint carries its whole environment, and later passes try to shrink it again (`EnvironmentReduction.hs`) | Keep the tree, in an arena. A head's environment is its path to the root. |
| Solutions of eliminated kvars are re-expanded as a new expression tree at every use | Solutions stay as a shared DAG and are encoded once per needed instance (1.6) |
| Substitution rewrites expressions, with renaming passes (`uniq`, `renameAll`, `wfcUniqify`) to avoid capture | Never substitute into expressions. Encode them under an environment (1.4). |
| Names are strings with structure encoded in them (`nnf_arg$##k##0##k`) | Dense integer ids inside; client names are an associated type |
| One solver round trip per candidate qualifier | Optionally one query for all candidates of a head, with models to discard many at once (F3), kept if B1 shows it pays off |
| Expressions are printed as trees; only binder predicates are named once (`bind$i`) | Repeated closed subterms are named once per solver session with `:named` (1.7) |
| Every constraint resends its full left-hand side | Solver scopes follow the tree, so sibling heads share their prefix (F4) |
| Kvars are always padded with the scope during fusion | `Padding::Scope` by default, `Padding::Explicit` on request (1.5) |
| One expression type with casts, kvars, substitutions and elaboration artefacts | Parsed AST and elaborated IR are different types; kvars are part of constraints, not expressions |
| `Int` mixes with `Real` and with `numeric` sorts, and elaboration inserts conversions, to accommodate Liquid Haskell's overloaded literals | flux's rule: integer literals and arithmetic get numeric sort variables, which only `Int` or `Real` solves, and `Int` never mixes with `Real` (L3) |
| Failures are thrown from anywhere and share an exit code with "unsafe" | `Result` everywhere; *safe*, *unsafe* and *error* are distinct outcomes |

## 1.3 Constraint tree

```
c ::= head p tag | head κ(e..) tag | c ∧ .. ∧ c | ∀ x:s. c | guards → c        guard ::= p | κ(e..)
```

- `Constraint<L: Lang>` owns flat vectors indexed by `CstrId`, `BinderId`, `KVarId`, `HeadId`. Nodes store their
  parent, depth and pre/post-order numbers, so ancestor tests are O(1) and paths need no allocation.
- It is **immutable once built**. Passes return side tables indexed by id (sets, assignments, solutions), not
  modified copies. "Eliminated" and "live" (C4) are bitsets.
- Construction goes through a builder. `finish` rejects a node with two parents, a node the root doesn't reach, an
  undeclared kvar, wrong kvar arity, and two `forall`s that bind the same variable.
- **The variables of the `forall`s are distinct.** A variable then identifies its binder wherever it is used, with
  no walk up the path: `ρ(κ)` (1.5) compares variables directly, and the encoder will rely on it too. With
  shadowing, computing `ρ(κ)` would be quadratic in the depth. The lang meets it by giving each `forall` a fresh
  variable (L4), and so does flux's encoding (a fresh `LocalVar` per `ForAll`).
- Kvar declaration: name, argument sorts, and `self_args: usize`, with `0 <= self_args <= arity`.

## 1.4 Abstracting over expressions and names

This is the most important interface. Two traits describe the client's expression language, and the core's
algorithms take a value of each alongside the `Constraint<L>`:

- **`Lang`** describes what a constraint holds: its associated types, and the little the core needs to look at
  without encoding (`as_var`, `is_func_param`, the qualifiers' `match_param`). It is implemented by whatever the
  client needs to look inside its expressions: the lang implements it on its `Arena`. The core knows a kvar's
  parameters only by their number: it asks about them by the kvar's name and a position, and the client keeps their
  sorts.
- **`Encoder<L, C>`** encodes into the backend `C: SmtContext` (S1, S4, S5). It is a separate value because it keeps
  what the client's declarations returned in `C` (a `C::Fun` per global, a `C::SortCtor` per datatype, a `C::Def`
  per definition). That depends on the backend, so it can't live in a `Lang` value: the constraint's type fixes
  `L` before any backend exists.

**There is no preamble in the core.** The caller makes the solver (D1 takes one), declares in it what its
expressions need, asserts its axioms before any `push`, and builds its `Encoder` from what the declarations returned.
The lang does all three in `ArenaEncoder::new(&task, cx)`, which returns the encoder and the assertions to make.
Only D2, which makes a solver per thread, would need the core to make solvers, through a factory the caller passes.

```rust
trait Encoder<L: Lang, C: SmtContext> {
    type Error: From<fixpoint_smt::Error>;
    /// A name for the SMT constant of `v`, for readable transcripts.
    fn hint(&self, v: &L::Var) -> &str;
    /// The sort of a binder, over its sort parameters, for the backend to declare or quantify its constant.
    fn sort(&mut self, s: &L::Sort, cx: &mut C) -> Result<ConstSort<C>, Self::Error>;
    /// A guard, a concrete head or a kvar argument; its variables get their terms from `env`, at their instances.
    fn expr(&mut self, e: &L::Expr, env: &Env<L, C>, cx: &mut C) -> Result<C::Term, Self::Error>;
    /// The body of `q`, with its parameters bound to `args` and its sort parameters to what `su` binds.
    fn qual(&mut self, q: &L::Qual, args: &[C::Term], su: &Subst<L>, cx: &mut C) -> Result<C::Term, Self::Error>;
}

/// The backend's constant of each variable in scope. Only the core binds; the client reads with `get(v, inst, cx)`,
/// or `value(v, cx)` for a polymorphic kvar argument.
struct Env<L: Lang, C: SmtContext> { vars: FxHashMap<L::Var, C::Const> }

/// Only needed for scraping and for wildcard (literal) qualifier parameters.
trait Inspect: Lang { /* conjuncts(e), literals(e), build a qualifier body from an expression */ }
```

`SmtContext` (in fixpoint-smt) builds terms, sorts and declarations in the backend's representation: a method per sort
(`int_sort`, `array_sort`, `func_sort`, `app_sort`, ...), `declare_sort`, `define_datatypes`, `declare_const`,
`instance`, `value`, `apply`, `declare_def` and `apply_def`, `lit`, `op` for theory operators, `app` (of a constructor
or selector), `instantiate` (a constructor at an instance of its datatype), `tester` and `quant`.

Polymorphism and function values are the backend's alone. `declare_const` declares a constant at a sort over sort
parameters, given as a `FieldSort` over `Param(n)`: none if it is ground. `instance` gives a constant at ground
sorts, as a term, and `apply` applies any function-sorted term; clients pass no sorts to it. Function values are
encoded as LF encodes them: every function sort is one uninterpreted sort, applied through an `apply` function per
pair of argument and result sorts, declared when first used, and every call goes through it. Terms carry their sorts,
including the sort of an instance of a shared constant, so `apply` knows which `apply` function to use. The solvers'
own higher-order features (z3's arrays, cvc5's higher-order logic) may come later as a backend setting.

A polymorphic constant is one value, whatever its instances: `value` gives it, and a cube equates a polymorphic kvar
argument with the kvar's parameter through it, once, so the equality holds at every instance the solution uses. A
constant of a function sort, polymorphic or not, is one value shared by all its instances, as in LF. A polymorphic
constant of another sort is a value of the uninterpreted sort too, and its instance at `S` is an uninterpreted
function of it, one per encoded sort `S`. `quant` takes its variables' sorts over sort parameters too, gives the body
constants, used through `instance` and `value`, and binds each once. So the `exists` of a cube quantifies its
binders, polymorphic or not, at their sorts. Every backend implements this. In z3 and cvc5, a function sort and the
sort of polymorphic values are one sort `Fn`, a function sort with the id of its argument and result sorts, and a
function term carries that id, so a function taken out of an array or a datatype can't be applied. cvc5 binds a
quantifier's variables as bound variables, not constants. The `TermArena` interns a function sort as its own sort,
printed as `Fn`, and wraps a function term with its sort.

In fixpoint-lang the variable of a constraint's `forall` and a kvar's parameter may be polymorphic, written `(par (T..)
..)`. Each use of the variable is at an instance, inferred as a global's is, except where a polymorphic sort is
expected, as by a kvar's parameter: a `forall`'s variable or a constant is passed whole there, at its own sort, which
unifies with the expected one. Two polymorphic sorts unify if their binders have the same parameters, by position,
and their bodies unify with the parameters instantiated with the same placeholders, as rustc does: the placeholders
are made in a new universe, and an inference variable, which has the universe it was made in, stands only for sorts
whose placeholders are of its universe or earlier. No parameter or inference variable stands for a polymorphic
sort, so no qualifier parameter matches a polymorphic kvar parameter. Every local binder (a
quantifier's, an axiom's, a `let`, a `lam`, the parameters of definitions and qualifiers) is ground: its sort's
parameters would nest in those of the enclosing qualifier, which sorts can't express. So a kvar's parameters are the
only place a polymorphic sort nests.

A kvar may have sort parameters, `(var $k (par (T..) (sort..)))`, as LF's kvar applications instantiate type
variables (`$k[@t:=s]`). The kvar's signature is a `Binder` of them, with a domain each, over the sorts of its
parameters, which the arena keeps by the kvar's name. Sort parameters are de Bruijn indices from the innermost
binder, so in a polymorphic parameter `(par (A) (func (A) T))` the sort's own `A` is the parameter 0 and `T` is 1;
a `SortKind::Forall` is a `Binder` too. Each application instantiates them with fresh
inference variables, which its arguments bind, and the `KVarApp` records the instance (`Lang::Inst`). An argument
passed whole unifies with the parameter's polymorphic sort, whose placeholders are of a universe after that of the
kvar's instance, so `T` never stands for `A`. Once the constraint is
elaborated, each sort parameter gets the smallest domain (`Numeric`, `Ord`, `BitVec` or `Any`) of the sorts the
applications instantiate it at: a qualifier's sort parameter matches it if its own domain contains that one, so
qualifier matching runs once per kvar, against the declared sorts, and a candidate is encoded at each application's
instance: `Encoder::qual` takes it, and instantiates the kvar's sort parameters in the sorts the qualifier's are
bound to. Elimination solves a kvar with its heads' cubes, and a head at an instance gives a cube at that
instance, so `Partition` cuts a kvar whose live applications have different instances (`Lang::Inst: Eq`): its
solution must be a formula at the kvar's sort parameters. LF mixes the cubes of all instances instead, which can
give a solution that doesn't sort-check (`v || v = 5` at `a`), and which z3 accepts only by coercing `Bool` to
`Int`. Sorts encoded alike, such as two declared sorts, are different instances too.

Rules that follow:

1. **The core never looks inside an expression and never substitutes into one.** `Env` maps a `Var` to a
   `C::Term`. Applying a kvar solution, or taking a fresh copy of a binder, is encoding the same `&Expr` under a
   different `Env`. Instantiating a qualifier is `Encoder::qual` with other argument terms, and the qualifier's
   `Subst` gives its sort parameters. No backend substitutes either (rule 8).
2. **Kvar arguments are arbitrary expressions.** An argument that isn't a constant or variable is named once with a
   fresh SMT constant, and then used by name.
3. **Names are the client's problem only at the edges.** The core uses ids. SMT symbols are generated by
   `fixpoint-smt` from an id plus an optional sanitized hint, so a structured `Var` like flux's enum works and no
   client name can clash with a generated one.
4. **Variables bound *inside* an expression** (quantifiers, `let`, qualifier and definition parameters) are the
   client's alone: the core only encodes closed expressions and qualifier bodies, so it has no notion of locals.
   The lang keeps a stack of terms for its de Bruijn indices: a quantifier pushes the variables the backend makes,
   a `let` pushes the term of its value, and a qualifier or definition body starts with its argument terms. A `let`
   is thus inlined: its value is encoded once and its handle bound, which hash-consing and 1.7's sharing make as
   compact as printing a `let`.

5. **Terms are opaque handles.** `Encoder::expr` returns a `C::Term`, not text, and nothing outside the backend looks
   inside one. The core only needs handle equality (deduplicating candidates, identical instance arguments).
   Handles are hash-consed: equal terms get equal handles.
6. **Determinism.** Handles may be pointers (S4, S5), so no result may depend on the iteration order of a hash map keyed
   by handles.
7. **Every `SmtContext` method returns `Result`.** A backend that checks sorts as it builds (S4, S5) returns an
   ill-sorted term as an error where it is built, and so do failed calls into a solver's API. The process backends
   check less: an ill-sorted term fails when the solver reads it (S2). Ill-sorted terms are a bug in the
   `Lang`.
8. **Binders take closures.** `quant` and `apply_def` make terms for the bound positions and call a closure that
   builds the body over them, so each backend chooses to bind or to inline: the process backends print a quantifier
   and, the first time a definition is applied, a `define-fun`; the z3 bindings expand a definition by calling the
   closure on the arguments. Nothing substitutes into a finished term, and `SmtContext` has no `let`. The closures
   may fail with the client's error (`E: From<Error>`), which is returned as is.

`SmtContext` is a trait rather than a struct so that each backend builds terms in its own representation, with no
translation step: the process backends (S2) use a hash-consed arena (`TermId`) that they print, and the z3 and cvc5
bindings (S4, S5) build the solver's own terms directly, relying on its hash-consing. `Lang` itself is not
generic; `Encoder` is, so the core is monomorphized once per backend.

`SmtContext` contains no solver operations (those are S2's `Solver`) and no core state (that goes in `Env`, which the
core builds). In particular it has no axioms: an axiom is an assertion, which the caller makes before handing the
solver to the core. An axiom found while encoding (L6) will need a way to reach the solver; that is decided in L6.

**Lifetime.** An `SmtContext` (an arena, a z3 context, a cvc5 term manager) lives for one fixpoint solve: the caller of
the driver (D1) makes a fresh one for each solve, and declares its preamble again. Nothing is freed while it lives;
terms, sorts and declarations go when it is dropped, so memory is bounded by the largest solve rather than the whole
run.
A z3 context with a flux-sized preamble (about 50 datatypes and 100 functions) took about 1 ms to make, declare and
drop in a spike, small next to a solve. Freeing inside a living context (scoped sessions that release what they made)
is left out until profiling asks for it.

## 1.5 Fusion and padding

For an acyclic kvar `κ`, the solution has one **cube** for each head `κ(t1..tn)`. Both paddings build cubes the same
way, from a node `ρ(κ)` on the path from the root to the lowest common ancestor (LCA) of `κ`'s occurrences (a guard
occurrence is at its implication node). Given `ρ(κ)`, the cube of a head is the paper's `Sol(κ, c↓ρ)`:

- **Binders above `ρ(κ)` are shared** with the use site, and their guards are left out. Every use is below `ρ(κ)`, so
  those guards already hold there.
- **Binders between `ρ(κ)` and the head are existential**, and their guards are kept.
- **Each argument gives `z_i = t_i`.** The encoder skips the equality when both sides are the same term (1.4, rule 5).

Cubes refer to tree nodes by id; nothing is copied. Padding only decides `ρ(κ)`:

- **`Padding::Explicit`.** A binder is *passed* if every occurrence of `κ` has it as an argument at the
  same position. Any position will do, so no argument order is assumed. Walk down from the root towards the LCA,
  one `forall` at a time, and stop at the first binder that isn't passed. `ρ(κ)` is where the walk stops.
  Arguments are recognised with `Lang::as_var`, and compared as variables, which identify binders since they are
  distinct. This takes time linear in the arguments of the occurrences plus the depth of the LCA.

  Sharing a passed binder is the same as equating it through its argument, so this is the standard CHC meaning:
  `κ` carries information only through its declared arguments. A binder that isn't passed ends up below `ρ(κ)` and
  is existential. The result is correct for any input; input that isn't well-scoped only costs more.
- **`Padding::Scope` (default).** `ρ(κ)` is the LCA. The binders above it are shared whether they are passed or
  not. This is equivalent to adding them all as arguments, and is what LF does (`kvScopes` in `Solver/Eliminate.hs`,
  `cubePred` in `Solver/Solution.hs`).

  It is the default because it is much cheaper on flux's constraints, which aren't always well-scoped. With
  `Explicit`, a chain of eliminated kvars whose `ρ(κ)` stops above the LCA copies binders into every cube, and the
  solution grows exponentially with the chain. On the corpus (`tests/corpus`), `Explicit` takes 48.9 s in all
  against 9.8 s for `Scope`, and `rv32i.pmp-…-configure_region_pair` takes 22 s against 0.84 s. `Scope` also proves
  `kernel.debug-panic_blink_forever`, which `Explicit` doesn't.

**Well-scoped input** is input on which every occurrence of `κ` passes all the binders above the LCA. The paper
puts them last, innermost first; flux puts them last, outermost first (`KVarGen::fresh`); either works. There the
two paddings coincide, in meaning and in cost, and the equalities for those binders are all skipped, which gives the
paper's `rank(κ)` for free. flux produces well-scoped constraints, except that it flattens a binder of tuple or
struct sort into projections (`Sort::walk`), which `as_var` doesn't recognise, so sharing stops at such a binder.
Off well-scoped input, `Scope` can prove more than `Explicit`: it shares binders the arguments don't pass.

The difference is observable. This is *safe* in LF and must be *unsafe* with `Explicit`, because `x` is above the
LCA but not passed:

```
(var $k (Int))
(constraint (forall ((x Int)) (=> ((>= x 0)) (and
  (forall ((v Int)) (=> ((= v x)) ($k v)))
  (forall ((y Int)) (=> ($k y) ((= y x))))))))
```

**Effect on the regression suite.** I rewrote every test so that no two heads share binders (which removes padding) and
ran LF on the result (`experiments/02-padding`). Exactly two verdicts changed: `pos/constant.smt2` and
`pos/icfp17-ex2.smt2`. Those two need `Padding::Scope`, and set it with `(set-option :padding scope)` (L2) so that
they pass under either default.

Padding applies only to eliminated kvars. Cut kvars always range over their declared arguments, in both paddings
and in LF, so on input that isn't well-scoped LF's verdict can depend on whether a kvar is cut.

## 1.6 Encoding eliminated kvars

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
synthetic family; B1 repeats the comparison on real constraints. Scripts and full results: `experiments/03-elim-encoding`.)

**Shared instances are the default encoding.** The win is not that existentials become constants: the solvers
skolemize `exists` in hypotheses anyway. It is that one instance is shared between alternatives, where substituting
solutions, as LF and the naive encoder (Z1) do, copies `κ_{i-1}` into both cubes of `κ_i`, 2ⁿ times in all. Sharing
can also be written inside a `define-fun`, by applying `κ_{i-1}` once to an existential argument outside the
disjunction of `κ_i`'s cubes; measure that *factored* form against instances on the chain before Z2's encoder. An
*instance* of `κ` is a Boolean guard `g`, constants for its arguments and for its cubes'
binders, and the assertion `g ⇒ (cube_1 ∨ .. ∨ cube_m)`. Inside a cube, a use of `κ'` is the guard of an instance of
`κ'` plus argument equalities.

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

## 1.7 Sending terms to a process solver

What the process backends print must not expand a DAG into a tree (experiment 07):

- **Repeated closed subterms are shared with `:named`.** A subterm that occurs more than once is printed as
  `(! t :named n)` at its first occurrence outside every binder, and as `n` everywhere after. Such a subterm is
  closed: a variable outside its binder is an error. Unlike `define-fun`, this
  needs no sort, so terms don't carry sorts. Within one assertion, `let`, `define-fun` and `:named` are equally fast
  on both solvers.
- **Names are kept across `pop`.** With `:global-declarations true`, declarations and names survive `pop` (only
  assertions are removed), so a name is printed in full once per solver session, and later queries use it by name.
  This is 3 to 4 times faster than sending the shared terms again. The session keeps the map from terms to names.
- **Never introduce a name inside a binder**: cvc5 rejects it, under a quantifier, a `let` or a definition. A subterm
  whose first occurrence is under a quantifier is printed in full there; names introduced earlier may be used inside
  binders. Subterms that mention bound variables are printed in full for now. If quantifier bodies turn out large
  (Z2's `exists` fallback, B1), the printer will bind a node that repeats inside a binder with a `let` at the
  innermost binder enclosing all its occurrences, found from the DAG, with no change to `SmtContext`.
- **No `let` from the client.** It is inlined (1.4, rule 4). Printed, it would be a binder, and block names in its
  whole body; inlined, its value is shared by name like any repeated subterm, also across queries.
- **A definition is printed once**, as a `define-fun`, when it is first applied, and called by name after.
- **One constant per binder, for the whole solve.** A `BinderId` is the same SMT constant every time a scope enters
  it, never a fresh one per visit, so names over it stay meaningful when the scope is rebuilt. The requirement behind
  this is that binders that can be in scope at the same time have distinct constants; sharing one constant between
  sibling binders would also be sound, and is a possible optimization for B1.

Names that are never used again accumulate. They cost cvc5 nothing and z3 about a factor of two after 320K of them,
so only subterms that actually repeat get names.

Separately, cvc5 expands a shared arithmetic sum into a tree internally, whatever the encoding (experiment 07, D).

## 1.8 Predicate abstraction

- **Candidates.** As in LF (`Solver/Solution.hs`, `instKSig`): the first non-wildcard parameter of a qualifier ranges
  over the **self arguments**, i.e. the first `self_args` of the kvar. Every other parameter ranges over any argument
  except the one chosen for the first, including other self arguments. Sort variables are matched consistently across
  parameters. Wildcard parameters (`x#`) range over literals of matching sort in the constraint. Candidates are
  deduplicated by encoded term. Unlike LF, parameters range only over the kvar's arguments, not over globals.
- **Qualifiers** are the client's (`Lang::Qual: Qualifier`). The core only knows a qualifier's arity, and asks
  `match_param` whether parameter `i` can take an argument of a given sort. What matching binds (the sort
  parameters of a polymorphic qualifier) is an opaque `Subst` that the client starts with `empty_subst`, the core
  threads from parameter to parameter, and the candidate keeps for encoding the body later.
- A cut kvar with **no self arguments** has the single candidate `false`, so it becomes `true` when that is dropped.
  Kvars with self arguments start as the conjunction of their candidates, even if there are none.
- **State.** Each cut kvar has an immutable candidate table and a bitset of survivors plus a version counter.
  Weakening clears bits.
- **Worklist.** Ordered by SCC rank, then tree order. When `κ` shrinks, re-enqueue exactly the kvar heads whose
  hypotheses mention `κ` directly **or through eliminated kvars**.
- `unknown` from the solver always means "not proved".

## 1.9 Pipeline

```
parse → elaborate → Constraint → prune dead → partition → zap (acyclic) → fix (cut) → check concrete heads → Outcome
        (fixpoint-lang)            └────────────── fixpoint-core::driver ─────────────────┘
```

`Outcome` is `Safe` or `Unsafe { failing heads with tags }`, together with the solutions of cut and eliminated kvars
and statistics. Problems are `Err`, never `Unsafe`.

---

# Part 2. Tasks

Size is the expected diff including tests: **S** under 300 lines, **M** 300 to 600, **L** 600 to 900. Every L task
lists the commits it must be split into, each compiling and passing tests by itself.

**Rules for every task**

- Implement only what the task says. If an interface from Part 1 doesn't work, stop and report it; don't work around it.
- Public items are documented. No `unwrap`/`panic!` on input-dependent paths.
- Cloning an expression, sort list or constraint node in `fixpoint-core` needs a comment saying why.
- Tests that start a solver run on both z3 and cvc5.
- No new dependency unless the task names it or the PR description justifies it.
- The repository uses `jj`.

## Order

```
P1 ─┬─ S1 ── S4 ── S5 ── S2 ──┐
    │   └─── S3 ──────────────┼──────────────────────────┐
    └─ C1 ────────────────────┼─ C2 ─┬─ Z1 ── Z2 ── Z3   │        (C1 needs S1)
                              │      ├─ C3 ── C4         │
                              │      └─ F1 ── F2 ─┬─ F3 ─ F4
                              │                   └─ F5  │
                              │            Z2+C4+F2 ─ D1 ┤
       L1 ── L2               │                          │
        └─── L3 ── L4 ──────── L5 ───────────────────────┴─ T1 ─ L6, L7, T2, T3, B1, B2 ...

```

The diagram is an overview; each task's *Depends on* line is authoritative.

Three tracks run in parallel after P1, S1, S4, S5 and C1: **solver** (S), **algorithms** (C, Z, F, D) and
**language** (L). L1 needs only P1. There is no toy language: the algorithms are tested on the built-in language and
on small stub implementations of `Lang`.

> **Review checkpoint.** S1 and C1 fix the interfaces everything else uses, and S4 and S5 check that `SmtContext` can
> be implemented without an arena. Review and merge all four before starting anything that depends on them.

**First usable milestone:** T1, the CLI running the regression suite.

---

## Foundation

### P1. Workspace, CI and test corpus — S
*Depends on: nothing.*

- Turn the package into a workspace with the four crates of 1.1, empty. CI: build, `clippy`, `fmt`, tests, with z3 and
  cvc5 installed at pinned versions.
- An xtask: `cargo x <build|check|test|clippy> [-- args..]` runs that cargo command on the workspace with every
  feature the tests need, after fetching what those features link (S4, S5). CI uses it. `cargo x run <file> [--
  args..]` runs the CLI on a file the same way.
- Copy `tests/horn/{pos,neg}` from LF into `tests/horn/`, with LF's license, and edit them (`tests/horn/README.md`):
  - Leave out the 11 PLE files (`ple*`), and remove the `define` from `neg/irregular_adt_00`.
  - Rewrite LF's `(fixpoint "--flag")` lines as our options (L2): `--scrape=X` as `(set-option :scrape X)`,
    `--allowhoqs` as `(set-option :higher-order-qualifiers true)`. Remove `--eliminate=horn`, our default, and
    `--allowho`. `pos/constant` and `pos/icfp17-ex2` get `(set-option :padding scope)` (1.5).
- Annotate each test file with a compiletest-style `;@` directive (`tests/horn/README.md`), its outcome: `safe`,
  `unsafe` or `error`. Contents:
  - `error` (3): `neg/T523` (unbound variable), `neg/test04` (ill-sorted guard) and `neg/irregular_adt_00`
    (irregular datatype).
  - All others: `safe` in `pos/` (56 in total), `unsafe` in `neg/` (18 in total).

The directives are needed because LF only checks exit codes, so in LF several `neg` tests "pass" through an error.
`neg/test03` even passes because LF crashes; its correct result is `unsafe`.

*Accept:* CI is green; a test checks that all 77 files have valid directives, with the counts above.

---

## Solver track (`fixpoint-smt`)

### S1. SMT terms and printing — M
*Depends on: P1.*

- The `SmtContext` trait (1.4): operators, literals, `(_ f n)` identifiers, constructors at an instance (`(as f s)`),
  sorts (a method each, and `FieldSort` descriptions in datatypes), declarations of sorts, datatypes and functions, and
  the binders, quantifiers with patterns and definitions, which take closures (1.4, rule 8). No `let`. Terms are built
  as given, without simplification. Every method returns `Result` (1.4, rule 7).
- The arena that implements it for the process backends: hash-consed terms (`TermId`), interned sorts, and an
  append-only registry of declarations with generated, escaped symbols. The representation is private to
  `fixpoint-smt`.
- SMT-LIB printer that writes to `io::Write` and shares repeated closed subterms with `:named`, using a name table
  that outlives one assertion (1.7). `let`s inside binders (1.7) are left for when they are needed.

*Refs:* LF `Smt/Serialize.hs`; flux `lib/liquid-fixpoint/src/smt_fmt.rs`; experiment 07.
*Accept:* snapshot tests; a term with exponential tree size but linear DAG size prints in linear size; a second
assertion uses the names introduced by the first; no name is introduced inside a binder; a definition applied many
times is printed once; z3 and cvc5 accept the output.

### S4. z3 bindings backend — M
*Depends on: S1.*

Done right after S1, to check that `SmtContext` works on a backend with its own terms before anything builds on it.

- Cargo feature `z3-api` of `fixpoint-smt`, off by default, using `z3-sys`. Implements `SmtContext` by building z3
  ASTs directly, with no arena and no translation: a term is a `Z3_ast` pointer, which z3's hash-consing makes equal
  for equal terms. The context isn't reference counted (`Z3_mk_context`): every AST lives until the context is
  deleted (1.4, lifetime), so a pointer is never reused while handles to it exist. Solvers, params and models are
  still reference counted.
- Each sort method and `Op` variant maps to its `Z3_mk_*`; S3 adds them for each theory.
- Handles are tied to their context by a lifetime brand (the context is used through a closure), so mixing contexts or
  using a handle after its context is dropped doesn't compile.
- An ill-sorted term, or any other error z3 reports, is returned where it is built (1.4, rule 7).
- Nothing is substituted: definitions use `apply_def`'s default expansion, and quantifiers make their bound
  variables (1.4, rule 8). A constructor at an instance is z3's own (`Z3_get_datatype_sort_constructor`).
- z3's API can't define a parametric datatype among mutually recursive ones; that is an error. A lone parametric
  datatype, and mutually recursive monomorphic ones, work.
- The `unsafe` code stays in this module: the workspace lint is `deny`, and only this module allows it.
- Build without a system libz3: `cargo x` (P1) downloads the release's `libz3.a`, alone, into `solvers/z3/lib`, and
  `.cargo/config.toml` points z3-sys there. The library and the CI's z3 binary are the same version, 5.4.1;
  z3 4.15.3, used in the experiments, can't declare parametric datatypes through its API.

*Accept:* the terms and declarations of S1's tests build through this backend, and z3 gives the same answers when
they are asserted through its API as when S1's printed output is sent to the z3 binary; this includes a parametric
datatype, mutually recursive datatypes, quantifiers with patterns, definitions and the theory sorts and operators S1
tests; CI has a job with the feature enabled. Anything in `SmtContext` that doesn't fit z3 is changed in S1's trait,
not worked around.

### S5. cvc5 bindings backend — M
*Depends on: S4.*

The same as S4 for cvc5, so that both solvers can be used without a process.

- Cargo feature `cvc5-api` of `fixpoint-smt`, off by default, using `cvc5-sys` (cvc5's official crate, whose
  bindings are generated from cvc5's C API header). Implements `SmtContext` by building cvc5 terms directly: a term
  is a `Cvc5Term`, hash-consed by cvc5's term manager. Terms are never released before the term manager is dropped.
- As in S4: sort methods and `Op` variants mapped to cvc5's kinds and sorts, handles tied to their term manager by a
  lifetime brand, errors returned where they happen (1.4, rule 7), definitions by `apply_def`'s default expansion, a
  constructor at an instance from cvc5 (`getInstantiatedTerm` in the C++ API), and the `unsafe` code confined to the
  module.
- Mutually recursive parametric datatypes are accepted if cvc5's API can declare them, unlike S4.
- cvc5 1.5.0 rejects nested-recursive datatypes (a datatype under another sort constructor in its own fields, e.g.
  `Tree` with a field `Array Int Tree`: "Cannot handle nested-recursive datatype") unless `dt-nested-rec` is set; the
  bindings set it, as the processes do (S2). z3 5.4.1 handles them (4.15.3 hangs).
- Errors: since cvc5 1.4.0, a failed C API call records the error in thread-local state (`cvc5_has_error`,
  `cvc5_get_error_message`) and returns a default, instead of printing it and exiting the process as earlier
  versions do. The backend checks it after each call, as S4 does with z3's error code. It checks only what cvc5
  accepts silently: a constructor of a parametric datatype applied at no instance, an instance at another datatype's
  sort, and a field over a parameter the datatype doesn't have.
- The library and the CI's cvc5 binary are the same version, 1.5.0: link the `libcvc5.a` and headers of the release
  archive, which `cargo x cvc5` (and every `cargo x` command) downloads into `solvers/cvc5`, and `.cargo/config.toml`
  points `CVC5_LIB_DIR` at; no build from source. The experiments were run with cvc5 1.2.1.

*Accept:* as S4, with the cvc5 binary: the terms of S1's tests and the random terms give the same answers through
cvc5's API as when S1's printed output is sent to the cvc5 binary; CI has a job with the feature enabled.

### S2. Solver interface and process backend — M
*Depends on: S5.*

- `trait Solver`: `push`, `pop`, `assert`, `check` and `check_assuming`. Reading values from a model waits for F3.
  Results are `Sat | Unsat | Unknown`. A solver gives access to its `SmtContext`; declarations made through it are
  sent when needed, before the next command that uses them.
- Process backend for z3 and cvc5: buffered writes, flushed only when an answer is needed; stderr drained on a thread;
  timeouts; solver path option; clear errors when the binary is missing, dies or reports an error. Kill the child on
  drop. Optional transcript to a file.
- Start from LF's options: z3 `-smt2 -in`, `auto-config false`, `smt.mbqi false`; cvc5 `-L smtlib2 --incremental
  --arrays-exp --term-db-mode=relevant`. Add cvc5 `--decision=internal` (see 1.6). cvc5 1.5.0 needs `--arrays-exp` for
  any constant array, and `--dt-nested-rec` for a nested-recursive datatype (S5); add it. Check that these options still
  exist and mean the same in the pinned versions (z3 5.4.1, cvc5 1.5.0; LF and the experiments used z3 4.15.3 and cvc5
  1.2.1). On both, set `:global-declarations true` so declarations discovered late, and names (1.7), survive `pop`. The
  session owns the name table.

- Implement `Solver` for the z3 and cvc5 bindings too, on the contexts of S4 and S5. The process backends report an
  ill-sorted term, which they don't check while building it (1.4, rule 7), at the solver's next command.
- An arena lives for one solve (1.4, lifetime). If one is ever shared across queries, roll a failed query back to a
  checkpoint: the arena is append-only, except that `apply_def` gives an earlier definition its body, which needs an
  undo entry. `define_datatypes` then needn't be atomic by itself. Handles made after the checkpoint dangle after a
  rollback, and the name table (`Names`) and the solver (`pop`) must roll back with the arena.

*Refs:* LF `Smt/Interface.hs`, `Solver/Monad.hs`; flux `z3_subprocess.rs`.
*Accept:* the same test suite on z3 and cvc5 processes and on both bindings, including (for the processes) a killed
solver, a missing binary, and a timeout.

### S3. Theories — L
*Depends on: S1 (S2 for the tests). Commits, one per theory, each through `fixpoint-smt`, elaboration (L4) and the
encoder (L5):*

1. Arrays, with the lang's theory table and `(as f sort)`. **Done**: `define_fun03` and `maps00` are proved;
   `wild_lits01` waits for F6.
2. Sets, with the dialect table: native in cvc5, arrays in z3. **Done**: `define_fun02`, `flux-no-anf-append`,
   `flux-no-anf-dup` and `issue-701` are proved.
3. Strings: SMT-LIB's `Strings` without regular expressions. String literals are of sort `String`. **Done**:
   `str01` is proved.
4. Bitvectors, with indexed identifiers, bitvector literals and bounded sort parameters. **Done**: `bitv8`,
   `bitv128`, `bitvec-ii` and `scrape03` are proved, and `neg/bitv8` and `neg/bitv128` refuted; `bitv` is right
   but its last query takes z3 27s and cvc5 6s, past the tests' timeout.

**Names are SMT-LIB's**, one way to write each; LF's names are not accepted, and the suite is rewritten
(`tests/horn/README.md`). SMT-LIB has no sets, so they use cvc5's `set.*` names. Bags are left out until a test
needs them, and so are finite fields. So is `set.complement`: cvc5's sets are finite, and its complement is
relative to an abstract universe (`x ∉ (set.complement set.empty)` is satisfiable there), so it means something else
in z3; neither the suite nor flux uses it.

| Theory | LF | Ours |
|---|---|---|
| Sorts | `Str`, `(Map_t k v)`, `(Set_Set a)`, `(BitVec Size32)` | `String`, `(Array k v)`, `(Set a)`, `(_ BitVec 32)` |
| Arrays | `Map_select`, `Map_store`, `(Map_default v)` | `select`, `store`, `((as const (Array k v)) v)` |
| Sets | `Set_empty`, `Set_sng`, `Set_cup`, `Set_cap`, `Set_dif`, `Set_mem`, `Set_sub`, `Set_com` | `set.empty`, `set.singleton`, `set.union`, `set.inter`, `set.minus`, `set.member`, `set.subset` |
| Strings | `strLen`, `strConcat`, `strPrefixOf`, `strSuffixOf`, `strContains`, `subString` | `str.len`, `str.++`, `str.prefixof`, `str.suffixof`, `str.contains`, `str.substr`, … |
| Bitvectors | `int_to_bv32`, `bv32_to_int`, `(lit "#x01" (BitVec Size8))` | `((_ int_to_bv 32) x)`, `(ubv_to_int x)`, `#x01` |

The `bv*` operations keep their names. `ubv_to_int` takes its width from its argument, so LF's `bv8_to_int` and
`bv16_to_int`, which appear to use widths 32 and 64, have no counterpart to get wrong.

**Syntax.** `(as f sort)` gives the result sort of `f`, as in SMT-LIB: `((as const (Array Int Int)) 0)`, or
`(as set.empty (Set Int))` where the context doesn't say. Indexed identifiers `(_ name n..)` are sorts
(`(_ BitVec 32)`) and functions (`((_ extract 7 0) x)`). Bitvector literals are `#x..`, `#b..` and `(_ bvN w)`;
`lit` goes, and `_` is a keyword.

**Elaboration.** A theory sort that takes sorts is a sort constructor, `SortCtorKind::Array` or `Set`, which every
arena has at a fixed handle (`SortCtor::ARRAY`, `SET`); one that takes none or takes numbers is a sort kind,
`SortKind::String` or `BitVec(n)`. The theory functions are predeclared from a table in the lang (`TheoryFun`), which
builds each one's sort in the arena. Bitvectors:

- `(_ BitVec n)` is a sort of its own, `SortKind::BitVec(n)`: no width appears as a sort argument.
- An unbound inference variable has a class: any sort, numeric (`Int` or `Real`, as now) or bitvector (any
  `BitVec(n)`). Joining numeric with bitvector fails.
- The binder of a theory function's sort has the domain `BitVec` for parameters bounded to bitvectors, and instantiating
  a binder makes each variable of its parameter's domain. (A user's polymorphic sort can't bound a parameter.) So the
  same-width operations are ordinary globals: `bvadd : ∀ a: bitvector. (a a) → a`, `bvult : ∀ a: bitvector. (a a) →
  Bool`, `ubv_to_int : ∀ a: bitvector. (a) → Int`. A rigid sort parameter is not a bitvector, as it is not a number.
- Indexed operators get their sort from their indices: `(_ int_to_bv n)` is `Int → BitVec(n)`, and the rotations
  keep the width. They are always applied, and in the IR a `NodeKind::Indexed` is the head of a call. `extract`,
  `zero_extend`, `sign_extend` and `repeat` need the width of their operand to be known where they are applied (an
  error otherwise), as in flux's uses. `concat` is left out: its width is the sum of two inferred ones, and neither
  the suite nor flux uses it (the solver layer has it).
- `#x0F` is a `BitVec(8)` and `#b101` a `BitVec(3)`.

**The dialect table** maps each operation to its term per backend (process printer, z3 and cvc5 bindings), where
the solvers differ: sets in z3 are `(Array T Bool)`, with `union`, `intersection`, `setminus`, `subset`,
`select` for membership and `store` into a constant `false` array for singletons. Both solvers read `int2bv` and
`bv2nat`, and cvc5 1.2 doesn't read SMT-LIB 2.7's `int_to_bv` and `ubv_to_int`, so the solver layer prints the
former for both, and the lang names the latter. It lives here so external languages can use it too:
`SmtContext` builds theory operations in its backend's dialect. Each theory adds its `Op` variants, sort methods
and `FieldSort` variants. A `TermArena` is made for one dialect, and builds each operation as that solver has it, so
printing needs no dialect; `ProcessSolver::new` makes the arena of its own.

*Refs:* LF `Smt/Theories.hs`, `Types/Theories.hs`.
*Accept:* for each operation and solver, one valid and one invalid query. The suite's files that wait for a theory
leave `tests/horn/pending/`.

---

## Algorithm track (`fixpoint-core`)

### C1. `Lang` trait and constraint tree — M
*Depends on: S1. Commits:*

1. `Lang` with its associated types only; methods come with the algorithms that need them (1.4). `Encoder` and
   `Env` come with the first algorithm that encodes, C2. **Done.**
2. `Constraint`, its builder and validation, traversal and ancestor queries, and a debug printer (1.3).
   Elaboration (L4) builds it directly. **Done.**

*Accept:* builder error tests; a compile-only test with a structured variable type, a hash-consed expression type and
no `Clone` on `Expr`.

### C2. Checking constraints without kvars — S
*Depends on: C1, S2.*

Walk the tree, opening a solver scope per implication, and check each concrete head. Each binder gets one SMT constant
for the whole solve (1.7). Return every failing head. This is the smallest end-to-end path, and the base for later
tasks. **Done** as `core::check`, which walks with an explicit stack. It takes the assignment `solve` returns, and
solves the cut kvars in guards with it, and the eliminated ones with their solutions; heads of kvars aren't checked,
since `solve` makes them hold. A head the solver answers `unknown` for fails.

*Accept:* valid and invalid small constraints on both solvers; the transcript shows that siblings share one prefix.

### C3. Dependency graph and partition — M
*Depends on: C1.*

**Done.**

- `Dep`: for each kvar, its heads and the guards that apply it; for each head, the kvars in its hypotheses; the edges
  between kvars.
- `Partition`: kvars split into *cut* and *acyclic*, with acyclic ones in topological order. User-declared `cut` kvars
  are always cut. In each cyclic SCC (iterative Tarjan), cut the kvar with the smallest rank, the id of the first head
  in tree order that has it among its hypotheses, then repeat on what remains. Different cut sets are all sound but
  can change the verdict. This is meant to follow LF's choice, but was written from memory of `Graph/Deps.hs`:
  check it against the source before B2.

*Refs:* paper `Dep`, `Partition`; LF `Graph/Deps.hs`.
*Accept:* unit tests; a property test that removing the cut set always leaves an acyclic graph.

### C4. Pruning what is dead — S
*Depends on: C3.*

Return the set of heads that matter: concrete heads that aren't trivially true, and kvar heads that can reach one.
Kvars with no remaining heads are solved to `false`.

**Done** (`Dep::prune`, with the analysis in `live.rs`). *Bot* kvars can be solved to `false`: those left unmarked
by propagation from the heads whose hypotheses apply no kvar, which marks a kvar once one of its heads has
hypotheses that apply only marked kvars. *Top* kvars can be solved to `true`: those that don't reach a concrete head
that isn't trivially true (`Lang::is_true`) through heads that assume no bot kvar. The live kvars are the others;
the live heads are those that assume no bot kvar and are concrete and not trivially true, or heads of live kvars; a
node is live if a live head is under it. `Dep::prune` then forgets the dead heads and the guards at dead nodes, so
the partition, the scopes, the cubes and the worklist see only what is live. A dead kvar is neither cut nor acyclic:
nothing asks for its solution, and no bot or top kvar is applied on the path to a live head, so none is encoded.
`check` skips the dead nodes. `:prune-dead false` turns it off.

Top kvars are a cone-of-influence reduction: on LH's Base they are the difference between 7 minutes and seconds,
since the kvars with the largest eliminated solutions are all top. Bot kvars can prove more than predicate
abstraction: a cut kvar on a cycle with no base case is `false`, which its candidates may not express
(`pos/scrape02` is proved this way).

*Accept:* unit tests, including a kvar that appears only in heads, one that appears only in guards, and a cycle
with no base case; no file of the suite proved without it is lost with it.

### Z1. Solutions of eliminated kvars — M
*Depends on: C2, C3.*

- `ρ(κ)` for both paddings (1.5): the LCA of the occurrences, then for `Explicit` the walk down from the root that
  stops at the first binder that isn't passed. Linear in the arguments of the occurrences and the depth of the LCA.
  **Done** (`Scope`).
- `Padding`, and `AcyclicSolutions`: the solution of an acyclic kvar is one cube per head, read off the path from
  the head up to `ρ(κ)`, borrowed from the constraint. Its free variables are the binders above `ρ(κ)`. Guards that
  apply other kvars stay applications. No expressions are copied. **Done.** Clients will be able to fold a solution
  into their own language (not implemented yet).
- A reference encoder that expands solutions naively. Slow, but simple enough to be obviously right; kept for tests.
  **Done**, in `Hyps` (`core::encode`), as LF's `applyKVar`/`cubePred` (`Solver/Solution.hs`): a guard on an
  eliminated kvar is the disjunction of its cubes, each under `exists` for its binders, with its guards encoded
  recursively and equalities between its head's arguments and the guard's. `solve` and `check` take the
  `AcyclicSolutions`. While a cube is encoded its binders are bound to the `exists` variables, so a kvar used in it
  refers to them for the binders it shares; a shared binder can't just be the binder's one constant
  (`eliminated_in_cube` in `crates/fixpoint-lang/tests/check.rs`). The six safe files of the suite that have no
  candidates are proved with elimination, on both solvers.

*Refs:* paper `Scope`, `Sol`, `Elim`; LF `Horn/Transformations.hs`, `Solver/Eliminate.hs`.
*Accept:* the examples in 1.5 and 1.6 under both paddings; on well-scoped input both paddings give the same `ρ(κ)`;
kvars with zero arguments; nested eliminated kvars.

### Z2. Shared-instance encoding — L
*Depends on: Z1. This is the hardest task to get right; reviewers should read 1.6 first. Commits:*

1. Instance allocation as a pure function from a set of uses to a list of instances, with no solver involved.
2. The encoder.
3. The `define-fun` encoder and the fallback limit. If its `exists` bodies get large, add the printer's `let`s
   inside binders (1.7).
4. Differential tests.

*Accept:*
- A property test on random acyclic small constraints: naive, shared and `define-fun` encoders give the same verdict,
  under both paddings.
- The chain of 1.6 with n=64 takes under a second on both solvers.
- The two-uses example in 1.6 is unsafe.

### Z3. Fusion as a standalone operation — S
*Depends on: Z2.*

Public `zap::eliminate(constraint, kvars, padding)`, giving the solutions and a view of the residual constraint: which
heads remain, which guards are solved, and which kvars are left. It must work without `fix`. If all kvars were
eliminated, the residual can be checked directly. Fail cleanly if the requested kvars are cyclic.

*Accept:* a documented example calling only `zap`; a test eliminating a subset of the acyclic kvars.

### Z4. Drop redundant hypotheses from cubes — S
*Depends on: Z2. Optimization.*

When `ρ(κ)` is above the LCA (`Padding::Explicit` on input that isn't well-scoped), a cube copies the binders and
guards between `ρ(κ)` and the LCA. A group of those guards can be dropped if it shares no variables with the kvar's
arguments or with the rest of the cube: it is satisfiable on its own. This needs a `Lang` method listing the
variables of an expression. A group containing kvar guards can't be dropped this way.

*Accept:* Z2's property tests pass with this on and off; a test shows the query getting smaller.

### F1. Qualifiers and candidates — M
*Depends on: C2.*

`Qualifier` and the candidate table of 1.8. **Done**, except deduplicating candidates by encoded term.
Function-sorted arguments are used only if the option `:higher-order-qualifiers` allows it (LF's `--allowhoqs`).
A monomorphic parameter's sort must equal the argument's (LF `candidatesP`).

*Refs:* LF `Solver/Solution.hs`.
*Accept:* candidate lists for `self_args` of 0, 1, 2 and all; repeated sort variables; duplicate removal. Wildcards
are rejected for now (F6).

### F2. The fixpoint loop — M
*Depends on: F1, C3.*

Worklist, bitset assignments and weakening, with one query per candidate. Public `fix::solve`, usable without `zap` by
treating every kvar as cut.

**Done.** Eliminated kvars in hypotheses are expanded naively (Z1); the shared-instance encoding is Z2.

- `solve(lang, cstr, dep, partition, quals, higher_order, solutions, solver, encoder)` makes the strongest assignment and
  returns it weakened. The caller then checks the concrete heads with `check` and the same assignment.
- To weaken a head, it asserts the hypotheses on the head's path in a new scope, asks about each alive candidate,
  and pops. A candidate the solver can't decide is dropped. Sharing scopes between heads is F4.
- The worklist is a private function that takes the weakening as a closure, so its tests script the weakening
  without a solver. There is no public oracle trait: the core is the only one that weakens.
- On the suite, with the kvars that aren't cut eliminated, no unsafe file is proved safe, on either solver. 49 of
  the 54 files with a verdict get it; the others wait for scraping (F5), wildcards (F6) or function sorts (L6), as
  `NOT_PROVED_YET` in `crates/fixpoint-lang/tests/check.rs` lists.

*Refs:* paper `PredAbs`, `Weaken`; LF `Solver/Solve.hs`, `Solver/Worklist.hs`.
*Accept:* small versions of `pos/self01-04` and `neg/self01-04`; the result is checked to be inductive by an
independent pass in tests.

### F3. Batched weakening — M
*Depends on: F2.*

An option, off by default: whether it pays off is unmeasured, and B1 decides. LF never reads a model: it sends one
query per candidate, as F2 does.

With the option on, ask whether *any* remaining candidate of a head fails: assert the hypotheses and
`(or (not q1) .. (not qn))`. `unsat` proves them all at once. `sat` gives a model, which falsifies at least one
candidate; every candidate false in it is dropped before asking again. For example, with hypotheses `x >= 0` and
`y = x + 1` and candidates `y >= 0`, `y > 0`, `y = 0`, `y < 0`, `y = 1`, `y <= 10`, `y >= x`, `y = x`, a model
`x = 0, y = 1` drops `y = 0`, `y < 0` and `y = x` at once. On `unknown`, or if the model drops nothing (it may
leave a candidate undecided under quantifiers), use one query per candidate, so results never get weaker than F2's.

Adds reading Boolean values from a model to `Solver` (S2 leaves it out). The process backends print `get-value`
terms without introducing names: cvc5 rejects `:named` there.

*Accept:* same solutions as F2, with the option on and off, on random small constraints; a test with a quantified
hypothesis that takes the `unknown` path; query counts in the statistics. B1 measures it against F2 (queries, solver
time, total time, per solver) and sets the default from the result.

### F4. Reusing solver context — M
*Depends on: F3.*

Keep the solver scopes of the current tree path. To visit another head, pop to the lowest common ancestor and push
down. A scope records the versions of the cut kvars it depends on (including through eliminated kvars), and is
rebuilt if any of them changed.

*Accept:* same solutions as F3 on random constraints; a test in which a stale scope would give a wrong answer; fewer
bytes sent.

### F5. Scraping qualifiers — M
*Depends on: F2.*

`Inspect`, and scraping from nothing, heads, or heads and guards, as the option `:scrape none|head|both` says (L2). At
most 3 parameters, as in LF. Deduplicate up to renaming of parameters.

*Refs:* LF `Horn/Info.hs`. The paper describes additional levels; leave room in the option type but don't build them.
*Accept:* small versions of `scrape00` to `scrape03`.

### F6. Wildcard parameters — S
*Depends on: F5.*

Wildcard parameters range over the constraint's literals of matching sort.

*Accept:* small versions of `wild_lits00` and `wild_lits01`.

### D1. Driver — M
*Depends on: Z2, C4, F2.*

`solve(constraint, qualifiers, config, solver) -> Result<Outcome>` following 1.9. The config has the padding,
elimination on or off, and limits; F5 adds scraping. `Outcome` has statistics and the solutions for both kinds of kvars.
A solver and its `SmtContext` serve one call (1.4, lifetime).

**Partly done** as `core::verify(lang, cstr, quals, config, solver, encoder) -> Outcome`, with `Config` holding the
padding, elimination, higher-order qualifiers and pruning (C4), and `Outcome` the assignment of the cut kvars and the
failing heads. The caller still sets the solver up (`ArenaEncoder::new` and its assertions). Missing: limits,
statistics, and the solutions of eliminated kvars in the outcome.

*Accept:* small constraints mixing cut and eliminated kvars, in particular a cut kvar whose readers see it only through
an eliminated one; with elimination on or off, a verdict never goes from safe to unsafe by turning it on.

### D2. Independent parts in parallel — M
*Depends on: D1. Optional.*

Split the constraint into parts that share no kvars, and solve them on several threads with one solver process each.
Results must not depend on scheduling.

*Refs:* LF `Graph/Partition.hs`.
*Accept:* same outcome for 1 and N threads.

---

## Language track (`fixpoint-lang`)

### L1. Lexer, sorts and expressions — M
*Depends on: P1. Commits: (1) lexer and s-expression reader with source spans; (2) sorts; (3) expressions.*

Written from scratch: LF's parser is a reference for the surface syntax only, not for its structure. Its problems
(backtracking with `try`, which loses error positions; overlapping alternatives; the block comment that only opens with
`/* ` followed by a space) are not reproduced. Comments are `;` only; `/* */` is not supported. Symbols are SMT-LIB's
simple symbols plus LF's `#` and `'`, so `x-1` and `set-option` are one symbol each, and operators are symbols that the
parser recognises by name; LF splits atoms into identifiers and operators instead. The parsed AST keeps spans and has no
elaboration artefacts. Cover the full expression grammar of LF except type application and abstraction, and `cast`.
Each parsed expression gets a `NodeId`, dense within a task, which indexes L4's side tables.

*Refs:* LF `Horn/Parse.hs`, as a reference for the syntax.
*Accept:* round trip through a printer; good error positions.

### L2. Tasks — M
*Depends on: L1.*

`qualif`, `constraint` (several are conjoined), `var` with `:self` (default `min(1, arity)`), `declare-const`,
`distinct`, `define-fun`, `declare-datatype`, `cut`, `axiom`, and options, parsed into a `Task`: its items in source
order, with spans and unresolved names. LF's `constant`, `define_fun` and `datatype` are written with SMT-LIB's names,
and a datatype with SMT-LIB's syntax, `par` included. Kvar applications occur only in constraints, never in expressions.

Options use SMT-LIB's command syntax, with our own options and typed values, one way to write each:

- `(set-option :eliminate-non-cut true|false)`, by default `true`: the kvars that aren't cut are eliminated.
- `(set-option :padding explicit|scope)`, by default `scope` (1.5).
- `(set-option :scrape none|head|both)`, by default `none` (F5).
- `(set-option :higher-order-qualifiers true|false)`, by default `false` (F1).
- `(set-option :prune-dead true|false)`, by default `true` (C4).

Elaboration records them in `Task::options` (`ir::Options`), with the defaults for the options not set.

An unknown option or value, or an option set twice, is an error. So is any other item, `define` and `match` (PLE),
LF's `numeric` sorts and LF's `fixpoint` option lines included: there is no separate kind of error for unsupported
input; the tests that use `numeric` are in `tests/horn/pending/`.

*Accept:* every file in `tests/horn/{pos,neg}` parses. The three `error` files parse; their errors come from L4.

### L3. Sorts and unification — M
*Depends on: L1.*

Sorts hash-consed in a per-task `check::Context` and used through Copy handles, function sorts curried like LF's,
and sort constructors always applied to all their arguments. A polymorphic sort is `SortKind::Forall`, the sort of a
name only (a constant, a `forall`'s variable, a kvar's parameter), never inside another sort; it is instantiated with
fresh variables, and unification is on a union-find with an occurs check, by plain structural recursion. Numbers
follow flux's rule (`SortVarVal` in flux's `rty/mod.rs`), not LF's (1.2): a variable may be numeric, which only `Int`
or `Real` solves, and `Int` never mixes with `Real`. The environment has constants, constructors, selectors and
testers, and takes theory signatures as input (S3 provides them; L4 connects the two). Parsed sorts are lowered to the
context's; a sort name that isn't built in, a theory's or a datatype's must be declared by `declare-sort` or
`declare-ord-sort`, with its arity, where LF takes any unknown name as an opaque sort of any arity. A comparison
(`<`, `<=`, `>`, `>=`) takes numbers or values of an ordered sort (`Domain::Ord`).

*Refs:* LF `SortCheck.hs` from `unify1` on.
*Accept:* unit tests for each rule: variables, structure, arities, the occurs check, rigid parameters and numbers.

### L4. Elaboration — L
*Depends on: L2, L3. Commits:*

1. Inference for expressions, producing an elaborated IR with resolved variables, instantiated polymorphic
   applications, and calls told from applications of function-sorted values.
2. Qualifiers, whose sort variables stay abstract, and constraints. The variable of a constraint `forall` is a free
   variable of the arena (`VarId`), fresh for each `forall`, so the variables are distinct as 1.3 requires; de Bruijn
   indices count only the binders local to an expression.
3. Global checks: unbound variables, duplicate names, irregular datatypes.

The expressions of each item go through three steps: *check* walks each once, unifying, and records each node's sort
and what its names refer to in side tables indexed by the parser's `NodeId`s; *resolve*, once per item, resolves each
recorded sort, defaulting integer literals to `Int`; *build* translates each into the IR from these final facts. LF's
`elab` infers the same subexpression repeatedly; don't copy that. Elaboration extends L3's `check::Context`, and
declares datatypes before it lowers any sort. Theory operations are checked once S3 supplies their signatures; until
then, files that use them are in `tests/horn/pending/`.

*Refs:* LF `SortCheck.hs` (`elab*`, `check*`), `Solver/Sanitize.hs`.
*Accept:* `neg/T523` and `neg/test04` give the right error and position; `neg/irregular_adt_00` is rejected.

### L5. Encoding the built-in language — M
*Depends on: L4, C2.*

Implement `Encoder` (and `Inspect`, once F5 is merged). Datatypes in dependency order, constants, definitions
(`declare_def`, applied with `apply_def`; reject recursive ones, which the z3 bindings would expand forever), `let`,
`distinct`, string literals. z3 rejects mutually recursive datatypes in which one is used at another instantiation
(like `List Tree` inside a `List`/`Tree` definition), so such nested uses are defined separately.

**Done** as `ArenaEncoder`, except `Inspect`:

- Datatypes are defined in groups of mutually recursive ones (Tarjan), each group after those it refers to.
- Constants are declared once each, over their sort parameters; the backend makes their instances.
- `((f x) y)` is a call of `f` when `f` is a global that takes two arguments, as in LF's `splitEApp`.
- A definition applied in its own body, directly or not, is an error when encoded. Elaboration accepts it, since
  the name of a `define-fun` is in scope in its body; rejecting it there, with a span, would be better.
- A declared sort, ordered or not, with or without arguments, is `Int`, as in LF: z3's C API has no parametric
  uninterpreted sorts, and an ordered sort's comparisons are then `Int`'s, total, which is faster than z3's
  `linear-order` and works in cvc5. Theory sorts and functions are the solver's (S3).
- Function sorts, `lam` and applying a function-sorted value are `Unsupported` errors, until L6.

*Refs:* LF `Smt/Interface.hs` for the preamble, `sortSmtSort` in `Types/Theories.hs`.
*Accept:* all suite files without kvars get their expected verdict, through C2.

### L6. Higher-order values — M
*Depends on: L5.*

Function-sorted values are represented by an integer sort with one `apply` symbol per argument and result sort.
Declared functions applied to all their arguments stay ordinary SMT functions. Lambdas become fresh symbols with a
defining axiom, handed to the core through `Env`, which asserts it and asserts it again after a `pop` removes it. LF's
fixed limit on lambda arguments isn't needed.

*Refs:* LF `Defunctionalize.hs`, `elabApply` in `SortCheck.hs`.
*Accept:* `hof_qual`, `qual-poly-constant`, and new lambda tests (no Horn test uses `lam`).

### L7. Axioms — S
*Depends on: L5.*

Quantified axioms with `:pattern`, and unquantified ones. `ArenaEncoder::new` returns them, and the caller asserts
them before handing the solver to the core. **Done** with L5.

*Accept:* `axiom00` and `axiom01`, pos and neg, on both solvers.

---

## Integration

### T1. CLI and regression harness — M
*Depends on: D1, L5. Commits: (1) CLI; (2) harness.*

- `fixpoint [options] file`: solver choice and path, padding, elimination, timeout, and scraping once F5 is merged.
  The file's `set-option`s (L2) apply too, and the command line overrides them. Exit codes: 0 safe, 1 unsafe, 2 error.
- Elimination of the kvars that aren't cut is on by default (`:eliminate-non-cut`); off, every kvar is solved by
  predicate abstraction.
- **The CLI is done**, with clap: `--solver z3|cvc5`, `--solver-path`, `--timeout` (seconds),
  `--eliminate-non-cut`, `--padding`, `--higher-order-qualifiers`, `--prune-dead` (values as in `set-option`, parsed by
  `TaskOption::parse`) and `--transcript`. `--api` runs the solver through its library API instead, if the CLI
  is built with the feature `z3-api` or `cvc5-api` (the bindings of S4, S5); it conflicts with `--solver-path` and
  `--transcript`. It prints `safe`, or `unsafe` and the failing heads by tag. Tested in
  `crates/fixpoint-cli/tests/cli.rs`. The harness is not done yet.
- The harness runs every test file on z3 and cvc5 and compares the **outcome kind**. It passes no options: files set
  their own. Files that need an unmerged task (F5, F6, L6, L7) go in `tests/horn/pending/`, and the harness fails if
  one of them passes.

*Accept:* everything outside `tests/horn/pending/` passes. After F5, F6, L6 and L7 it is empty.

### T2. Printing solutions, and JSON — M
*Depends on: T1.*

Print cut and eliminated solutions as readable formulas, through `Printer`, the core's printing trait. JSON
output with status, failing tags, solutions and statistics, close to what flux reads today (`VerificationResult` in
its `lib/liquid-fixpoint/src/lib.rs`).

*Accept:* snapshot tests; a solution that is exponential when expanded prints with sharing.

### T3. An external language, modelled on flux — M
*Depends on: D1.*

An example crate implementing `Lang` for a cut-down version of flux's expressions: structured variables (local,
global, constructor), application with sort arguments, quantifiers. No string names and no use of `fixpoint-lang`.

This is the real test of 1.4, so do it right after D1. Changes it forces in `Lang` go in separate PRs.

*Accept:* it solves a task with cut and eliminated kvars; the PR lists every place where the trait was awkward.

### B1. Benchmarks and encoding defaults — M
*Depends on: T1.*

Synthetic families (the chain of 1.6, wide conjunctions, deep nesting, many qualifiers) and the `.smt2` files in
[LeanHorn/flex-benchmarks](https://github.com/LeanHorn/flex-benchmarks), downloaded by a script rather than copied:
check its license first. Report time, query count and bytes, against LF when a `fixpoint` binary is available.
Use the results to confirm or change the per-solver defaults of 1.6, which come from experiments run on older solver
versions (z3 4.15.3, cvc5 1.2.1). Also check transcripts for trivial `true`/`false` structure (empty cubes, kvars solved
to `false`), and measure whether simplifying it when terms are built helps; S1 doesn't simplify, since nothing showed it
matters. Likewise check binder bodies for large repeated subterms, which would call for the printer's `let`s inside
binders (1.7). Measure F3's batched weakening against one query per candidate, and set its default.

### B2. Differential testing against LF — M
*Depends on: T1.*

Generate random well-sorted `.smt2` tasks, compare with LF using `Padding::Scope`, and shrink disagreements. Known
and intended differences are listed in the repository with reasons.

---

# Part 3. Decisions to confirm

Work can start with these defaults. Each is cheap to change before the task in brackets.

1. **`Padding::Scope` is the default**, as in LF, since `Explicit` blows up on flux's constraints (1.5). `Explicit`
   also fails two LF tests (`pos/constant`, `pos/icfp17-ex2`). [P1]
2. **`define` and `match` are rejected**, since they only exist for PLE. `neg/irregular_adt_00` has its `define`
   removed. [P1]
3. **Kvars with self arguments start from all candidates, not from `false`**, as in LF. Starting from `false` would be
   sound and prove slightly more, but `pos/self02` documents the current behaviour as intended. [F1]
4. **Cut sets follow LF's heuristic**, so verdicts stay comparable, even where a smaller cut set exists. [C3]
5. **Exit code 2 for errors.** LF uses 1 for ill-sorted input, the same as for unsafe. [T1]
6. **The variables of the `forall`s must be distinct** (1.3). Shadowing would make resolving a variable, and so
   computing `ρ(κ)`, quadratic in the depth. [Z1]
