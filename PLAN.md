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

**Out of scope:** PLE and everything that only serves it (`define`, `match`, `--rewrite`, `--fuel`, the interpreter),
the `.fq` format, `--eliminate=existentials`, and proof certificates.

---

# Part 1. Design

## 1.1 Crates

```
crates/
  fixpoint-smt/    SMT term IR, declarations, solver trait, z3/cvc5 process backends, z3 bindings (feature)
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
| One solver round trip per candidate qualifier | One query for all candidates of a head, with models to discard many at once (F3) |
| Every constraint resends its full left-hand side | Solver scopes follow the tree, so sibling heads share their prefix (F4) |
| Kvars are always padded with the scope during fusion | `Padding::Explicit` by default, `Padding::Scope` on request (1.5) |
| One expression type with casts, kvars, substitutions and elaboration artefacts | Parsed AST and elaborated IR are different types; kvars are part of constraints, not expressions |
| Failures are thrown from anywhere and share an exit code with "unsafe" | `Result` everywhere; *safe*, *unsafe* and *error* are distinct outcomes |

## 1.3 Constraint tree

```
c ::= head p tag | head κ(e..) tag | c ∧ .. ∧ c | ∀ x:s. guards → c        guard ::= p | κ(e..)
```

- `Constraint<L: Lang>` owns flat vectors indexed by `NodeId`, `BinderId`, `KVarId`, `HeadId`. Nodes store their
  parent, depth and pre/post-order numbers, so ancestor tests are O(1) and paths need no allocation.
- It is **immutable once built**. Passes return side tables indexed by id (sets, assignments, solutions), not
  modified copies. "Eliminated" and "sliced away" are bitsets.
- Construction goes through a builder that maps client variables to `BinderId`s and rejects unbound variables,
  wrong kvar arity and argument sort mismatches.
- Kvar declaration: name, argument sorts, and `self_args: usize`, with `0 <= self_args <= arity`.

## 1.4 Abstracting over expressions and names

This is the most important interface. Sketch; C1 settles the exact form:

```rust
trait Lang {
    type Var:  Clone + Eq + Hash;   // free variables: constraint binders, qualifier parameters, globals
    type KVar: Clone + Eq + Hash;
    type Sort: Clone + Eq + Hash;
    type Expr;                      // no Clone bound
    type Tag:  Clone;
    type SortSubst: Default + Clone;

    /// Declarations and axioms the problem needs: datatypes, constants, define-funs.
    fn preamble(&self, cx: &mut EncodeCx) -> Result<()>;
    fn encode_sort(&self, s: &Self::Sort, cx: &mut EncodeCx) -> Result<SmtSort>;
    fn encode_expr(&self, e: &Self::Expr, env: &Env<Self>, cx: &mut EncodeCx) -> Result<TermId>;
    fn free_vars(&self, e: &Self::Expr, f: &mut dyn FnMut(&Self::Var));
    /// One-way matching of a qualifier parameter sort against an actual sort.
    fn match_sort(&self, pat: &Self::Sort, s: &Self::Sort, su: &mut Self::SortSubst) -> bool;
}

/// Only needed for scraping and for wildcard (literal) qualifier parameters.
trait Inspect: Lang { /* conjuncts(e), literals(e), build a qualifier body from an expression */ }
```

Rules that follow:

1. **The core never looks inside an expression and never substitutes into one.** `Env` maps a `Var` to a `TermId`
   (and carries the `SortSubst` when encoding a polymorphic qualifier body). Instantiating a qualifier, applying a
   kvar solution, or taking a fresh copy of a binder is encoding the same `&Expr` under a different `Env`.
2. **Kvar arguments are arbitrary expressions.** An argument that isn't a constant or variable is named once with a
   fresh SMT constant, and then used by name.
3. **Names are the client's problem only at the edges.** The core uses ids. SMT symbols are generated by
   `fixpoint-smt` from an id plus an optional sanitized hint, so a structured `Var` like flux's enum works and no
   client name can clash with a generated one.
4. Variables bound *inside* an expression (quantifiers, `let`, de Bruijn indices) are handled inside `encode_expr`.

`encode_expr` produces terms in a small **hash-consed SMT term arena** (`TermId`), not text. That lets the process
backend print them and the bindings backend translate them without making `Lang` generic over a backend. It also
gives the core cheap equality (deduplicating candidates) and sharing (emitting a repeated subterm once).

## 1.5 Fusion and padding

For an acyclic kvar `κ`, the solution has one **cube** for each head `κ(t1..tn)`: the binders and guards on that
head's path, plus `z_i = t_i`. Cubes refer to tree nodes by id; nothing is copied.

Padding decides which of those binders are *shared* with a use site instead of being existentially quantified:

- **`Padding::Explicit` (default).** Every binder in the cube is existential. `κ` carries information only through
  its declared arguments. This is the standard CHC meaning.
- **`Padding::Scope`.** Binders in `Scope(κ)`, the longest path prefix common to all occurrences of `κ`, keep their
  identity. This is equivalent to adding them all as arguments, and is what LF does.

The difference is observable. This is *safe* in LF and must be *unsafe* with `Explicit`:

```
(var $k (Int))
(constraint (forall ((x Int) ((>= x 0))) (and
  (forall ((v Int) ((= v x))) ($k v))
  (forall ((y Int) ($k y)) ((= y x))))))
```

**Effect on the regression suite.** I rewrote every test so that no two heads share binders (which removes padding)
and ran LF on the result (`experiments/02-padding`). Exactly two verdicts changed: `pos/constant.smt2` and `pos/icfp17-ex2.smt2`. Those two need
`Padding::Scope`; every other test should pass with the default.

Padding applies only to eliminated kvars. Cut kvars always range over their declared arguments.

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

**Shared instances are the default encoding.** Solutions are only ever used as hypotheses, so existentials can
become fresh constants. An *instance* of `κ` is a Boolean guard `g`, constants for its arguments and for its cubes'
binders, and the assertion `g ⇒ (cube_1 ∨ .. ∨ cube_m)`. Inside a cube, a use of `κ'` is the guard of an instance of
`κ'` plus argument equalities.

- Uses in **different cubes** of one instance are alternatives, so they share an instance of `κ'`.
- Uses in the **same cube**, or on the same path, hold simultaneously and need separate instances, unless their
  arguments are identical terms. Sharing here would be **unsound**. Example, which must be *unsafe*:

  ```
  (var $k (Int))
  (constraint (and ($k 1) ($k 2)
    (forall ((x Int) ($k x)) (forall ((y Int) ($k y)) ((= x y))))))
  ```

- With `Padding::Scope`, an instance also captures constants for the shared binders, and may be shared only by uses
  that agree on them.

Constraints that repeatedly use a kvar twice in one cube still need exponentially many instances. Above a
configurable limit, fall back to the `define-fun` encoding, which loses no precision.

## 1.7 Predicate abstraction

- **Candidates.** As in LF (`Solver/Solution.hs`, `instKSig`): the first non-wildcard parameter of a qualifier ranges
  over the **self arguments**, i.e. the first `self_args` of the kvar. Every other parameter ranges over any argument
  except the one chosen for the first, including other self arguments. Sort variables are matched consistently across
  parameters. Wildcard parameters (`x#`) range over literals of matching sort in the constraint. Candidates are
  deduplicated by encoded term.
- A cut kvar with **no self arguments** starts as `false`, and becomes `true` if something flows into it. Kvars with
  self arguments start as the conjunction of their candidates, even if there are none.
- **State.** Each cut kvar has an immutable candidate table and a bitset of survivors plus a version counter.
  Weakening clears bits.
- **Worklist.** Ordered by SCC rank, then tree order. When `κ` shrinks, re-enqueue exactly the kvar heads whose
  hypotheses mention `κ` directly **or through eliminated kvars**.
- `unknown` from the solver always means "not proved".

## 1.8 Pipeline

```
parse → elaborate → Constraint → slice → partition → zap (acyclic) → fix (cut) → check concrete heads → Outcome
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
P1 ─┬─ S1 ── S2 ──┬────────────── S4
    │   └─── S3 ──┼──────────────────────────┐
    └─ C1 ────────┼─ C2 ─┬─ Z1 ── Z2 ── Z3   │        (C1 needs S1)
                  │      ├─ C3 ── C4         │
                  │      └─ F1 ── F2 ─┬─ F3 ─ F4
                  │                   └─ F5  │
                  │            Z2+C4+F2 ─ D1 ┤
       L1 ── L2   │                          │
        └─── L3 ── L4 ── L5 ─────────────────┴─ T1 ─ L6, L7, T2, T3, B1, B2 ...
```

The diagram is an overview; each task's *Depends on* line is authoritative (for example, L4 also needs S3).

Three tracks run in parallel after P1, S1 and C1: **solver** (S), **algorithms** (C, Z, F, D) and **language** (L).
L1 needs only P1. The algorithm track doesn't wait for the language track: it uses a toy language from C1.

> **Review checkpoint.** S1 and C1 fix the interfaces everything else uses. Review and merge both before starting
> anything that depends on them.

**First usable milestone:** T1, the CLI running the regression suite.

---

## Foundation

### P1. Workspace, CI and test corpus — S
*Depends on: nothing.*

- Turn the package into a workspace with the four crates of 1.1, empty. CI: build, `clippy`, `fmt`, tests, with z3 and
  cvc5 installed at pinned versions.
- Copy `tests/horn/{pos,neg}` from LF into `tests/horn/`, with LF's license.
- Add `tests/horn/expected.toml` with one entry per file: `safe`, `unsafe`, `error` or `unsupported`, plus options
  such as `padding = "scope"`. Contents:
  - `unsupported` (12): the 11 `ple*` files, and `neg/irregular_adt_00`, which uses `define`.
  - `error` (2): `neg/T523` (unbound variable) and `neg/test04` (ill-sorted guard).
  - `padding = "scope"` (2): `pos/constant`, `pos/icfp17-ex2`.
  - All others: `safe` in `pos/` (56 in total), `unsafe` in `neg/` (18 in total).

The manifest is needed because LF only checks exit codes, so in LF several `neg` tests "pass" through an error.
`neg/test03` even passes because LF crashes; its correct result is `unsafe`.

*Accept:* CI is green; a test checks that the manifest and directory list the same 88 files.

---

## Solver track (`fixpoint-smt`)

### S1. SMT terms and printing — M
*Depends on: P1.*

- Hash-consed `TermArena` with `TermId`, interned `SmtSort`, operators, quantifiers with patterns, `let`, literals, and
  `(_ f n)` / `(as f s)` identifiers. Cheap local simplification of `and`/`or`/`not`/`=>` with `true`/`false`.
- `Decls`: an ordered registry of datatypes, functions, definitions and axioms, with generated, escaped symbols.
- SMT-LIB printer that writes to `io::Write` and introduces `let` for repeated subterms. It must not recurse deeply
  enough to overflow the stack on long chains.

*Refs:* LF `Smt/Serialize.hs`; flux `lib/liquid-fixpoint/src/smt_fmt.rs`.
*Accept:* snapshot tests; a term with exponential tree size but linear DAG size prints in linear size, including
under a quantifier, where shared subterms that mention bound variables must stay inside the binder.

### S2. Solver interface and process backend — M
*Depends on: S1.*

- `trait Solver`: `push`, `pop`, `declare`, `assert`, `check`, `check_assuming`, and reading Boolean values from a
  model. Results are `Sat | Unsat | Unknown`.
- Process backend for z3 and cvc5: buffered writes, flushed only when an answer is needed; stderr drained on a thread;
  timeouts; solver path option; clear errors when the binary is missing, dies or reports an error. Kill the child on
  drop. Optional transcript to a file.
- Start from LF's options: z3 `-smt2 -in`, `auto-config false`, `smt.mbqi false`; cvc5 `-L smtlib2 --incremental
  --arrays-exp --term-db-mode=relevant`. Add cvc5 `--decision=internal` (see 1.6). On both, set `:global-declarations
  true` so declarations discovered late survive `pop`.

*Refs:* LF `Smt/Interface.hs`, `Solver/Monad.hs`; flux `z3_subprocess.rs`.
*Accept:* the same test suite on both solvers, including a killed solver, a missing binary, and a timeout.

### S3. Theories — L
*Depends on: S1 (S2 for the tests). Commits, one per theory:*

1. Dialect table mechanism, plus integers, reals and Booleans.
2. Arrays and maps (`Map_*`).
3. Sets and bags: native in cvc5, arrays in z3.
4. Strings.
5. Bitvectors, including conversions (`(_ bv2nat n)` and `bv2nat` differ between solvers) and indexed operators.

The table maps a theory operation to its sort signature and its term per dialect. It lives here so external languages
can use it too. Finite fields are left out, since no Horn test uses them.

*Refs:* LF `Smt/Theories.hs`. Check `bv8_to_int` and `bv16_to_int` against the SMT-LIB meaning instead of copying
them: LF's table appears to give them widths 32 and 64.
*Accept:* for each operation and solver, one valid and one invalid query.

### S4. z3 bindings backend — M
*Depends on: S2. Can wait until after D1.*

- Cargo feature `z3-bindings`, off by default, using the `z3` crate. Implements `Solver` by translating `TermId`s to
  z3 ASTs, memoized.
- Provide a way to build without a system libz3 (the crate's bundled build), and document both.

*Accept:* S2's test suite passes on this backend; CI has a job with the feature enabled.

---

## Algorithm track (`fixpoint-core`)

### C1. `Lang` trait and constraint tree — M
*Depends on: S1. Commits:*

1. `Lang`, `Env`, `EncodeCx`, and a toy language for tests (integers, `+`, comparisons, Booleans), available to the
   other modules' tests.
2. `Constraint`, its builder and validation, traversal and ancestor queries, and a debug printer (1.3).

*Accept:* builder error tests; a compile-only test with a structured variable type, a hash-consed expression type and
no `Clone` on `Expr`.

### C2. Checking constraints without kvars — S
*Depends on: C1, S2.*

Walk the tree, opening a solver scope per binder, and check each concrete head. Return every failing head with its
tag. This is the smallest end-to-end path, and the base for later tasks.

*Accept:* valid and invalid toy constraints on both solvers; the transcript shows that siblings share one prefix.

### C3. Dependency graph and partition — M
*Depends on: C1.*

- `Dep`: for each kvar, its heads and guard uses, and the edges from guards on the path to a head. Iterative SCC.
- `Partition`: kvars split into *cut* and *acyclic*, with acyclic ones in topological order. User-declared `cut` kvars
  are always cut. Follow LF's choice in each cyclic SCC (the kvar on a left-hand side with the smallest constraint id,
  then repeat on what remains): different cut sets are all sound but can change the verdict.

*Refs:* paper `Dep`, `Partition`; LF `Graph/Deps.hs`.
*Accept:* unit tests; a property test that removing the cut set always leaves an acyclic graph.

### C4. Slicing — S
*Depends on: C3.*

Return the set of heads that matter: concrete heads that aren't trivially true, and kvar heads that can reach one.
Kvars with no remaining heads are solved to `false`.

*Refs:* LF `slice` in `Graph/Deps.hs`.
*Accept:* unit tests, including a kvar that appears only in heads and one that appears only in guards.

### Z1. Solutions of eliminated kvars — M
*Depends on: C2, C3.*

- `Scope(κ)` in near-linear time, from lowest common ancestors. It stops where the paper's definition stops.
- `Padding`, and `Solutions`: cubes as node ids plus the set of shared binders. No expressions are copied.
- A reference encoder that expands solutions naively. Slow, but simple enough to be obviously right; kept for tests.

*Refs:* paper `Scope`, `Sol`, `Elim`; LF `Horn/Transformations.hs`, `Solver/Eliminate.hs`.
*Accept:* the examples in 1.5 and 1.6 under both paddings; kvars with zero arguments; nested eliminated kvars.

### Z2. Shared-instance encoding — L
*Depends on: Z1. This is the hardest task to get right; reviewers should read 1.6 first. Commits:*

1. Instance allocation as a pure function from a set of uses to a list of instances, with no solver involved.
2. The encoder.
3. The `define-fun` encoder and the fallback limit.
4. Differential tests.

*Accept:*
- A property test on random acyclic toy constraints: naive, shared and `define-fun` encoders give the same verdict,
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

With `Padding::Explicit` a cube repeats the guards of the path prefix it shares with its use. A group of those guards
can be dropped if it shares no variables with the kvar's arguments or with the rest of the cube, because the use site
already assumes the same facts. A group containing kvar guards can only be dropped if those guards are on the shared
prefix too.

*Accept:* Z2's property tests pass with this on and off; a test shows the query getting smaller.

### F1. Qualifiers and candidates — M
*Depends on: C2.*

`Qualifier` (parameters with sorts and wildcard flags, and a body) and the candidate table of 1.7, encoded through
`Env`. Function-sorted arguments are used only if an option allows it, as with LF's `--allowhoqs`.

*Refs:* LF `Solver/Solution.hs`.
*Accept:* candidate lists for `self_args` of 0, 1, 2 and all; repeated sort variables; duplicate removal. Wildcards
are rejected for now (F6).

### F2. The fixpoint loop — M
*Depends on: F1, C3.*

Worklist, bitset assignments and weakening, with one query per candidate. Public `fix::solve`, usable without `zap` by
treating every kvar as cut. Hypotheses from already eliminated kvars come in through a small trait, so that `fix` does
not depend on `zap`.

*Refs:* paper `PredAbs`, `Weaken`; LF `Solver/Solve.hs`, `Solver/Worklist.hs`.
*Accept:* toy versions of `pos/self01-04` and `neg/self01-04`; the result is checked to be inductive by an
independent pass in tests.

### F3. Batched weakening — M
*Depends on: F2.*

Ask whether *any* remaining candidate fails. `unsat` proves them all at once. `sat` gives a model, and every candidate
false in it is dropped before asking again. On `unknown`, or if the model drops nothing, use one query per candidate,
so results never get weaker than F2's.

*Accept:* same solutions as F2 on random toy constraints; a test with a quantified hypothesis that takes the
`unknown` path; query counts reported in statistics and lower than F2's on a loop with many qualifiers.

### F4. Reusing solver context — M
*Depends on: F3.*

Keep the solver scopes of the current tree path. To visit another head, pop to the lowest common ancestor and push
down. A scope records the versions of the cut kvars it depends on (including through eliminated kvars), and is
rebuilt if any of them changed.

*Accept:* same solutions as F3 on random constraints; a test in which a stale scope would give a wrong answer; fewer
bytes sent.

### F5. Scraping qualifiers — M
*Depends on: F2.*

`Inspect`, and scraping from nothing, heads, or heads and guards. At most 3 parameters, as in LF. Deduplicate up to
renaming of parameters.

*Refs:* LF `Horn/Info.hs`. The paper describes additional levels; leave room in the option type but don't build them.
*Accept:* toy versions of `scrape00` to `scrape03`.

### F6. Wildcard parameters — S
*Depends on: F5.*

Wildcard parameters range over the constraint's literals of matching sort.

*Accept:* toy versions of `wild_lits00` and `wild_lits01`.

### D1. Driver — M
*Depends on: Z2, C4, F2.*

`solve(constraint, qualifiers, config, solver) -> Result<Outcome>` following 1.8. The config has the padding,
elimination on or off, and limits; F5 adds scraping. `Outcome` has statistics and the solutions for both kinds of kvars.

*Accept:* toy constraints mixing cut and eliminated kvars, in particular a cut kvar whose readers see it only through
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

Comments are `;` and `/* */`. The parsed AST keeps spans and has no elaboration artefacts. Cover the full expression
grammar of LF except type application and abstraction. Nesting in real files is deep, so recursion must not overflow.

*Refs:* LF `Horn/Parse.hs`.
*Accept:* round trip through a printer; good error positions.

### L2. Problems — M
*Depends on: L1.*

`qualif`, `constraint` (several are conjoined), `var` with `:self` (default `min(1, arity)`), `constant`, `distinct`,
`define_fun`, `datatype`, `numeric`, `cut`, `axiom`, and `(fixpoint "option")`. `define`, `match` and PLE options give
an *unsupported* error. Other unknown options are an error, not silently ignored.

*Accept:* every file in `tests/horn` either parses or is reported unsupported, exactly as in the manifest.

### L3. Sorts and unification — M
*Depends on: L1.*

Interned sorts, polymorphic signatures, and unification on a union-find with an occurs check. LF's numeric rules:
`numeric` sorts, and where `Int`, `Real` and numeric sorts mix. The environment has constants, constructors,
selectors and testers, and takes theory signatures as input (S3 provides them; L4 connects the two).

*Refs:* LF `SortCheck.hs` from `unify1` on.
*Accept:* unit tests for each rule, including `numeric-sort-*` and the situation described in `pos/qual-poly-constant`.

### L4. Elaboration — L
*Depends on: L2, L3, S3. Commits:*

1. Inference for expressions, producing an elaborated IR with resolved variables, instantiated polymorphic
   applications and resolved numeric operators.
2. Qualifiers, whose sort variables stay abstract, and constraints.
3. Global checks: unbound variables, duplicate names, irregular datatypes.

One pass infers into mutable sort variables and one pass resolves them. LF's `elab` infers the same subexpression
repeatedly; don't copy that.

*Refs:* LF `SortCheck.hs` (`elab*`, `check*`), `Solver/Sanitize.hs`.
*Accept:* `neg/T523` and `neg/test04` give the right error and position; a PLE-free copy of `irregular_adt_00` is
rejected; a deeply nested expression elaborates in linear time.

### L5. Encoding the built-in language — M
*Depends on: L4, C2.*

Implement `Lang` (and `Inspect`, once F5 is merged). Datatypes in dependency order, constants, `define_fun`,
`distinct`, string literals.

*Refs:* LF `Smt/Interface.hs` for the preamble, `sortSmtSort` in `Types/Theories.hs`.
*Accept:* all suite files without kvars get their expected verdict, through C2.

### L6. Higher-order values — M
*Depends on: L5.*

Function-sorted values are represented by an integer sort with one `apply` symbol per argument and result sort.
Declared functions applied to all their arguments stay ordinary SMT functions. Lambdas become fresh symbols with a
defining axiom; LF's fixed limit on lambda arguments isn't needed.

*Refs:* LF `Defunctionalize.hs`, `elabApply` in `SortCheck.hs`.
*Accept:* `hof_qual`, `qual-poly-constant`, and new lambda tests (no Horn test uses `lam`).

### L7. Axioms — S
*Depends on: L5.*

Quantified axioms with `:pattern`, and unquantified ones.

*Accept:* `axiom00` and `axiom01`, pos and neg, on both solvers.

---

## Integration

### T1. CLI and regression harness — M
*Depends on: D1, L5. Commits: (1) CLI; (2) harness.*

- `fixpoint [options] file`: solver choice and path, padding, elimination, timeout, and
  scraping once F5 is merged. Options in the file's
  `(fixpoint ..)` lines apply too. Exit codes: 0 safe, 1 unsafe, 2 error.
- LF's `--eliminate` values map as follows: `horn` and `some` eliminate the acyclic kvars; `none` turns fusion off.
- The harness runs every manifest entry on z3 and cvc5 and compares the **outcome kind**. Files that need an unmerged
  task (F5, F6, L6, L7) go in an explicit list that fails if an entry starts passing.

*Accept:* everything outside that list passes. After F5, F6, L6 and L7 the list is empty: 76 of 88 files supported.

### T2. Printing solutions, and JSON — M
*Depends on: T1.*

Print cut and eliminated solutions as readable formulas, through an optional printing trait on the language. JSON
output with status, failing tags, solutions and statistics, close to what flux reads today (`VerificationResult` in
its `lib/liquid-fixpoint/src/lib.rs`).

*Accept:* snapshot tests; a solution that is exponential when expanded prints with sharing.

### T3. An external language, modelled on flux — M
*Depends on: D1.*

An example crate implementing `Lang` for a cut-down version of flux's expressions: structured variables (local, global,
constructor), application with sort arguments, quantifiers. No string names and no use of `fixpoint-lang`.

This is the real test of 1.4, so do it right after D1. Changes it forces in `Lang` go in separate PRs.

*Accept:* it solves a problem with cut and eliminated kvars; the PR lists every place where the trait was awkward.

### B1. Benchmarks and encoding defaults — M
*Depends on: T1.*

Synthetic families (the chain of 1.6, wide conjunctions, deep nesting, many qualifiers) and the `.smt2` files in
[LeanHorn/flex-benchmarks](https://github.com/LeanHorn/flex-benchmarks), downloaded by a script rather than copied:
check its license first. Report time, query count and bytes, against LF when a `fixpoint` binary is available.
Use the results to confirm or change the per-solver defaults of 1.6.

### B2. Differential testing against LF — M
*Depends on: T1.*

Generate random well-sorted `.smt2` problems, compare with LF using `Padding::Scope`, and shrink disagreements. Known
and intended differences are listed in the repository with reasons.

---

# Part 3. Decisions to confirm

Work can start with these defaults. Each is cheap to change before the task in brackets.

1. **Explicit padding fails two LF tests** (`pos/constant`, `pos/icfp17-ex2`), which therefore run with
   `Padding::Scope`. [P1]
2. **`define` and `match` are rejected**, since they only exist for PLE. This gives up `neg/irregular_adt_00`, which is
   replaced by a copy without `define`. [L2]
3. **Kvars with self arguments start from all candidates, not from `false`**, as in LF. Starting from `false` would be
   sound and prove slightly more, but `pos/self02` documents the current behaviour as intended. [F1]
4. **Cut sets follow LF's heuristic**, so verdicts stay comparable, even where a smaller cut set exists. [C3]
5. **Exit code 2 for errors.** LF uses 1 for ill-sorted input, the same as for unsafe. [T1]
