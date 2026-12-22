# fixpoint-rs and liquid-fixpoint (LF)

Where fixpoint-rs behaves differently from LF. **LF bug** marks what LF should fix.

- **Numbers don't mix.** `Int` never unifies with `Real`. LF unifies them, and unifies `Int` with any sort it deems
  numeric (e.g. a type variable with a `Num` instance). **LF bug:** LF's encoding then erases casts, so
  `(cast x Int)` with `x : Real` is an ill-sorted SMT term. LF should reject it, or encode `to_int`/`to_real`.
- **No `cast`.** The corpus converter drops it: every cast LH writes annotates a value of that sort.
- **No `~~`.** LF's unsorted equality only requires that both sides, or neither, be `Bool`, and is encoded as `=`.
  **LF bug:** with sides that encode differently, e.g. `(List Int)` and `Str`, z3 rejects the query. The corpus
  converter writes `~~` as `=` at one sort, as `(= v (unpack x))` for a list of `Char` and a string, and refuses
  the rest.
- **Strings aren't lists.** LF identifies `(list Char)` with `Str`, in unification and in the encoding.
- **No `coerce`.** LF's is erased where both sorts encode to one SMT sort, else an uninterpreted function: its
  `(coerce Int Real x)` is not `to_real x`.
- **Occurs check.** Unifying a variable with a sort it occurs in fails. **LF bug:** LF loops
  (`tests/horn/pos/qual-poly-constant`).
- **Qualifiers are sort-checked once.** Sort parameters are named (`par`) or inferred (`?a`), and a qualifier that
  doesn't sort is an error. LF checks each instance and silently drops ill-sorted ones, so a qualifier that never
  sorts is dead without a warning (three in LH's tests).
- **Sorts are declared.** A sort that isn't built in, a theory's or a datatype must be declared, with its arity:
  `(declare-sort S n)`, or `(declare-ord-sort S n)` for one whose values are compared with `<`, `<=`, `>` and `>=`.
  LF takes any unknown name as a sort, of any arity. Both are encoded as `Int`, as LF does.
- **`distinct` takes no function-sorted constants.** LF silently drops them, polymorphic ones included.
