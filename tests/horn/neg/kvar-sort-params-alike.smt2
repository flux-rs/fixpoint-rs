;@ unsafe
; A kvar with a sort parameter, applied at `Int` and at a declared sort, which are both encoded as `Int`. It is cut,
; since its applications have different instances: eliminating it would mix the cube of the `Obj` head into the
; solution at `Int`, giving `(= w 1) ∨ (= v w)`, which isn't a formula at `T`. No formula at `T` proves the goal,
; and the only candidate, `(= v w)`, fails at the `Int` head.
(declare-sort Obj 0)
(qualif Eq ((v ?a) (w ?a)) (= v w))
(var $j (par (T) (T T)))

(constraint
  (and
    (forall ((x Int)) ($j x 1))
    (forall ((o Obj)) ($j o o))
    (forall ((x Int)) (forall ((y Int)) (=> ($j x y) ((=> (= x 1) (= y 1))))))))
