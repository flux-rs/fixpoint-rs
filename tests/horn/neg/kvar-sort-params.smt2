;@ unsafe
; A kvar with a sort parameter, applied at `Int` and at `Bool`: at `Bool` its arguments differ, so `(= v w)` isn't
; in its solution, and the `Int` head that needs it fails.
(qualif Eq ((v ?a) (w ?a)) (= v w))
(var $k (par (T) (T T)))

(constraint
  (and
    (forall ((x Int)) ($k x x))
    (forall ((b Bool)) ($k b (not b)))
    (forall ((x Int)) (forall ((y Int)) (=> ($k x y) ((= x y)))))))
