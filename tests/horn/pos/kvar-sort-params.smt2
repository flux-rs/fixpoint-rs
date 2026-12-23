;@ safe
; A kvar with a sort parameter, applied at `Int`, at `Bool` and at a declared sort. Its qualifier instances are at
; each application's instance, and so is its solution, by predicate abstraction: it is cut, since its applications
; have different instances.
(declare-sort Obj 0)
(qualif Eq ((v ?a) (w ?a)) (= v w))
(var $k (par (T) (T T)))

(constraint
  (and
    (forall ((x Int)) ($k x x))
    (forall ((b Bool)) ($k b b))
    (forall ((o Obj)) ($k o o))
    (forall ((x Int)) (forall ((y Int)) (=> ($k x y) ((= x y)))))
    (forall ((b Bool)) (forall ((c Bool)) (=> ($k b c) ((= b c)))))
    (forall ((o Obj)) (forall ((p Obj)) (=> ($k o p) ((= o p)))))))
