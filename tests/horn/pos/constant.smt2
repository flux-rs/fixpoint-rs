;@ safe
(set-option :padding scope)
; Unsafe with explicit padding: the solution of an eliminated kvar needs binders shared with its uses.
 
 
(qualif Foo ((v Int)) (> v 100))
 
(var $k0 (Int))
 
(declare-const f (func (Int) Int))
 
 
 
 
(constraint
  (and
    (forall ((x Int)) (=> ((> x 0))
      (and
        (forall ((v Int)) (=> ((= v (f x)))
          ($k0 v)))
        (forall ((z Int)) (=> ($k0 z)
          ((= z (f x))))))))))