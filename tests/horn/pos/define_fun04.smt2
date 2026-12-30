;@ safe
(qualif Q ((v Int)) (aligned v))

(define-fun aligned ((x Int)) Bool (= (mod x 16) 0))

(var $k0 (Int))

(constraint
 (and
  (forall ((x Int)) (=> (aligned x)
   ($k0 x)))
  (forall ((y Int)) (=> ($k0 y)
   (forall ((z Int)) (=> (= z (+ y 16))
    ($k0 z)))))
  (forall ((y Int)) (=> ($k0 y)
   (aligned y)))))
