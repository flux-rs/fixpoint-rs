;@ safe
; A head that passes a binder twice: the first argument fixes the binder, and the second still has to equal it.
; `$j` is the same with a cut kvar under it.
(qualif Pos ((v Int)) (> v 0))
(var $c (Int))
(cut $c)
(var $k (Int Int))
(var $j (Int Int))
(constraint
  (and
    (forall ((a Int)) (=> ((> a 0)) ($c a)))
    (forall ((b Int)) (=> ((> b 0)) ($k b b)))
    (forall ((d Int)) (=> ($c d) ($j d d)))
    (forall ((x Int)) (forall ((y Int)) (=> ($k x y) ((and (= x y) (> y 0))))))
    (forall ((z Int)) (forall ((w Int)) (=> ($j z w) ((and (= z w) (> w 0))))))))
