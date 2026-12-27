;@ unsafe
; Two uses of an eliminated kvar on one path hold at once, of different values: each use of a cube needs its own
; constants for the cube's binders. `$j` is the same with a cut kvar under it.
(qualif Pos ((v Int)) (> v 0))
(var $c (Int))
(cut $c)
(var $k (Int))
(var $j (Int))
(constraint
  (and
    (forall ((a Int)) (=> ((> a 0)) ($c a)))
    (forall ((b Int)) (=> ((> b 0)) ($k b)))
    (forall ((d Int)) (=> ($c d) ($j d)))
    (forall ((x Int)) (=> ($k x) (forall ((y Int)) (=> ($k y) ((= x y))))))
    (forall ((z Int)) (=> ($j z) (forall ((w Int)) (=> ($j w) ((= z w))))))))
