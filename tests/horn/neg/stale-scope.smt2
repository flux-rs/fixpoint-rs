;@ unsafe
;; The second head of `$k` is weakened twice in a row, with the same path. After the first time, `$k` is weaker
;; than when its guard `($k x)` was asserted: kept, that guard would still say `x = 0`, the second weakening would
;; keep `y <= 1`, and the last head would hold.

(qualif EqZero ((v int)) ((= v 0)))
(qualif LeOne ((v int)) ((<= v 1)))
(qualif GeZero ((v int)) ((>= v 0)))
(var $k (int))

(constraint
  (and
    (forall ((x int)) (=> ((= x 0)) ($k x)))
    (forall ((x int)) (=> ($k x)
      (forall ((y int)) (=> ((= y (+ x 1))) ($k y)))))
    (forall ((x int)) (=> ($k x) ((<= x 1))))))
