;@ unsafe
;; The second head of `$k` is weakened twice in a row, with the same path. After the first time, `$k` is weaker
;; than when its guard `($k x)` was asserted: kept, that guard would still say `x = 0`, the second weakening would
;; keep `y <= 1`, and the last head would hold.

(qualif EqZero ((v Int)) (= v 0))
(qualif LeOne ((v Int)) (<= v 1))
(qualif GeZero ((v Int)) (>= v 0))
(var $k (Int))

(constraint
  (and
    (forall ((x Int)) (=> (= x 0) ($k x)))
    (forall ((x Int)) (=> ($k x)
      (forall ((y Int)) (=> (= y (+ x 1)) ($k y)))))
    (forall ((x Int)) (=> ($k x) (<= x 1)))))
