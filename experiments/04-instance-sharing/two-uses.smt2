; Two guards on the same path use $k with different arguments. They hold at the
; same time, so a shared-instance encoding must give each its own instance. If
; both shared one instance, x and y would be forced equal and the check would
; wrongly succeed. Correct verdict: unsafe ($k holds of 1 and of 2).
(var $k (Int))
(constraint (and ($k 1) ($k 2)
  (forall ((x Int) ($k x)) (forall ((y Int) ($k y)) ((= x y))))))
