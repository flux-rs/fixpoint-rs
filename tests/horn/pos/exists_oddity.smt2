;@ safe
(var $k0 (Int)) ;; orig: $k0

(constraint
  (and
    (forall ((a0 Int)) (=> (= a0 0)
      ($k0 a0)))
    (forall ((a1 Int))
      (forall ((_$ Int)) (=> ($k0 a1)
        (tag (= a1 0) "0"))))
    (forall ((a2 Int))
      (forall ((_$ Int)) (=> (= a2 0)
        ($k0 a2))))))
