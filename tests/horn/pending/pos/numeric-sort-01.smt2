;@ safe
 
(numeric Apple)
 
(qualif Bar (par (T0) ((v T0))) (>= v 0))
 
(var $k1 (Apple))
 
 
 
 
 
(constraint
  (and
    (and
      (forall ((n Apple))
        (forall ((cond Bool)) (=> (<=> cond (<= n 0))
          (and
            (forall ((grd Bool)) (=> cond
              (forall ((VV Apple)) (=> (= VV 0)
                ($k1 VV)))))
            (forall ((grd Bool)) (=> (not cond)
              (forall ((n1 Apple)) (=> (= n1 (- n 1))
                (forall ((t1 Apple)) (=> ($k1 t1)
                  (forall ((v Apple)) (=> (= v (+ n t1))
                    ($k1 v)))))))))))))
      (forall ((y Apple))
        (forall ((r Apple)) (=> ($k1 r)
          (forall ((ok1 Bool)) (=> (<=> ok1 (<= 0 r))
            (forall ((v Bool)) (=> (and (<=> v (<= 0 r)) (= v ok1))
              v))))))))))