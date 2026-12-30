;@ safe
(declare-datatype B (par (T) ((mkB (bval T)))))

(qualif Q ((v (B Int))) (>= (bval v) 0))

(var $k0 ((B Int)))

(constraint
 (and
  (forall ((x (B Int))) (=> (>= (bval x) 5)
   ($k0 x)))
  (forall ((y (B Int))) (=> ($k0 y)
   (forall ((z (B Int))) (=> (= (bval z) (+ (bval y) 1))
    ($k0 z)))))
  (forall ((y (B Int))) (=> ($k0 y)
   (>= (bval y) 0)))))
