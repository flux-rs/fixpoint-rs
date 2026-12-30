;@ error: ill-sorted guard

(declare-const c0 (func (Int Int Int ) Bool))

(constraint
  (forall ((x Int)) (=> (> x 0)
    (forall ((y Int)) (=> (> y 0)
      (forall ((_$ Int)) (=> (c0 x y)
	 (> 2 4))
      ))))))
