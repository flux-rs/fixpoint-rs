;@ error: ill-sorted guard

(declare-const c0 (func (int int int ) bool))

(constraint
  (forall ((x Int)) (=> ((> x 0))
    (forall ((y Int)) (=> ((> y 0))
      (forall ((_$ int)) (=> ((c0 x y))
	 ((> 2 4)))
      ))))))
