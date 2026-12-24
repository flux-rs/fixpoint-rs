;@ safe
; Each bag operation, and a loop that puts `x` in a bag once per step, so that the bag holds `x` as many times as the
; steps taken: the invariant needs a qualifier over bags.
(qualif Count ((b (Bag Int)) (x Int) (n Int)) (= (bag.count x b) n))

(var $k ((Bag Int) Int Int))

(constraint
  (forall ((x Int))
    (and
      (forall ((b (Bag Int)))
        (=> ((= b (bag.union_disjoint (bag x 1) (bag x 2))))
          (and
            (tag ((= (bag.count x b) 3)) "count")
            (tag ((bag.subbag (bag x 1) b)) "subbag")
            (tag ((= (bag.union_max b (bag x 1)) b)) "union_max")
            (tag ((= (bag.inter_min b (bag x 1)) (bag x 1))) "inter_min")
            (tag ((= (bag x 0) bag.empty)) "no multiplicity"))))
      ($k bag.empty x 0)
      (forall ((b (Bag Int)))
        (forall ((n Int))
          (=> ($k b x n)
            (and
              ($k (bag.union_disjoint b (bag x 1)) x (+ n 1))
              (tag ((= (bag.count x b) n)) "loop"))))))))
