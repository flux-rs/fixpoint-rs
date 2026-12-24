;@ unsafe
; The union of two bags isn't their largest: it adds the multiplicities.
(constraint
  (forall ((x Int))
    (forall ((b (Bag Int)))
      (=> ((= b (bag.union_disjoint (bag x 1) (bag x 1))))
        ((= b (bag.union_max (bag x 1) (bag x 1))))))))
