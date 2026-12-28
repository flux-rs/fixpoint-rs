;@ safe
; With its own seed, z3 takes 5s on the query; with this one, 0.2s.
(set-option :random-seed 3)
(constraint
  (and
    (forall ((one_ (_ BitVec 32))) (=> ((= one_ ((_ int_to_bv 32) 1)))
      (forall ((zero_ (_ BitVec 32))) (=> ((= zero_ ((_ int_to_bv 32) 0)))
        (forall ((size Int)) (=> ((<= 1 size))
          (forall ((index Int)) (=> ((<= 0 index))
            (forall ((size_ (_ BitVec 32))) (=> (and
                                              ((= size_ ((_ int_to_bv 32) size)))
                                              ((= zero_ (bvand size_ (bvsub size_ one_)))))
              (forall ((index_ (_ BitVec 32))) (=> ((= index_ ((_ int_to_bv 32) index)))
                (forall ((mask_ (_ BitVec 32))) (=> ((= mask_ (bvsub size_ one_)))
                  (forall ((res_ (_ BitVec 32))) (=> ((= res_ (bvand index_ mask_)))
                    (forall ((res Int)) (=> ((= res (ubv_to_int res_)))
                      ((< res size))))))))))))))))))))))