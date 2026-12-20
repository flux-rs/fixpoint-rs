;@ unsafe
(constraint
  (and

    (forall ((x Int)) (=> ((= x 1))
      (forall ((y Int)) (=> ((= y 2))
        (forall ((x_ (_ BitVec 8))) (=> ((= x_ ((_ int_to_bv 8) x)))
          (forall ((y_ (_ BitVec 8))) (=> ((= y_ ((_ int_to_bv 8) y)))
            (forall ((res_ (_ BitVec 8))) (=> ((= res_ (bvadd x_ y_)))
              ((= (ubv_to_int res_) 2))))))))))))

    (forall ((x Int)) (=> ((= x 1))
      (forall ((y Int)) (=> ((= y 2))
        (forall ((x_ (_ BitVec 16))) (=> ((= x_ ((_ int_to_bv 16) x)))
          (forall ((y_ (_ BitVec 16))) (=> ((= y_ ((_ int_to_bv 16) y)))
            (forall ((res_ (_ BitVec 16))) (=> ((= res_ (bvadd x_ y_)))
              ((= (ubv_to_int res_) 2))))))))))))

  )
)