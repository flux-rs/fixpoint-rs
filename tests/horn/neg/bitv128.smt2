;@ unsafe
(constraint
  ; ubv_to_int (((_ int_to_bv 128) 2^100) + ((_ int_to_bv 128) 1)) != 2^100
  (forall ((x Int)) (=> ((= x 1267650600228229401496703205376))
    (forall ((y Int)) (=> ((= y 1))
      (forall ((x_ (_ BitVec 128))) (=> ((= x_ ((_ int_to_bv 128) x)))
        (forall ((y_ (_ BitVec 128))) (=> ((= y_ ((_ int_to_bv 128) y)))
          (forall ((res_ (_ BitVec 128))) (=> ((= res_ (bvadd x_ y_)))
            ((= (ubv_to_int res_) 1267650600228229401496703205376)))))))))))))
