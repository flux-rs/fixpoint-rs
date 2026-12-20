;@ safe
(constraint
  (and
    ; ubv_to_int (((_ int_to_bv 128) 2^100) + ((_ int_to_bv 128) 1)) == 2^100 + 1
    (forall ((x Int)) (=> ((= x 1267650600228229401496703205376))
      (forall ((y Int)) (=> ((= y 1))
        (forall ((x_ (_ BitVec 128))) (=> ((= x_ ((_ int_to_bv 128) x)))
          (forall ((y_ (_ BitVec 128))) (=> ((= y_ ((_ int_to_bv 128) y)))
            (forall ((res_ (_ BitVec 128))) (=> ((= res_ (bvadd x_ y_)))
              ((= (ubv_to_int res_) 1267650600228229401496703205377))))))))))))

    ; ubv_to_int (((_ int_to_bv 128) (2^128 - 1)) + ((_ int_to_bv 128) 1)) == 0
    (forall ((max Int)) (=> ((= max 340282366920938463463374607431768211455))
      (forall ((one Int)) (=> ((= one 1))
        (forall ((max_ (_ BitVec 128))) (=> ((= max_ ((_ int_to_bv 128) max)))
          (forall ((one_ (_ BitVec 128))) (=> ((= one_ ((_ int_to_bv 128) one)))
            (forall ((res_ (_ BitVec 128))) (=> ((= res_ (bvadd max_ one_)))
              ((= (ubv_to_int res_) 0))))))))))))
  )
)
