;@ safe
;; test that `:scrape` works with ADTs and bit-vectors
(set-option :scrape both)

(declare-datatype Adt0 ((mkadt0$0) (mkadt0$1)))

(var $k0 (bool)) ;; orig: $k0

(constraint
 (forall ((a0 bool))
  (and
   ($k0 a0)
   (forall ((_$ int)) (=> ($k0 a0)
    (forall ((a1 (_ BitVec 32)))
     (forall ((a2 (_ BitVec 32)))
      (forall ((a3 (_ BitVec 32)))
       (and
        (tag ((= (let ((a8 (bvand (bvlshr (let ((a4 ((_ int_to_bv 32) 5))) (bvand (let ((a5 ((_ int_to_bv 32) 1))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand (let ((a6 ((_ int_to_bv 32) 0))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand a1 (bvnot (bvshl #x00000001 a6))) (bvor a1 (bvshl #x00000001 a6)))) (bvnot (bvshl #x00000001 a5))) (bvor (let ((a7 ((_ int_to_bv 32) 0))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand a1 (bvnot (bvshl #x00000001 a7))) (bvor a1 (bvshl #x00000001 a7)))) (bvshl #x00000001 a5)))) (bvnot (bvshl #x00000001 a4)))) ((_ int_to_bv 32) 0)) #x00000001))) (if (= a8 #x00000000) (mkadt0$0 ) (mkadt0$1 ))) (mkadt0$1 ))) "0")
        (tag ((= (let ((a13 (bvand (bvlshr (let ((a9 ((_ int_to_bv 32) 5))) (bvand (let ((a10 ((_ int_to_bv 32) 1))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand (let ((a11 ((_ int_to_bv 32) 0))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand a1 (bvnot (bvshl #x00000001 a11))) (bvor a1 (bvshl #x00000001 a11)))) (bvnot (bvshl #x00000001 a10))) (bvor (let ((a12 ((_ int_to_bv 32) 0))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand a1 (bvnot (bvshl #x00000001 a12))) (bvor a1 (bvshl #x00000001 a12)))) (bvshl #x00000001 a10)))) (bvnot (bvshl #x00000001 a9)))) ((_ int_to_bv 32) 1)) #x00000001))) (if (= a13 #x00000000) (mkadt0$0 ) (mkadt0$1 ))) (mkadt0$1 ))) "1")
        (tag ((= (let ((a18 (bvand (bvlshr (let ((a14 ((_ int_to_bv 32) 5))) (bvand (let ((a15 ((_ int_to_bv 32) 1))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand (let ((a16 ((_ int_to_bv 32) 0))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand a1 (bvnot (bvshl #x00000001 a16))) (bvor a1 (bvshl #x00000001 a16)))) (bvnot (bvshl #x00000001 a15))) (bvor (let ((a17 ((_ int_to_bv 32) 0))) (if (= (mkadt0$1 ) (mkadt0$0 )) (bvand a1 (bvnot (bvshl #x00000001 a17))) (bvor a1 (bvshl #x00000001 a17)))) (bvshl #x00000001 a15)))) (bvnot (bvshl #x00000001 a14)))) ((_ int_to_bv 32) 5)) #x00000001))) (if (= a18 #x00000000) (mkadt0$0 ) (mkadt0$1 ))) (mkadt0$0 ))) "2"))))))))))
