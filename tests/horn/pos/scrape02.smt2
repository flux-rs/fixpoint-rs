;@ safe
(set-option :scrape both)

(declare-datatype Adt0 ((mkadt0$0) (mkadt0$1)))
(declare-datatype Adt1 ((mkadt1$0 (fld1$0 Int) (fld1$1 Int))))

(declare-const f$get_mode$0 (func ((_ BitVec 32) Int ) (Adt0)))  ;; flux def: FluxId { parent: DefId(0:230 ~ flux_demo[a644]::typestate_addr), name: "get_mode" }

(var $k0 (Int (_ BitVec 32) Int)) ;; orig: $k5
(var $k1 (Int Int Int (_ BitVec 32) Int)) ;; orig: $k0
(var $k2 (Int Int (_ BitVec 32) Int)) ;; orig: $k0
(var $k3 (Int (_ BitVec 32) Int)) ;; orig: $k0
(var $k4 (Int Int Int Int (_ BitVec 32) Int)) ;; orig: $k2
(var $k5 (Int (_ BitVec 32) Int Int Int Int)) ;; orig: $k6

(constraint
 (forall ((reftgen$modes$0 (_ BitVec 32)))
  (forall ((a0 Int))
   (forall ((_$ Int))
    (forall ((_$ Int))
     (and
      (forall ((a1 Int))
       (forall ((_$ Int)) (=> (= (f$get_mode$0 reftgen$modes$0 a1) mkadt0$0 )
         ($k0 a1 reftgen$modes$0 a0))))
      (forall ((a4 Int))
       (forall ((_$ Int)) (=> ($k0 a4 reftgen$modes$0 a0)
        (forall ((a5 Int))
         (forall ((a6 Int))
          ($k4 a4 a5 a6 a0 reftgen$modes$0 a0))))))
      (forall ((a7 Int))
       (forall ((a8 (Adt1)))
        (forall ((a9 Int))
         (forall ((a10 Int))
          (forall ((_$ Int)) (=> (and ($k1 a7 a9 a10 reftgen$modes$0 a0) ($k2 a9 a10 reftgen$modes$0 a0) ($k3 a10 reftgen$modes$0 a0))
           (and
            (forall ((a11 Int))
             (forall ((a12 Int))
              (forall ((a13 Int))
               (forall ((_$ Int)) (=> ($k4 a11 a7 a12 a13 reftgen$modes$0 a0)
                (forall ((a14 Int))
                 (forall ((a15 Int))
                  ($k5 a11 reftgen$modes$0 a0 a7 a14 a15))))))))
            (forall ((a16 (Adt1)))
               (forall ((a17 Int))
                (forall ((a18 Int))
                 (forall ((a19 Int))
                  (forall ((_$ Int)) (=> ($k5 a17 reftgen$modes$0 a0 a7 a18 a19)
                    (and
                     (tag (= (f$get_mode$0 reftgen$modes$0 a17) mkadt0$0 ) "1")
                     (forall ((a20 Bool))
                       (and
                        (forall ((a21 Int))
                         (forall ((a22 Int))
                          (forall ((a23 Int))
                           (and
                            ($k1 a21 a22 a23 reftgen$modes$0 a0)
                            ($k2 a22 a23 reftgen$modes$0 a0)
                            ($k3 a23 reftgen$modes$0 a0)))))
                        (forall ((a24 Int))
                         (forall ((a25 Int))
                          (forall ((a26 Int))
                           (forall ((_$ Int)) (=> ($k5 a24 reftgen$modes$0 a0 a7 a25 a26)
                            (forall ((a27 Int))
                             (forall ((a28 Int))
                              (forall ((a29 Int))
                               ($k4 a24 a27 a28 a29 reftgen$modes$0 a0)))))))))))
                               ))))))))))))))))))))
