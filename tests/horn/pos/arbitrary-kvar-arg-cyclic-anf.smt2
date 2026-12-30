;@ safe
;; Tag 0: Ret at 26:5: 26:11

(declare-datatype Adt0 ((mkadt0$0 (fld00 Int) (fld01 Int))))
(qualif EqTrue ((a0 Bool)) a0)
(qualif EqFalse ((a0 Bool)) (not a0))
(qualif EqZero ((a0 Int)) (= a0 0))
(qualif GtZero ((a0 Int)) (> a0 0))
(qualif GeZero ((a0 Int)) (>= a0 0))
(qualif LtZero ((a0 Int)) (< a0 0))
(qualif LeZero ((a0 Int)) (<= a0 0))
(qualif Eq ((a0 Int) (a1 Int)) (= a0 a1))
(qualif Gt ((a0 Int) (a1 Int)) (> a0 a1))
(qualif Ge ((a0 Int) (a1 Int)) (>= a0 a1))
(qualif Lt ((a0 Int) (a1 Int)) (< a0 a1))
(qualif Le ((a0 Int) (a1 Int)) (<= a0 a1))
(qualif Le1 ((a0 Int) (a1 Int)) (<= a0 (- a1 1)))
(declare-const gt (par (A) (func (A A ) Bool)))
(declare-const ge (par (A) (func (A A ) Bool)))
(declare-const lt (par (A) (func (A A ) Bool)))
(declare-const le (par (A) (func (A A ) Bool)))
(var $k0 (Int Int Int Int Int)) ;; orig: $k0
(var $k1 (Int Int Int Int)) ;; orig: $k0
(var $k2 (Int Int Int)) ;; orig: $k0

(constraint
 (forall ((p0 (Adt0)))
  (forall ((p00 Int)) (=> (= p00 (fld00 p0))
   (forall ((p01 Int)) (=> (= p01 (fld01 p0))
    (and
     (and
      ($k0 0 p00 p01 p00 p01)
      ($k1 p00 p01 p00 p01)
      ($k2 p01 p00 p01))
     (forall ((a0 Int))
      (forall ((a1 (Adt0)))
       (forall ((a10 Int)) (=> (= a10 (fld00 a1))
        (forall ((a11 Int)) (=> (= a11 (fld01 a1))
         (forall ((_$ Int)) (=> (and ($k0 a0 a10 a11 p00 p01) ($k1 a10 a11 p00 p01) ($k2 a11 p00 p01))
          (and
           (forall ((_$ Int)) (=> (not (< a0 10))
            (tag (= a10 p00) "0")))
           (forall ((_$ Int)) (=> (< a0 10)
            (forall  ((a0_plus Int)) (=> (= a0_plus (+ a0 1))
             (forall  ((a11_plus Int)) (=> (= a11_plus (+ a11 1))
              (and
               ($k0 a0_plus a10 a11_plus p00 p01)
               ($k1 a10 a11_plus p00 p01)
               ($k2 a11_plus p00 p01))))))))))))))))))))))))