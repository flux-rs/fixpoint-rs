;@ safe
;; Tag 0: Ret at 26:5: 26:11

(declare-datatype Adt0 ((mkadt0$0 (fld0$0 Int) (fld0$1 Int))))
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
 (forall ((reftgen$p$0 (Adt0)))
  (and
   (and
    ($k0 0 (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
    ($k1 (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
    ($k2 (fld0$1 reftgen$p$0) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)))
   (forall ((a0 Int))
    (forall ((a1 (Adt0)))
     (forall ((_$ Int)) (=> (and ($k0 a0 (fld0$0 a1) (fld0$1 a1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)) ($k1 (fld0$0 a1) (fld0$1 a1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)) ($k2 (fld0$1 a1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)))
      (and
       (forall ((_$ Int)) (=> (not (< a0 10))
        (tag (= (fld0$0 a1) (fld0$0 reftgen$p$0)) "0")))
       (forall ((_$ Int)) (=> (< a0 10)
        (and
         ($k0 (+ a0 1) (fld0$0 a1) (+ (fld0$1 a1) 1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
         ($k1 (fld0$0 a1) (+ (fld0$1 a1) 1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
         ($k2 (+ (fld0$1 a1) 1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)))))))))))))

