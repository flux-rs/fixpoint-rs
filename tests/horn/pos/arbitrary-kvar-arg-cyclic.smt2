;@ safe
;; Tag 0: Ret at 26:5: 26:11

(declare-datatype Adt0 ((mkadt0$0 (fld0$0 int) (fld0$1 int))))
(qualif EqTrue ((a0 bool)) (a0))
(qualif EqFalse ((a0 bool)) ((not a0)))
(qualif EqZero ((a0 int)) ((= a0 0)))
(qualif GtZero ((a0 int)) ((> a0 0)))
(qualif GeZero ((a0 int)) ((>= a0 0)))
(qualif LtZero ((a0 int)) ((< a0 0)))
(qualif LeZero ((a0 int)) ((<= a0 0)))
(qualif Eq ((a0 int) (a1 int)) ((= a0 a1)))
(qualif Gt ((a0 int) (a1 int)) ((> a0 a1)))
(qualif Ge ((a0 int) (a1 int)) ((>= a0 a1)))
(qualif Lt ((a0 int) (a1 int)) ((< a0 a1)))
(qualif Le ((a0 int) (a1 int)) ((<= a0 a1)))
(qualif Le1 ((a0 int) (a1 int)) ((<= a0 (- a1 1))))
(declare-const gt (par (A) (func (A A ) bool)))
(declare-const ge (par (A) (func (A A ) bool)))
(declare-const lt (par (A) (func (A A ) bool)))
(declare-const le (par (A) (func (A A ) bool)))
(var $k0 (int int int int int)) ;; orig: $k0
(var $k1 (int int int int)) ;; orig: $k0
(var $k2 (int int int)) ;; orig: $k0

(constraint
 (forall ((reftgen$p$0 (Adt0)))
  (and
   (and
    ($k0 0 (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
    ($k1 (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
    ($k2 (fld0$1 reftgen$p$0) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)))
   (forall ((a0 int))
    (forall ((a1 (Adt0)))
     (forall ((_$ int)) (=> (and ($k0 a0 (fld0$0 a1) (fld0$1 a1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)) ($k1 (fld0$0 a1) (fld0$1 a1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)) ($k2 (fld0$1 a1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)))
      (and
       (forall ((_$ int)) (=> ((not (< a0 10)))
        (tag ((= (fld0$0 a1) (fld0$0 reftgen$p$0))) "0")))
       (forall ((_$ int)) (=> ((< a0 10))
        (and
         ($k0 (+ a0 1) (fld0$0 a1) (+ (fld0$1 a1) 1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
         ($k1 (fld0$0 a1) (+ (fld0$1 a1) 1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0))
         ($k2 (+ (fld0$1 a1) 1) (fld0$0 reftgen$p$0) (fld0$1 reftgen$p$0)))))))))))))

