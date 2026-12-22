;@ safe
(set-option :scrape head)

(declare-sort MUnit 0)

(qualif Le ((a0 Int) (a1 Int)) (<= a0 a1))

(var $k0 (Int Int Int))
(var $k1 (Int Int Int Int))



(declare-datatype Pair (par (T U)
 ((Pair (fst T) (snd U)))))
(declare-datatype MyUnit
 ((MkUnit)))


(constraint
  (and
    (forall ((a0 Int))
      (forall ((a1 Int))
        (forall ((_$ MUnit)) (=> ((>= a0 0))
          (forall ((_$ MUnit)) (=> ((<= a0 a1))
            (forall ((_$ MUnit)) (=> ((>= a1 0))
              (and
                (forall ((a2 Int)) (=> ((= a2 0))
                  (and
                    ($k0 a0 a0 a1)
                    ($k1 a2 a0 a0 a1))))
                (forall ((a3 Int))
                  (forall ((a4 Int))
                    (forall ((_$ MUnit)) (=> (and ($k0 a4 a0 a1) ($k1 a3 a4 a0 a1))
                      (and
                        (forall ((_$ MUnit)) (=> ((not (< a4 a1)))
                          ((= a3 (- a1 a0)))))
                        (forall ((_$ MUnit)) (=> ((< a4 a1))
                          (forall ((a5 Int)) (=> ((= a5 (+ a3 1)))
                            (forall ((a6 Int)) (=> ((= a6 (+ a4 1)))
                              (and
                                ($k0 a6 a0 a1)
                                ($k1 a5 a6 a0 a1))))))))))))))))))))))))