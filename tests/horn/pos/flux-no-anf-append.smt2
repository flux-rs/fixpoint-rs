;@ safe
;; Tag 0: Ret at 57:1: 57:2 (ESpan { span: tests/tests/pos/enums/list01.rs:51:48: 51:79 (#0), base: None })

(var $k0 ((Set int) (Set int) (Set int))) ;; orig: $k0
(var $k1 ((Set int) (Set int) (Set int) int (Set int))) ;; orig: $k1

(constraint
 (forall ((xs1 (Set int)))
  (forall ((xs2 (Set int)))
   (and
    (forall ((_$ int)) (=> ((= xs1 set.empty))
     ($k0 xs2 xs1 xs2)))
    (forall ((a0 int))
     (forall ((a1 (Set int)))
      (forall ((_$ int)) (=> ((= xs1 (set.union (set.singleton a0) a1)))
       (and
        ($k1 (set.union a1 xs2) xs1 xs2 a0 a1)
        (forall ((a2 (Set int)))
         (forall ((_$ int)) (=> ($k1 a2 xs1 xs2 a0 a1)
          ($k0 (set.union (set.singleton a0) a2) xs1 xs2)))))))))
    (forall ((a3 (Set int)))
     (forall ((_$ int)) (=> ($k0 a3 xs1 xs2)
      (tag ((= a3 (set.union xs1 xs2))) "0"))))))))
