;@ safe
(define-fun c0 () (Set int) (set.empty))
(define-fun c1 ((a2 int) (a3 (Set int))) (Set int) ((set.union (set.singleton a2) a3)))
(define-fun c2 ((a4 (Set int))) bool ((= a4 set.empty)))

(constraint
 (forall ((xs (Set int)))
  (and
   (forall ((_$ int)) (=> ((= xs set.empty))
    (tag ((= true (= xs set.empty))) "0")))
   (forall ((a0 int))
    (forall ((a1 (Set int)))
     (forall ((_$ int)) (=> ((= xs (set.union (set.singleton a0) a1)))
      (tag ((= false (= xs set.empty))) "1"))))))))