;@ safe
(define-fun c0 () (Set Int) set.empty)
(define-fun c1 ((a2 Int) (a3 (Set Int))) (Set Int) (set.union (set.singleton a2) a3))
(define-fun c2 ((a4 (Set Int))) Bool (= a4 set.empty))

(constraint
 (forall ((xs (Set Int)))
  (and
   (forall ((_$ Int)) (=> (= xs set.empty)
    (tag (= true (= xs set.empty)) "0")))
   (forall ((a0 Int))
    (forall ((a1 (Set Int)))
     (forall ((_$ Int)) (=> (= xs (set.union (set.singleton a0) a1))
      (tag (= false (= xs set.empty)) "1"))))))))