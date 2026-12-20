;@ safe
 
 
 
 
 
 
 
 
(constraint
  (and
    (forall ((m1 (Array Int Int))) (=> ((= m1 ((as const (Array Int Int)) 0)))
      (and
        (forall ((v Int)) (=> ((= v (select m1 100)))
          ((= v 0))))
        (forall ((m2 (Array Int Int))) (=> ((=
                                        m2
                                        (store (store m1 10 1) 20 2)))
          (and
            (forall ((v Int)) (=> ((= v (select m2 10)))
              ((= v 1))))
            (forall ((v Int)) (=> ((= v (select m2 20)))
              ((= v 2))))
            (forall ((v Int)) (=> ((= v (select m2 30)))
              ((= v 0))))))))))))