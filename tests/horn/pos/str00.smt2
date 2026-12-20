;@ safe

(constraint
  (and
    (forall ((x String)) (=> ((= x "cat"))
      (forall ((y String)) (=> ((= y "dog"))
        (and
          ((= x "cat"))
          ((= y "dog")))))))))
