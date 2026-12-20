;@ safe
(constraint
  (and
    (forall ((x String)) (=> ((= x "cat"))
      (forall ((y String)) (=> ((= y "dogeral"))
        (and
          ((= (str.len x) 3))
          ((= (str.len y) 7)))))))

    (forall ((x String)) (=> ((= x "cat"))
      (forall ((y String)) (=> ((= y "caterpillar"))
        ((str.prefixof x y))))))

    (forall ((x String)) (=> ((= x "pillar"))
      (forall ((y String)) (=> ((= y "caterpillar"))
        ((str.suffixof x y))))))

    (forall ((x String)) (=> ((= x "pill"))
      (forall ((y String)) (=> ((= y "caterpillar"))
        ((str.contains y x))))))

    (forall ((x String)) (=> ((= x "hot"))
      (forall ((y String)) (=> ((= y "dog"))
        (forall ((z String)) (=> ((= z "hotdog"))
          (and
            ((= (str.++ x y) z)))))))))
  )
)
