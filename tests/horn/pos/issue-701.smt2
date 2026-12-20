;@ safe
(declare-datatype MyData (par (T) ((mkdata (field1 T)))))

(constraint
  (forall ((x (MyData (Set int)))) (=> ((set.member 0 (field1 x)))
    ((set.member 0 (field1 x))))
  )
)
