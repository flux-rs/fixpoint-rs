;@ safe
(declare-datatype MyData (par (T) ((mkdata (field1 T)))))

(constraint
  (forall ((x (MyData (Set_Set int)))) (=> ((Set_mem 0 (field1 x)))
    ((Set_mem 0 (field1 x))))
  )
)
