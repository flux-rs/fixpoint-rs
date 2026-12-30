;@ safe
(declare-datatype Data (par (T U) ((mk (acc (Array T U))))))

(constraint
 (forall ((x (Data Int Int)))
   (forall ((y (Array Int Int))) (=> (= y (acc x))
     (> 2 1)))))