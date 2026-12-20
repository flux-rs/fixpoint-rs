;@ safe
(declare-datatype Data (par (T U) ((mk (acc (Array T U))))))

(constraint
 (forall ((x (Data int int)))
   (forall ((y (Array int int))) (=> ((= y (acc x)))
     ((> 2 1))))))