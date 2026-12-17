;@ safe
(declare-datatype Data (par (T U) ((mk (acc (Map_t T U))))))

(constraint
 (forall ((x (Data int int)) (true))
   (forall ((y (Map_t int int)) ((= y (acc x))))
     ((> 2 1)))))