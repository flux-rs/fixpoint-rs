;@ safe
(constraint
    (forall ((x Int))
        ((let ((y 2))
            (= (* x y) (+ x x))))))
