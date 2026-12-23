;@ unsafe
;; `return`, over a sort constructor, is uninterpreted: `(return 1)` and `(return 2)` at `list` may be equal.

(declare-datatype list (par (A) ((nil) (cons (head A) (tail (list A))))))
(declare-const return (par ((M 1) A) (func (A) (M A))))

(constraint
 (forall ((x (list int)))
  (=> ((= x (return 1))) ((= x (return 2))))))
