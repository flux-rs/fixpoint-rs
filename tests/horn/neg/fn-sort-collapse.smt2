;@ unsafe
; `f 0` at `int -> int` and at `bool -> bool` are values of different sorts, and so are the instances of `p` they
; are given to: nothing relates `p u u` to `p w w`. Applying functions through one `apply` per pair of encoded
; sorts, as LF does, makes `u` and `w` the same term, and `p u u` and `p w w` too, which proves this.

(declare-const f (par (A) (func (int) A)))
(declare-const p (par (A) (func (A A) bool)))

(constraint
  (forall ((u (func (int) int))) (=> ((= u (f 0)))
    (forall ((w (func (bool) bool))) (=> ((= w (f 0)))
      (forall ((z int)) (=> ((p u u))
        ((p w w)))))))))
