;@ safe
; test that using names which contain reserved names and operator
; does not make parsing fail.

(define-fun fmod_a
    ((x Int) (y Int))
    Bool
    (= x y))

(define-fun blob
    ((a Int))
    Bool
    (fmod_a (+ 1 a) (+ 2 a)))


(define-fun moda
    ((x Int) (y Int))
    Bool
    (= x y))

(define-fun clob
    ((a Int))
    Bool
    (moda (+ 1 a) (+ 2 a)))
