;@ unsafe
; Withdrawing money from an account, without checking the balance.
(constraint
  (forall ((balance Int))
    (=> ((>= balance 0))
      (forall ((amount Int))
        (=> ((> amount 0))
          (forall ((left Int))
            (=> ((= left (- balance amount)))
              (and
                ; A tag names a head in the results.
                (tag ((< left balance)) "balance decreases")
                (tag ((>= left 0)) "no overdraft")
                ; Heads without a tag are fine too.
                ((!= left 0))))))))))
