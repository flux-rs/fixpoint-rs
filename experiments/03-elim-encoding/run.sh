#!/usr/bin/env bash
# How should solutions of eliminated kvars be sent to the solver?
# Compares liquid-fixpoint, define-fun with exists, and shared instances on the
# chain family of gen.py, each on a valid (BOUND=2n) and an invalid (BOUND=2n-1)
# instance. Justifies PLAN.md 1.6, task Z2, and cvc5's --decision=internal (S2).
# Expected answers: fixpoint valid = safe, invalid = unsafe; SMT valid = unsat, invalid = sat.
source "$(dirname "$0")/../common.sh"
D=$(dirname "$0")
versions
echo "# columns: n | encoding | valid: seconds answer | invalid: seconds answer"
answer() {  # last line of the solver output, or the verdict for fixpoint
  case "$2" in 124) echo timeout ;; *) tail -1 "$WORK/out" ;; esac
}
row() {  # row N LABEL MODE CMD...
  local n=$1 label=$2 mode=$3; shift 3
  local line="$n | $label"
  for b in $((2 * n)) $((2 * n - 1)); do
    python3 -I "$D/gen.py" "$mode" "$n" "$b" > "$WORK/q.smt2"
    read -r t r < <(timed "$@" "$WORK/q.smt2")
    if [ "$mode" = fixpoint ]; then
      case $r in 0) a=safe ;; 1) a=unsafe ;; 124) a=timeout ;; *) a="exit $r" ;; esac
    else a=$(answer x "$r"); fi
    line="$line | $t $a"
  done
  echo "$line"
}
for n in 4 8 10 12 14 16 32 64 128; do
  [ "$n" -le 16 ] && row "$n" "liquid-fixpoint (z3)" fixpoint "$FIXPOINT" -q
  [ "$n" -le 16 ] && row "$n" "z3, define-fun+exists" defs-z3 z3 -smt2
  row "$n" "cvc5, define-fun+exists" defs-cvc5 cvc5 -L smt2
  row "$n" "z3, shared instances" inst-z3 z3 -smt2
  [ "$n" -le 16 ] && row "$n" "cvc5, shared instances" inst-cvc5 cvc5 -L smt2
  row "$n" "cvc5 --decision=internal, shared instances" inst-cvc5 cvc5 -L smt2 --decision=internal
done
echo
echo "## cvc5 options on shared instances, n=16 valid"
python3 -I "$D/gen.py" inst-cvc5 16 32 > "$WORK/q16.smt2"
for o in "" "--decision=justification" "--decision=internal" "--arith-rewrite-equalities" "--no-static-learning"; do
  read -r t r < <(timed cvc5 -L smt2 $o "$WORK/q16.smt2")
  echo "options [$o]: $t $(answer x "$r")"
done
