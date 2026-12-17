#!/usr/bin/env bash
# Uses of an eliminated kvar that hold simultaneously must not share an
# instance. Justifies the sharing rule in PLAN.md 1.6 and Z2's acceptance test.
source "$(dirname "$0")/../common.sh"
D=$(dirname "$0")
versions
echo "liquid-fixpoint on two-uses.smt2:      $(verdict "$D/two-uses.smt2")   (expected: unsafe)"
for s in z3 cvc5; do
  echo "$s, one shared instance (wrong):     $($s $([ $s = z3 ] && echo -smt2 || echo -L smt2) "$D/two-uses-shared.smt2")   (unsat = claims safe)"
  echo "$s, one instance per use (correct):  $($s $([ $s = z3 ] && echo -smt2 || echo -L smt2) "$D/two-uses-separate.smt2")   (sat = unsafe)"
done
