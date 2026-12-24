#!/usr/bin/env bash
# Checks that z3 and cvc5 support check-sat-assuming with get-value, and :global-declarations.
source "$(dirname "$0")/../common.sh"
D=$(dirname "$0")
versions
for t in check-sat-assuming global-declarations; do
  case $t in
    check-sat-assuming) expected='unsat, sat, then a model where (> x 1) is false' ;;
    global-declarations) expected='unsat, with no error' ;;
  esac
  echo "## $t.smt2 (expected: $expected)"
  echo "z3:";   z3 -smt2 "$D/$t.smt2" 2>&1
  echo "cvc5:"; (echo '(set-logic ALL)'; echo '(set-option :incremental true)'; grep -v 'set-logic' "$D/$t.smt2") | cvc5 -L smt2 --incremental 2>&1
  echo
done
