#!/usr/bin/env bash
# What does liquid-fixpoint actually conclude on each Horn regression test?
# LF's own test suite checks only exit codes (pos: 0, neg: 1), and an error also
# exits with 1. This records the verdict on z3 and cvc5 and which features each
# file uses, to build the expected-outcome manifest (PLAN.md, task P1).
source "$(dirname "$0")/../common.sh"
versions
echo "# file | z3 | cvc5 | features | options in file"
for f in "$HORN"/pos/*.smt2 "$HORN"/neg/*.smt2; do
  feats=""
  for k in define define_fun match datatype axiom constant distinct qualif cut numeric; do
    grep -qE "\($k[[:space:]]" "$f" && feats="$feats $k"
  done
  grep -q ':self' "$f" && feats="$feats :self"
  grep -qE '\(lam ' "$f" && feats="$feats lam"
  grep -qE '\(func ' "$f" && feats="$feats func-sort"
  grep -qE 'Set_|Map_|Bag_' "$f" && feats="$feats set/map"
  grep -qE 'BitVec' "$f" && feats="$feats bitvec"
  opts=$(grep -oE '"--[^"]*"' "$f" | tr -d '"' | sort -u | tr '\n' ' ')
  echo "${f#$HORN/} | $(verdict --solver=z3 "$f") | $(verdict --solver=cvc5 "$f") |$feats | $opts"
done

echo
echo "## Files that end in an error, with LF's message"
for f in "$HORN"/neg/irregular_adt_00.smt2 "$HORN"/neg/T523.smt2 "$HORN"/neg/test03.smt2 "$HORN"/neg/test04.smt2; do
  msg=$(timeout "$TIMEOUT" "$FIXPOINT" "$f" 2>&1 | grep -m1 -E 'Non-regular|free vars|cyclic|Cannot unify')
  echo "${f#$HORN/}: $(sed 's/^ *//' <<<"$msg")"
done
echo
echo "## neg/test03 without its (fixpoint \"--eliminate=horn\") line"
grep -v -- '--eliminate=horn' "$HORN/neg/test03.smt2" > "$WORK/test03.smt2"
echo "neg/test03 (pragma removed): $(verdict "$WORK/test03.smt2")"
