#!/usr/bin/env bash
# Which regression tests depend on liquid-fixpoint's implicit padding?
# Each test is clausified (see clausify.py) and solved again; files whose
# verdict changes are listed. Justifies Padding::Explicit as the default and the
# two exceptions in the manifest (PLAN.md 1.5, Part 3 item 1).
source "$(dirname "$0")/../common.sh"
D=$(dirname "$0")
versions
echo
echo "## Example: padding-example.smt2"
echo "LF, original:            $(verdict "$D/padding-example.smt2")"
python3 -I "$D/clausify.py" "$D/padding-example.smt2" > "$WORK/ex.smt2"
echo "LF, clausified:          $(verdict "$WORK/ex.smt2")"
echo "z3 Horn engine (as CHC): $(z3 -smt2 "$D/padding-example.chc.smt2") (sat = safe, unsat = unsafe)"
echo
echo "## Regression suite: original vs clausified verdict (z3)"
changed=0; total=0
for f in "$HORN"/pos/*.smt2 "$HORN"/neg/*.smt2; do
  total=$((total + 1))
  python3 -I "$D/clausify.py" "$f" > "$WORK/t.smt2"
  a=$(verdict "$f"); b=$(verdict "$WORK/t.smt2")
  if [ "$a" != "$b" ]; then
    echo "CHANGED ${f#$HORN/}: $a -> $b"; changed=$((changed + 1))
  fi
done
echo "$changed of $total files changed verdict"
