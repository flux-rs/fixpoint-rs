#!/usr/bin/env bash
# What liquid-fixpoint sends to the solver: one check-sat per candidate
# qualifier, and the left-hand side re-asserted for each constraint. Supports
# batching (PLAN.md task F3) and scope reuse (F4).
source "$(dirname "$0")/../common.sh"
versions
echo "# file | check-sat count | bytes sent"
for f in pos/self01 pos/sum-rec pos/scrape02 pos/scrape03 pos/flux-no-anf-dup pos/arbitrary-kvar-arg-cyclic; do
  rm -rf "$WORK/save"
  "$FIXPOINT" -q --save --save-dir="$WORK/save" "$HORN/$f.smt2" >/dev/null 2>&1
  q=$(find "$WORK/save" -name '*.smt2.smt2' | head -1)
  echo "$f | $(grep -c '(check-sat)' "$q") | $(wc -c < "$q")"
done
echo
echo "## Transcript for pos/self01 (solver part, comments removed)"
rm -rf "$WORK/save"
"$FIXPOINT" -q --save --save-dir="$WORK/save" "$HORN/pos/self01.smt2" >/dev/null 2>&1
q=$(find "$WORK/save" -name '*.smt2.smt2' | head -1)
sed -n '/solve: start/,$p' "$q" | grep -vE '^;|^$'
