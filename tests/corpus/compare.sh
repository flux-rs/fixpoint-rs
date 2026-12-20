#!/usr/bin/env bash
# Compares liquid-fixpoint with fixpoint-rs on the corpora named (default: all): LF solves each query in its own
# syntax (lf/<corpus>/), fixpoint-rs the same query in ours (<corpus>/). Writes one line per query to $TABLE, and
# prints where the verdicts differ, the total times, and the queries where one is much slower than the other.
# Options after `--` go to fixpoint-rs, e.g. `./compare.sh tock -- --solver cvc5`.
#
# Runs one query at a time, so the times are comparable; JOBS=n runs n at once, faster but noisier.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
FIXPOINT=${FIXPOINT:-fixpoint}
FIXPOINT_RS=${FIXPOINT_RS:-$HERE/../../target/release/fixpoint}
TIMEOUT=${TIMEOUT:-60}
JOBS=${JOBS:-1}
TABLE=${TABLE:-$HERE/../../target/corpus-compare.tsv}
corpora=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do corpora+=("$1"); shift; done
[ "${1:-}" = -- ] && shift
[ ${#corpora[@]} = 0 ] && corpora=(flux tock)
export FIXPOINT FIXPOINT_RS TIMEOUT OPTS="$*"

# Runs one query with both; prints: query, LF's verdict and seconds, fixpoint-rs's verdict and seconds.
one() {
  local rel=$1 tmp s e out rc lf lft rs rst
  # LF writes its cache, `.liquid/`, beside the file: give it a copy in a directory of its own.
  tmp=$(mktemp -d); cp "lf/$rel" "$tmp/q.smt2"
  s=$(date +%s.%N); out=$(cd "$tmp" && timeout "$TIMEOUT" "$FIXPOINT" q.smt2 2>&1); rc=$?; e=$(date +%s.%N)
  rm -rf "$tmp"
  lft=$(awk -v s="$s" -v e="$e" 'BEGIN { printf "%.3f", e - s }')
  out=$(sed 's/\x1b\[[0-9;]*m//g' <<<"$out")
  if [ $rc = 124 ]; then lf=timeout
  elif grep -q '^Unsafe' <<<"$out"; then lf=unsafe
  elif grep -q '^Safe' <<<"$out"; then lf=safe
  else lf=error; fi
  s=$(date +%s.%N); out=$(timeout "$TIMEOUT" "$FIXPOINT_RS" $OPTS "$rel" 2>&1); rc=$?; e=$(date +%s.%N)
  rst=$(awk -v s="$s" -v e="$e" 'BEGIN { printf "%.3f", e - s }')
  if [ $rc = 124 ]; then rs=timeout
  else case $(head -1 <<<"$out") in safe) rs=safe ;; unsafe) rs=unsafe ;; *) rs=error ;; esac; fi
  printf '%s\t%s\t%s\t%s\t%s\n' "$rel" "$lf" "$lft" "$rs" "$rst"
}
export -f one
cd "$HERE"
mkdir -p "$(dirname "$TABLE")"
{
  printf 'query\tlf\tlf_s\trs\trs_s\n'
  for c in "${corpora[@]}"; do find "$c" -name '*.smt2'; done | sort | xargs -P "$JOBS" -I{} bash -c 'one "{}"' | sort
} > "$TABLE"

awk -F'\t' -v table="$TABLE" '
  NR == 1 { next }
  { n++; lft += $3; rst += $5; pair[$2 " / " $4]++ }
  $2 != $4 { diff[++nd] = $1 "\t" $2 "\t" $4 }
  # Ratios of queries that take either tool at least 0.1 s; faster ones are mostly process start-up.
  ($3 >= 0.1 || $5 >= 0.1) && $3 > 0 && $5 > 0 { r = $5 / $3; logsum += log(r); nr++
    if (r >= 2) slow[++ns] = sprintf("%6.1fx  %8.3fs %8.3fs  %s", r, $3, $5, $1)
    if (r <= 0.5) fast[++nf] = sprintf("%6.1fx  %8.3fs %8.3fs  %s", 1 / r, $3, $5, $1) }
  END {
    printf "%d queries; table in %s\n\n", n, table
    print "Verdicts (LF / fixpoint-rs):"
    for (p in pair) printf "  %5d  %s\n", pair[p], p
    printf "\nTotal time: LF %.1fs, fixpoint-rs %.1fs\n", lft, rst
    if (nr) printf "Geometric mean of fixpoint-rs/LF time, over the %d queries that take either 0.1s or more: %.2f\n", nr, exp(logsum / nr)
    if (nd) { printf "\nDifferent verdicts (query, LF, fixpoint-rs):\n"; for (i = 1; i <= nd; i++) print "  " diff[i] }
    if (ns) { printf "\nfixpoint-rs 2x slower or more (ratio, LF, fixpoint-rs, query):\n"; for (i = 1; i <= ns; i++) print "  " slow[i] }
    if (nf) { printf "\nfixpoint-rs 2x faster or more (ratio, LF, fixpoint-rs, query):\n"; for (i = 1; i <= nf; i++) print "  " fast[i] }
  }' "$TABLE"
