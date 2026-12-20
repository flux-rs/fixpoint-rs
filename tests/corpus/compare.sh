#!/usr/bin/env bash
# Compares liquid-fixpoint with fixpoint-rs on the corpora named (default: all): LF solves each query in its own
# syntax (lf/<corpus>/), fixpoint-rs the same query in ours (<corpus>/), twice: with the solver as a process, and with
# its API (`--api`). Writes one line per query to $TABLE, and prints where the verdicts differ, the total times, and
# the queries where fixpoint-rs is much slower or faster than LF. Options after `--` go to fixpoint-rs, in both runs,
# e.g. `./compare.sh tock -- --solver cvc5`.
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
  printf '%s\t%s\t%s\t%s\t%s\n' "$rel" "$lf" "$lft" "$(rs "$rel")" "$(rs "$rel" --api)"
}

# Runs fixpoint-rs on one query, with the options given after it; prints its verdict and seconds.
rs() {
  local rel=$1 s e out rc v; shift
  s=$(date +%s.%N); out=$(timeout "$TIMEOUT" "$FIXPOINT_RS" $OPTS "$@" "$rel" 2>&1); rc=$?; e=$(date +%s.%N)
  if [ $rc = 124 ]; then v=timeout
  else case $(head -1 <<<"$out") in safe) v=safe ;; unsafe) v=unsafe ;; *) v=error ;; esac; fi
  printf '%s\t%s' "$v" "$(awk -v s="$s" -v e="$e" 'BEGIN { printf "%.3f", e - s }')"
}
export -f one rs
cd "$HERE"
# Without the solver's API built in, every `--api` run would be an error: stop before the long run instead.
if ! out=$("$FIXPOINT_RS" $OPTS --api ../horn/pos/icfp17-ex1.smt2 2>&1); then
  echo "compare.sh: fixpoint-rs can't run with --api: $out" >&2; exit 1
fi
mkdir -p "$(dirname "$TABLE")"
{
  printf 'query\tlf\tlf_s\trs\trs_s\tapi\tapi_s\n'
  for c in "${corpora[@]}"; do find "$c" -name '*.smt2'; done | sort | xargs -P "$JOBS" -I{} bash -c 'one "{}"' | sort
} > "$TABLE"

awk -F'\t' -v table="$TABLE" '
  NR == 1 { next }
  { n++; lft += $3; rst += $5; apit += $7; pair[$2 " / " $4 " / " $6]++ }
  $2 != $4 || $2 != $6 { diff[++nd] = $1 "\t" $2 "\t" $4 "\t" $6 }
  # Ratios of queries that take either tool at least 0.1 s; faster ones are mostly process start-up.
  { ratio("process", $3, $5, $1); ratio("api", $3, $7, $1) }
  function ratio(run, l, r, q,   x) {
    if (!((l >= 0.1 || r >= 0.1) && l > 0 && r > 0)) return
    x = r / l; logsum[run] += log(x); nr[run]++
    if (x >= 2) slow[run, ++ns[run]] = sprintf("%6.1fx  %8.3fs %8.3fs  %s", x, l, r, q)
    if (x <= 0.5) fast[run, ++nf[run]] = sprintf("%6.1fx  %8.3fs %8.3fs  %s", 1 / x, l, r, q)
  }
  END {
    printf "%d queries; table in %s\n\n", n, table
    print "Verdicts (LF / fixpoint-rs / fixpoint-rs --api):"
    for (p in pair) printf "  %5d  %s\n", pair[p], p
    printf "\nTotal time: LF %.1fs, fixpoint-rs %.1fs, fixpoint-rs --api %.1fs\n", lft, rst, apit
    for (k = 1; k <= 2; k++) {
      run = k == 1 ? "process" : "api"; name = k == 1 ? "fixpoint-rs" : "fixpoint-rs --api"
      if (nr[run]) printf "Geometric mean of %s/LF time, over the %d queries that take either 0.1s or more: %.2f\n", name, nr[run], exp(logsum[run] / nr[run])
    }
    if (nd) { printf "\nDifferent verdicts (query, LF, fixpoint-rs, fixpoint-rs --api):\n"; for (i = 1; i <= nd; i++) print "  " diff[i] }
    for (k = 1; k <= 2; k++) {
      run = k == 1 ? "process" : "api"; name = k == 1 ? "fixpoint-rs" : "fixpoint-rs --api"
      if (ns[run]) { printf "\n%s 2x slower or more (ratio, LF, %s, query):\n", name, name; for (i = 1; i <= ns[run]; i++) print "  " slow[run, i] }
      if (nf[run]) { printf "\n%s 2x faster or more (ratio, LF, %s, query):\n", name, name; for (i = 1; i <= nf[run]; i++) print "  " fast[run, i] }
    }
  }' "$TABLE"
