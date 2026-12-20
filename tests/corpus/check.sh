#!/usr/bin/env bash
# Runs fixpoint-rs on every query of the corpora named (default: all), and prints each whose outcome isn't its
# directive's, then a count. Pass the binary's options after `--`, e.g. `./check.sh flux -- --solver cvc5`.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
FIXPOINT_RS=${FIXPOINT_RS:-$HERE/../../target/release/fixpoint}
JOBS=${JOBS:-$(nproc)}
corpora=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do corpora+=("$1"); shift; done
[ "${1:-}" = -- ] && shift
[ ${#corpora[@]} = 0 ] && corpora=(flux tock)
export FIXPOINT_RS OPTS="$*"

one() {
  local want got
  want=$(head -1 "$1" | sed -n 's/^;@ \([a-z]*\).*/\1/p')
  got=$(timeout 60 "$FIXPOINT_RS" $OPTS "$1" 2>&1); local rc=$?
  if [ $rc = 124 ]; then got=timeout; else got=$(head -1 <<<"$got"); fi
  case $got in safe|unsafe) ;; timeout) ;; *) got="error: ${got#fixpoint: }" ;; esac
  [ "$want" = "${got%%:*}" ] && echo ok || printf '%s\t%s\t%s\n' "$1" "$want" "$got"
}
export -f one
cd "$HERE"
for c in "${corpora[@]}"; do find "$c" -name '*.smt2'; done | sort | xargs -P "$JOBS" -I{} bash -c 'one "{}"' \
  | sort | awk -F'\t' '$0=="ok" {ok++; next} {print; bad++} END {printf "%d agree, %d disagree\n", ok, bad}'
