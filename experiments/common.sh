# Shared settings for the experiment scripts. Source this file; don't run it.
#
#   LF_DIR    checkout of liquid-fixpoint (its tests/horn is the corpus)
#   FIXPOINT  liquid-fixpoint binary
#   TIMEOUT   seconds per solver/fixpoint run
set -u
EXP_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
: "${LF_DIR:?set LF_DIR to a liquid-fixpoint checkout (commit 6e57b83 was used)}"
FIXPOINT=${FIXPOINT:-fixpoint}
TIMEOUT=${TIMEOUT:-60}
HORN="$LF_DIR/tests/horn"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

# Print the tool versions at the top of each results file.
versions() {
  echo "# date: $(date -u +%Y-%m-%d)"
  echo "# liquid-fixpoint: $(cd "$LF_DIR" && git rev-parse --short HEAD 2>/dev/null || echo unknown), binary: $("$FIXPOINT" --version 2>/dev/null | grep -m1 '^fixpoint')"
  echo "# z3: $(z3 --version)"
  echo "# cvc5: $(cvc5 --version 2>/dev/null | head -1)"
  echo "# timeout: ${TIMEOUT}s"
}

# timed CMD...: runs CMD with the timeout; prints "<seconds> <exit code>" (124 = timeout).
timed() {
  local s e r
  s=$(date +%s.%N)
  timeout "$TIMEOUT" "$@" >"$WORK/out" 2>&1; r=$?
  e=$(date +%s.%N)
  awk -v s="$s" -v e="$e" -v r="$r" 'BEGIN { printf "%.3f %s\n", e - s, r }'
}

# verdict FILE [ARGS]: liquid-fixpoint's verdict, read from its output rather than its exit code.
verdict() {
  local out
  out=$(timeout "$TIMEOUT" "$FIXPOINT" "$@" 2>&1)
  if [ $? = 124 ]; then echo timeout
  elif grep -q 'Unsafe' <<<"$out"; then echo unsafe
  elif grep -q 'Safe' <<<"$out"; then echo safe
  elif grep -q 'CRASH\|Error\|exception' <<<"$out"; then echo error
  else echo unknown; fi
}
