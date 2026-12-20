#!/usr/bin/env bash
# Regenerates one corpus: `./gen.sh flux` from flux's regression tests, `./gen.sh tock` from tock's flux-verified
# crates. See README.md for the environment it needs.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
FLUX_DIR=$(realpath "${FLUX_DIR:-$HERE/../../../flux}")
TOCK_DIR=$(realpath "${TOCK_DIR:-$HERE/../../../tock}")
FLUX_SYSROOT=${FLUX_SYSROOT:-$HOME/.flux/sysroot}
JOBS=${JOBS:-$(nproc)}
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

# Runs the flux driver on one regression test, $FLUX_DIR/tests/tests/$1, dumping its queries in $WORK/dump/$1-without-.rs.
flux_test() {
  local rel=$1 L=$FLUX_SYSROOT/lib
  local src=$FLUX_DIR/tests/tests/$rel dir=$WORK/dump/${rel%.rs}
  mkdir -p "$dir/build"
  local extra; extra=$(grep -m1 -oP '^//@ ?compile-flags: ?\K.*' "$src" || true)
  (cd "$dir/build" && timeout 600 env LD_LIBRARY_PATH="$TC_LIB" "$FLUX_SYSROOT/bin/flux-driver" \
    --crate-type=rlib --edition=2021 -L "$L" \
    --extern flux_rs="$L/libflux_rs.rlib" --extern flux_attrs="$L/libflux_attrs.so" \
    --extern flux_core="$L/libflux_core.rlib" --extern flux_alloc="$L/libflux_alloc.rlib" \
    -Fverify=on -Fsysroot="$FLUX_SYSROOT" -Fsummary=off -Fdump-constraint=on -Flog-dir="$dir" \
    --emit=metadata $extra "$src" > /dev/null 2>&1) || true
  rm -rf "$dir/build"
}

# Keeps the query $WORK/dump/$1 in LF's syntax as $LF_OUT/$1, labels it with liquid-fixpoint's verdict, and writes
# it, converted, to $OUT/$1. The original's comments name source files: paths into the flux checkout start with
# `flux/`, and paths into the home directory with `~/`.
label() {
  local rel=$1 src=$LF_OUT/$1 dst=$OUT/$1 tmp verdict
  mkdir -p "$(dirname "$dst")" "$(dirname "$src")"
  sed -e "s|$FLUX_DIR/|flux/|g" -e "s|$HOME/|~/|g" "$WORK/dump/$1" > "$src"
  tmp=$(mktemp -d); cp "$src" "$tmp/q.smt2"
  local lf rc=0
  lf=$(cd "$tmp" && timeout 60 fixpoint q.smt2 2>&1 | sed 's/\x1b\[[0-9;]*m//g') || rc=$?
  rm -rf "$tmp"
  if [ $rc = 124 ]; then verdict="error: liquid-fixpoint times out"
  elif grep -q '^Safe' <<<"$lf"; then verdict=safe
  elif grep -q '^Unsafe' <<<"$lf"; then verdict=unsafe
  else verdict="error: liquid-fixpoint fails"; fi
  python3 "$HERE/lf2smt.py" "$src" "$dst" "$verdict" || rm -f "$dst"
}
export -f flux_test label
export WORK FLUX_DIR FLUX_SYSROOT HERE

case ${1:-} in
  flux)
    TC=$(sed -n 's/^toolchain = "\(.*\)"/\1/p' "$FLUX_SYSROOT/sysroot.toml")
    export TC_LIB; TC_LIB=$(rustc +"$TC" --print sysroot)/lib
    # Tests that need an auxiliary crate, or are ignored, are left out.
    (cd "$FLUX_DIR/tests/tests" && find pos neg -name '*.rs' | sort \
      | xargs grep -L -E '^//@ ?(aux-build|ignore-test)' | xargs -P "$JOBS" -I{} bash -c 'flux_test {}')
    ;;
  tock)
    # The crates whose `[package.metadata.flux]` enables flux. Each dumps the queries of its dependencies too; only
    # its own are kept.
    for p in kernel cortexm rv32i flux_support; do
      (cd "$TOCK_DIR" && CARGO_TARGET_DIR=$WORK/target \
        FLUXFLAGS="-Fdump-constraint=on -Flog-dir=$WORK/log/$p" cargo flux --offline -p "$p" > /dev/null 2>&1) \
        || echo "warning: flux fails on tock's $p" >&2
      mkdir -p "$WORK/dump/$p"; cp "$WORK/log/$p/$p".*.smt2 "$WORK/dump/$p/"
    done
    ;;
  *) echo "usage: $0 flux|tock" >&2; exit 2 ;;
esac

export OUT=$HERE/$1 LF_OUT=$HERE/lf/$1
rm -rf "$OUT" "$LF_OUT"
(cd "$WORK/dump" && find . -name '*.smt2' | sed 's|^\./||' | sort | xargs -P "$JOBS" -I{} bash -c 'label {}')
echo "$1: $(find "$OUT" -name '*.smt2' | wc -l) queries"
