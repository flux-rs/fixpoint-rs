#!/usr/bin/env bash
# Runs every experiment and rewrites its results.txt. Takes about 15 minutes.
set -eu
cd "$(dirname "$0")"
for d in 0*/; do
  echo "== $d" >&2
  bash "$d/run.sh" > "$d/results.txt"
done
