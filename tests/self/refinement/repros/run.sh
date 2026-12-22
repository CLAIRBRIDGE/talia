#!/bin/bash
# Runs one repro on native, TLC and Z3 with the release binary of this tree.
# Usage, from the tree root: run.sh <model.tal> [extra check flags].
T=${TALIA_BIN:-target/release/talia}
f=$1; shift
for engine in native tlc symbolic; do
  case $engine in
    tlc) extra="--workers 1" ;;
    symbolic) extra="--length 12" ;;
    *) extra="" ;;
  esac
  out=$(timeout 300 "$T" check "$f" --engine $engine --timeout 120 $extra "$@" 2>&1)
  code=$?
  echo "--- $f $engine exit=$code"
  echo "$out" | grep -vE '^\s*$' | head -30
done
