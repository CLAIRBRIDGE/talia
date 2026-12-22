#!/bin/bash
# measure_tla_fixtures.sh [folders|roots|all]: TLC's parser (tla2sany.SANY of the TLC jar) on the modules of
# tests/fixtures/tla-input, written as data by scripts/tlc/tla_roots_to_json.py:
#   folders (default): every module that tests/fixtures/tla-input/semantic/measured-roots.json does not hold,
#                      into tests/fixtures/tla-input/semantic/measured-folders.json;
#   roots:             every root that measured-roots.json lists, again, into measured-roots.json (a corpus root
#                      "corpus:<path>" is relative to the Examples specifications directory);
#   all:               both.
# Environment, as the tests use it:
#   TALIA_TLC_JAR      the TLC jar (tla2tools 1.7.4);
#   TALIA_TLC_PINNED   the class path of the judge: its entries after the first (the community modules) are put on
#                      SANY's class path;
#   TALIA_TLA_LIBRARY  the library folder, passed as -DTLA-Library;
#   TALIA_JAVA         the java binary (default: java on the PATH);
#   TALIA_TLA_EXAMPLES the Examples checkout or its specifications directory (roots and all only).
# SANY's absolute paths are written as <LIBRARY>, <EXAMPLES>, <JAR> or relative paths (scripts/tlc/tla_roots_to_json.py).
# SANY runs in the folder of each module. Scratch output: target/tla-measure/.
set -euo pipefail
export LC_ALL=C
mode=${1:-folders}
case "$mode" in folders|roots|all) ;; *) echo "usage: $0 [folders|roots|all]" >&2; exit 2;; esac
need() { [ -n "${!1:-}" ] || { echo "$0: $1 is not set ($2)" >&2; exit 2; }; }
need TALIA_TLC_JAR "the TLC jar, tla2tools 1.7.4"
need TALIA_TLC_PINNED "the judge's class path; its entries after the first are the community modules"
need TALIA_TLA_LIBRARY "the library folder of TLC (-DTLA-Library)"
if [ "$mode" != folders ]; then
  need TALIA_TLA_EXAMPLES "the Examples checkout or its specifications directory"
  examples=$TALIA_TLA_EXAMPLES
  [ ! -d "$examples/specifications" ] || examples=$examples/specifications
  TALIA_TLA_EXAMPLES=$(cd "$examples" && pwd -P)
  export TALIA_TLA_EXAMPLES
fi
root=$(cd "$(dirname "$0")/../.." && pwd)
fixtures=$root/tests/fixtures/tla-input
data=$fixtures/semantic
java=${TALIA_JAVA:-java}
community=${TALIA_TLC_PINNED#*:}
[ "$community" != "$TALIA_TLC_PINNED" ] || community=
classpath=$TALIA_TLC_JAR${community:+:$community}
scratch=$root/target/tla-measure
export TALIA_MEASURE_FIXTURES=$fixtures TALIA_MEASURE_ROOT=$root
mkdir -p "$scratch"
banner='^Parsing file\|^Semantic processing\|^$\|^\*\*\*\*\|SANY Version\|^Residual stack\|starting at line\|^tla2sany.semantic.AbortException\|^In module\|^Fatal errors\|^Could not parse'

# sany FOLDER FILE KEY OUT: one entry "### KEY" and SANY's text without its banner, or CLEAN.
sany() {
  local text
  text=$(cd "$1" && timeout 120 "$java" -DTLA-Library="$TALIA_TLA_LIBRARY" -cp "$classpath" tla2sany.SANY "$2" 2>&1 | grep -v "$banner" || true)
  echo "### $3" >> "$4"
  if [ -z "$text" ]; then echo CLEAN >> "$4"; else echo "$text" >> "$4"; fi
}

if [ "$mode" != folders ]; then
  out=$scratch/ROOTS-roots.txt; : > "$out"
  python3 -c 'import json,sys; [print(c["root"]) for c in json.load(open(sys.argv[1]))]' "$data/measured-roots.json" |
  while read -r key; do
    case "$key" in
      corpus:*) path=$TALIA_TLA_EXAMPLES/${key#corpus:};;
      *) path=$fixtures/$key;;
    esac
    [ -f "$path" ] || { echo "$0: measured root not found: $path" >&2; exit 1; }
    sany "$(dirname "$path")" "$(basename "$path")" "$key" "$out"
  done
  python3 "$root/scripts/tlc/tla_roots_to_json.py" "$out" "$data/measured-roots.json"
fi
if [ "$mode" != roots ]; then
  out=$scratch/ROOTS-folders.txt; : > "$out"
  (cd "$fixtures" && find . -name '*.tla' | sed 's|^\./||' | sort) | while read -r rel; do
    grep -q "\"root\": \"$rel\"" "$data/measured-roots.json" && continue
    sany "$fixtures/$(dirname "$rel")" "$(basename "$rel")" "$rel" "$out"
  done
  python3 "$root/scripts/tlc/tla_roots_to_json.py" "$out" "$data/measured-folders.json"
fi
