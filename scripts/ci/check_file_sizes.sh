#!/usr/bin/env bash
# check_file_sizes.sh: every Rust file under src/ has at most 500 lines, except
# the files in scripts/ci/file-size-exceptions.txt, each up to its listed max.
set -uo pipefail
cd "$(dirname "$0")/../.."
find src -name '*.rs' -exec wc -l {} + | grep -v ' total$' | LC_ALL=C sort -k2 \
  | awk -v limit=500 '
    FNR == NR {
      if ($0 ~ /^[[:space:]]*(#|$)/) next
      if (NF < 3) { print "file-size: " $1 " has no reason in the exceptions list"; bad = 1 }
      max[$1] = $2; listed[$1] = 1; next
    }
    {
      seen[$2] = 1; allowed = ($2 in max) ? max[$2] : limit
      if ($1 > allowed) { print "file-size: " $2 " has " $1 " lines (limit " allowed ")"; bad = 1 }
    }
    END {
      for (f in listed) if (!(f in seen)) { print "file-size: listed exception " f " does not exist"; bad = 1 }
      if (bad) exit 1; print "file-size: ok"
    }' scripts/ci/file-size-exceptions.txt -
