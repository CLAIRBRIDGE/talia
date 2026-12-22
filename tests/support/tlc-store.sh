#!/usr/bin/env bash
# A stand-in for `java` that keeps the answers of the judge's TLC runs in a store.
#
# The census judge test (tests/it/tla_input/corpus.rs) puts this file in
# TALIA_JAVA when TALIA_TLA_JUDGE_STORE names a folder, and the real java in
# TALIA_TLA_JUDGE_JAVA. `talia` itself is not changed: it starts this file where it
# would start java.
#
# - `java -version` (the probe before each TLC run) is answered from the store.
# - A `tlc2.TLC` run: the key is a SHA-256 over the arguments (the text of the run
#   folder replaced by a placeholder), the bytes of each file in the run folder
#   (the spec, every module of its folder, the shipped modules, judge.cfg), the
#   bytes of each class path entry (the TLC jar), the files of the -DTLA-Library
#   folder, and the java launcher. A changed byte of any of them is a new key. The
#   entry holds TLC's exit code, standard output and standard error; the judge
#   reads them as it reads a live run. A hit starts no Java process. A miss runs
#   java, stores the entry, and prints it. A run that a signal ended (the judge's
#   time limit) is not stored.
# - Any other call goes to the real java.
# Each call appends one line to STORE/log: hit, miss, version-hit, version-miss.
set -u
store=${TALIA_TLA_JUDGE_STORE:?TALIA_TLA_JUDGE_STORE names the store folder}
real=$(command -v -- "${TALIA_TLA_JUDGE_JAVA:-java}") || {
    echo "tlc-store.sh: no java at ${TALIA_TLA_JUDGE_JAVA:-java}" >&2
    exit 127
}
real=$(readlink -f -- "$real")
placeholder=@TALIA_JUDGE_RUN_FOLDER@
mkdir -p -- "$store"

sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum | cut -d' ' -f1
    else
        shasum -a 256 | cut -d' ' -f1
    fi
}

# The bytes of every file under a folder, by relative name.
folder_hash() {
    (cd -- "$1" && LC_ALL=C find . -type f -not -path './states/*' | LC_ALL=C sort |
        while IFS= read -r file; do
            printf 'file %s %s\n' "$file" "$(sha <"$file")"
        done)
}

launcher() {
    printf 'java %s %s\n' "$real" "$(sha <"$real")"
    local release
    release=$(dirname -- "$(dirname -- "$real")")/release
    [ -f "$release" ] && printf 'release %s\n' "$(sha <"$release")"
    printf 'env JAVA_TOOL_OPTIONS=%s _JAVA_OPTIONS=%s\n' "${JAVA_TOOL_OPTIONS-}" "${_JAVA_OPTIONS-}"
}

log() {
    printf '%s %s %s\n' "$1" "$2" "$3" >>"$store/log"
}

# Prints a stored entry, the placeholder replaced by the run folder, and exits
# with its code.
replay() {
    FROM=$placeholder TO=$2 perl -pe 's/\Q$ENV{FROM}\E/$ENV{TO}/g' <"$1/stdout"
    FROM=$placeholder TO=$2 perl -pe 's/\Q$ENV{FROM}\E/$ENV{TO}/g' <"$1/stderr" >&2
    exit "$(cat -- "$1/exit")"
}

# Runs the real java into a new entry; stores it unless a signal ended the run.
# `setpriv --pdeathsig` ends java when this script is killed.
fill() {
    local key=$1 folder=$2 kind=$3 name=$4
    shift 4
    local new code
    new=$(mktemp -d "$store/.new-XXXXXX")
    printf '%s\n' "$KEY_TEXT" >"$new/key.txt"
    if command -v setpriv >/dev/null 2>&1; then
        setpriv --pdeathsig KILL -- "$real" "$@" >"$new/out" 2>"$new/err"
    else
        "$real" "$@" >"$new/out" 2>"$new/err"
    fi
    code=$?
    if [ -n "$folder" ]; then
        FROM=$folder TO=$placeholder perl -pe 's/\Q$ENV{FROM}\E/$ENV{TO}/g' <"$new/out" >"$new/stdout"
        FROM=$folder TO=$placeholder perl -pe 's/\Q$ENV{FROM}\E/$ENV{TO}/g' <"$new/err" >"$new/stderr"
    else
        cat -- "$new/out" >"$new/stdout"
        cat -- "$new/err" >"$new/stderr"
    fi
    rm -f -- "$new/out" "$new/err"
    printf '%s\n' "$code" >"$new/exit"
    if [ "$code" -ge 128 ]; then
        log "$kind-not-stored" "$key" "$name"
        cat -- "$new/stdout"
        cat -- "$new/stderr" >&2
        rm -f -- "$new/stdout" "$new/stderr" "$new/exit" "$new/key.txt"
        rmdir -- "$new"
        exit "$code"
    fi
    if [ -e "$store/$key" ]; then
        rm -f -- "$new/stdout" "$new/stderr" "$new/exit" "$new/key.txt"
        rmdir -- "$new"
    else
        mv -- "$new" "$store/$key"
    fi
    log "$kind" "$key" "$name"
    replay "$store/$key" "$folder"
}

if [ "$#" -eq 1 ] && [ "$1" = "-version" ]; then
    KEY_TEXT=$(printf 'talia judge store 1: java -version\n'; launcher)
    key=version-$(printf '%s\n' "$KEY_TEXT" | sha)
    if [ -f "$store/$key/exit" ]; then
        log version-hit "$key" -
        replay "$store/$key" ""
    fi
    fill "$key" "" version-miss - "$@"
fi

tlc=no
folder=
library=
classpath=
previous=
for argument in "$@"; do
    case $argument in
    tlc2.TLC) tlc=yes ;;
    -Djava.io.tmpdir=*) folder=${argument#-Djava.io.tmpdir=} ;;
    -DTLA-Library=*) library=${argument#-DTLA-Library=} ;;
    esac
    [ "$previous" = "-cp" ] && classpath=$argument
    previous=$argument
done
if [ "$tlc" != yes ] || [ -z "$folder" ]; then
    exec "$real" "$@"
fi

KEY_TEXT=$(
    printf 'talia judge store 1: tlc\n'
    launcher
    for argument in "$@"; do
        printf 'arg %s\n' "${argument//"$folder"/$placeholder}"
    done
    folder_hash .
    IFS=: read -r -a entries <<<"$classpath"
    for entry in "${entries[@]}"; do
        if [ -d "$entry" ]; then
            printf 'class path folder %s\n' "$entry"
            folder_hash "$entry"
        elif [ -f "$entry" ]; then
            printf 'class path file %s %s\n' "$entry" "$(sha <"$entry")"
        else
            printf 'class path missing %s\n' "$entry"
        fi
    done
    if [ -n "$library" ] && [ -d "$library" ]; then
        printf 'library %s\n' "$library"
        folder_hash "$library"
    fi
)
key=tlc-$(printf '%s\n' "$KEY_TEXT" | sha)
name="${*: -1}"
if [ -f "$store/$key/exit" ]; then
    log hit "$key" "$name"
    replay "$store/$key" "$folder"
fi
fill "$key" "$folder" miss "$name" "$@"
