#!/bin/sh
set -eu
umask 077

fail() {
    printf 'talia install: %s\n' "$*" >&2
    exit 1
}

os=$(uname -s)
arch=$(uname -m)
case "$os:$arch" in
    Darwin:arm64) target=aarch64-apple-darwin ;;
    Linux:x86_64) target=x86_64-unknown-linux-gnu ;;
    Linux:aarch64|Linux:arm64) target=aarch64-unknown-linux-gnu ;;
    *) fail "unsupported platform: $os $arch (use macOS ARM64, Linux x86-64, or Linux ARM64)" ;;
esac

if [ "$os" = Linux ]; then
    libc=$(getconf GNU_LIBC_VERSION 2>/dev/null) ||
        fail "Linux requires glibc 2.31 or newer, but the installer could not determine the system's glibc version."
    if ! printf '%s\n' "$libc" | LC_ALL=C awk '
        /^glibc [0-9]+\.[0-9]+(\.[0-9]+)?$/ {
            split($2, version, ".")
            if (version[1] > 2 || (version[1] == 2 && version[2] >= 31)) supported = 1
        }
        END { exit !supported }
    '; then
        fail "Linux requires glibc 2.31 or newer, but the system reports $libc."
    fi
fi

version=${TALIA_VERSION:-0.7.0}
case "$version" in
    [!0-9]*|*[!0-9A-Za-z.+-]*) fail "invalid TALIA_VERSION: $version (omit the v prefix)" ;;
esac
base=${TALIA_RELEASE_BASE_URL:-https://github.com/CLAIRBRIDGE/talia/releases/download}
url=${base%/}/v$version
root=${TALIA_INSTALL_ROOT:-${HOME:?HOME is not set}/.local/opt/talia}
case "$root" in
    /*) ;;
    *) fail 'TALIA_INSTALL_ROOT must be an absolute path' ;;
esac
bindir=${TALIA_BIN_DIR:-$HOME/.local/bin}
case "$bindir" in
    /*) ;;
    *) fail 'TALIA_BIN_DIR must be an absolute path' ;;
esac
name=talia-$version-$target
archive=$name.tar.gz
destination=$root/$name

# Points $bindir/talia at this version. Each version keeps its own directory; the link is the one name on PATH, so an
# update or a return to an older version changes the link and nothing else. Only a link is ever replaced.
link() {
    command=$bindir/talia
    if [ -e "$command" ] && [ ! -L "$command" ]; then
        printf 'Talia is in that directory and can be run as:\n  %s\n' "$destination/talia"
        fail "$command exists and is not a link; it was not changed, so the name talia does not run this install"
    fi
    if [ -L "$command" ] && [ -d "$command" ]; then
        fail "$command is a link to a directory; it was not changed"
    fi
    before=
    if [ -L "$command" ] && command -v readlink >/dev/null 2>&1; then
        before=$(readlink -- "$command") || before=
    fi
    mkdir -p -- "$bindir" || fail "could not create $bindir"
    pending=$(mktemp -d "$bindir/.talia-link.XXXXXXXX") || fail "could not write in $bindir"
    if ! ln -s -- "$destination/talia" "$pending/talia" || ! mv -f -- "$pending/talia" "$command"; then
        rm -rf -- "$pending"
        fail "could not link $command"
    fi
    rmdir -- "$pending"
    printf 'Linked:\n  %s\n' "$command"
    if [ -n "$before" ] && [ "$before" != "$destination/talia" ]; then
        printf 'It replaced the link that pointed to:\n  %s\n' "$before"
    fi
    case ":${PATH:-}:" in
        *":$bindir:"*) printf 'Run talia --version and talia doctor.\n' ;;
        *)
            printf 'This folder is not on PATH. Add it to PATH in the file that your shell reads at its start:\n'
            printf '  %s\n' "$bindir"
            printf 'Then run talia --version and talia doctor.\n'
            ;;
    esac
}

# Stops unless the user who runs the script owns the path and neither the group nor others can write it.
own() {
    listing=$(LC_ALL=C ls -ldn -- "$1") || fail "could not read the owner of $1"
    user=$(id -u) || fail 'could not read the user id'
    printf '%s\n' "$listing" | LC_ALL=C awk -v user="$user" '
        NR == 1 { ok = ($3 == user && substr($1, 6, 1) != "w" && substr($1, 9, 1) != "w") }
        END { exit !ok }
    ' || fail "$1 already exists, and it is not owned by you or others can write it; it was not linked and nothing was overwritten"
}

if [ -e "$destination" ] || [ -L "$destination" ]; then
    if [ -L "$destination" ] || [ ! -f "$destination/talia" ] || [ ! -x "$destination/talia" ] ||
        [ -L "$destination/talia" ]; then
        fail "$destination already exists and holds no talia executable; nothing was overwritten"
    fi
    # This copy is not downloaded and not checked again. It is linked only when nobody else can have put it there.
    own "$destination"
    own "$destination/talia"
    printf 'Talia %s is already installed in:\n  %s\n' "$version" "$destination"
    printf 'The installed copy was not checked again.\n'
    link
    exit 0
fi

command -v curl >/dev/null 2>&1 || fail 'install curl before running this script'
if command -v sha256sum >/dev/null 2>&1; then
    set -- sha256sum
elif command -v shasum >/dev/null 2>&1; then
    set -- shasum -a 256
else
    fail 'install sha256sum or shasum before running this script'
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/talia-install.XXXXXXXX") ||
    fail 'could not create a temporary directory'
stage=
cleanup() {
    rm -rf -- "$tmp"
    if [ -n "$stage" ]; then
        rm -rf -- "$stage"
    fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

download() {
    curl -q --proto '=https,file' --proto-redir '=https' -fsSL -o "$tmp/$1" "$url/$1"
}

download SHA256SUMS || fail "could not download $url/SHA256SUMS"
expected=$(LC_ALL=C awk -v archive="$archive" '
    NF == 2 && ($2 == archive || $2 == "*" archive) {
        matches++
        if (length($1) == 64 && $1 !~ /[^0-9a-fA-F]/) hash = tolower($1)
    }
    END {
        if (matches != 1 || hash == "") exit 1
        print hash
    }
' "$tmp/SHA256SUMS") || fail "no unique valid checksum for $archive in $url/SHA256SUMS; this target may not be published"
download "$archive" || fail "could not download $url/$archive"
actual=$("$@" < "$tmp/$archive") || fail "could not hash $archive"
actual=${actual%% *}
[ "$actual" = "$expected" ] || fail "SHA-256 checksum mismatch for $archive"

tar -xzf "$tmp/$archive" -C "$tmp" || fail "could not unpack $archive"
bundle=$tmp/$name
if [ ! -f "$bundle/talia" ] || [ ! -x "$bundle/talia" ] ||
    [ -L "$bundle" ] || [ -L "$bundle/talia" ]; then
    fail "$archive does not contain an executable $name/talia"
fi
mkdir -p -- "$root" || fail "could not create $root"
stage=$(mktemp -d "$root/.talia-stage.XXXXXXXX") ||
    fail "could not create a staging directory in $root"
cp -R -- "$bundle" "$stage/$name" || fail "could not stage $archive in $root"
if ! mv -n -- "$stage/$name" "$root/" || [ -e "$stage/$name" ]; then
    fail "could not publish $destination; nothing was overwritten"
fi
printf 'Installed Talia %s in:\n  %s\n' "$version" "$destination"
rmdir -- "$stage" || fail "could not remove $stage"
stage=
link
