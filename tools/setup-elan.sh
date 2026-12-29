#!/bin/sh
set -eu

configured=${ELAN_EXECUTABLE:-elan}
case "$configured" in
    '~/'*) configured="$HOME/${configured#'~/'}" ;;
esac
elan_home=${ELAN_HOME:-"$HOME/.elan"}

if elan=$(command -v "$configured"); then
    "$elan" --version
    exit 0
fi

if [ "$configured" != elan ]; then
    printf 'Cannot find ELAN_EXECUTABLE=%s. Set it to an executable elan path.\n' "$configured" >&2
    exit 1
fi

for elan in "$elan_home/bin/elan" "$HOME/.elan/bin/elan"; do
    if [ -f "$elan" ] && [ -x "$elan" ]; then
        "$elan" --version
        exit 0
    fi
done

if ! command -v curl >/dev/null 2>&1; then
    printf 'curl is required to install elan. Install curl and rerun make setup.\n' >&2
    exit 1
fi

installer=$(mktemp)
trap 'rm -f "$installer"' EXIT
printf 'Installing elan into %s\n' "$elan_home"
curl --proto '=https' --tlsv1.2 -fsSL \
    https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$installer"
ELAN_HOME="$elan_home" sh "$installer" -y --default-toolchain none --no-modify-path
"$elan_home/bin/elan" --version
