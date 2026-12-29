#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
#
# Build cdclkit-native against THIS checkout's Rust crate, and install it.
#
# This package has no Python binding of its own; the Rust checker reaches
# Python through cdclkit-native, which embeds the crate. CI used to
# `pip install cdclkit-native` from PyPI, which embeds whatever crate version
# was last *released* -- so a change to rust/ was never compared against the
# Python checker until after it shipped. Building it on rust/ compares the two
# implementations as they are in this commit.
#
# Needs: git, a Rust toolchain, network access. Installs into the current
# Python environment.
set -euo pipefail

here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

git clone --quiet --depth 1 https://github.com/carlok/cdclkit.git "$work/cdclkit"

# A path and not a [patch]: Cargo ignores a patch, with only a warning, when its
# version does not fit the one cdclkit asks for, and 0.2.0 does not fit "0.1.11".
sed -i.orig "s|^dratify = .*|dratify = { path = \"$here/rust\" }|" "$work/cdclkit/native/Cargo.toml"

# Cargo.lock still names the registry's dratify. Re-resolve.
(cd "$work/cdclkit/native" && cargo update --quiet -p dratify)

# Prove the crate that will be built is this one, not the registry's. Without
# this check the first version of this script built against crates.io and
# reported success.
pkgid=$(cd "$work/cdclkit/native" && cargo pkgid dratify)
case "$pkgid" in
  path+file://"$here"/rust*) ;;
  *) echo "error: dratify resolves to $pkgid, not $here/rust" >&2; exit 1 ;;
esac

python -m pip install --quiet maturin
(cd "$work/cdclkit/native" && maturin build --release --out "$work/dist" >/dev/null)
python -m pip install --quiet --force-reinstall --no-deps "$work"/dist/cdclkit_native-*.whl
python -c "import cdclkit_native; print('cdclkit_native built against $pkgid')"
