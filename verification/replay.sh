#!/usr/bin/env bash
# Build and independently replay the public theorem bundle.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
mkdir -p .build
checkout_tool() {
  local repo=$1 remote=$2 revision=$3
  if [[ ! -e "$repo" ]]; then
    git init -q "$repo"
    git -C "$repo" remote add origin "$remote"
  fi
  if ! git -C "$repo" rev-parse --verify HEAD >/dev/null 2>&1; then
    git -C "$repo" fetch --depth 1 origin "$revision"
    git -C "$repo" checkout -q --detach "$revision"
  fi
  test "$(git -C "$repo" rev-parse HEAD)" = "$revision"
  git -C "$repo" diff --quiet HEAD
  printf '%s %s\n' "$repo" "$revision"
}

export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
checkout_tool .build/nanoda https://github.com/ammkrn/nanoda_lib \
  0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
(
  cd .build/nanoda
  cargo build --release --locked
)
case "$#" in
  0)
    checkout_tool .build/lean4export https://github.com/leanprover/lean4export \
      15f6055e299ad5b89345e533cc2192f4cc00f659
    (cd .build/lean4export && lake build)
    lake build
    lake env lean Check.lean
    python3 verification/check-lock.py
    lake env "$root/.build/lean4export/.lake/build/bin/lean4export" \
      Problems.DiskFive.Release.Bundle -- Problems.DiskFive.Release.Bundle |
      zstd -q -T1 -3 -o "$root/.build/Bundle.tmp.zst" -f
    mv .build/Bundle.tmp.zst .build/Bundle.ndjson.zst
    obj=.build/Bundle.ndjson.zst
    ;;
  1) obj=$1 ;;
  *) printf 'Usage: bash verification/replay.sh [Bundle.ndjson.zst]\n' >&2; exit 2 ;;
esac
sha256sum "$obj"
zstd -dc -- "$obj" |
  .build/nanoda/target/release/nanoda_bin verification/nanoda.json
