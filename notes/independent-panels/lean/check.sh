#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
pin="$(cat "$here/mathlib-revision")"
project_toolchain="$(cat "$here/lean-toolchain")"
mathlib="${MATHLIB_DIR:-$here/.mathlib}"

if [[ ! -d "$mathlib" ]]; then
  if [[ -n "${MATHLIB_DIR:-}" ]]; then
    printf 'MATHLIB_DIR does not exist: %s\n' "$mathlib" >&2
    exit 1
  fi
  mkdir -p "$mathlib"
  git -C "$mathlib" init -q
  git -C "$mathlib" fetch --depth=1 https://github.com/leanprover-community/mathlib4.git "$pin"
  git -C "$mathlib" checkout --detach -q FETCH_HEAD
fi
mathlib="$(cd "$mathlib" && pwd)"
if [[ "$(git -C "$mathlib" rev-parse HEAD)" != "$pin" ]]; then
  printf 'Mathlib must be at the pinned commit %s\n' "$pin" >&2
  exit 1
fi
if [[ "$(cat "$mathlib/lean-toolchain")" != "$project_toolchain" ]]; then
  printf 'Mathlib checkout has an unexpected Lean toolchain\n' >&2
  exit 1
fi

cd "$mathlib"
if [[ -z "${MATHLIB_DIR:-}" ]]; then
  lake exe cache get
fi
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
lake env bash -euo pipefail -c '
  here="$1"
  build="$2"
  mkdir -p "$build/Supporting"
  export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
  for m in PanelAlgebraicity PanelTranscendence PanelAlgebraicObstruction PanelConjugateMajority \
    PanelSymmetry PanelAveraging PanelRationalBox PanelRealization \
    PanelAlgebraicPacket PanelLabels PanelLabelAverage PanelBooleanLift \
    PanelUpperBounds PanelLowerBounds; do
    lean -DwarningAsError=true --root="$here" -o "$build/Supporting/$m.olean" "$here/Supporting/$m.lean"
  done
  lean -DwarningAsError=true --root="$here" -o "$build/FullProof.olean" "$here/FullProof.lean"
' check "$here" "$build" | tee "$build/audit.log"
if grep -Fq 'sorryAx' "$build/audit.log"; then
  printf 'The Lean axiom audit reported an unproved declaration.\n' >&2
  exit 1
fi
for theorem in minimum_rational minimum_irrational_algebraic transcendental_impossible; do
  grep -Fxq "'PanelFullProof.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/audit.log"
done
