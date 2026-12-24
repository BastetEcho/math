#!/usr/bin/env bash
# Usage: bash check.sh /path/to/mathlib
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?Specify an initialized Mathlib v4.33.1 checkout.}"
lake env lean "$here/FullProof.lean"
