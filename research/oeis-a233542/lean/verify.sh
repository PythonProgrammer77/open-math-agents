#!/usr/bin/env bash
# Run with a cached formal-conjectures checkout. The checkout is left unchanged.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="${1:-${OMA_FC:-}}"
if [[ -z "$fc" || ! -f "$fc/lakefile.toml" ]]; then
  echo 'Supply the path to the formal-conjectures checkout with its Mathlib cache.' >&2
  exit 2
fi
cd "$fc"
expected=9097e2f90e66d2f6244209cb1c07f7120d17ec53
if [[ "$(git rev-parse HEAD)" != "$expected" ]]; then
  echo "Expected formal-conjectures commit $expected" >&2
  exit 2
fi
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
compiler="$(lake env which lean)"
cd "$build"
mkdir OMAStatements OMAReductions
cp "$src"/OMAStatements/*.lean OMAStatements/
cp "$src"/../reductions/oeis-a233542.R2.lean OMAReductions/R_oeis_a233542_R2.lean
cp "$src"/../proofs/oeis-a233542.R2.H1.lean SingleFile.lean
echo '#print axioms OMA.solution' >> SingleFile.lean
cp "$src"/*.lean .
compile_module() {
  echo "Checking $1"
  "$compiler" -j1 -s 65536 -o "$1.olean" "$1.lean"
}
check_group() {
  local -a pids=()
  local name pid
  local rc=0
  for name in "$@"; do
    compile_module "$name" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid" || rc=1; done
  return "$rc"
}
"$compiler" --version
compile_module OMAStatements/S_oeis_a233542
check_group Entries Trial OMAReductions/R_oeis_a233542_R2
check_group CertTest Local Consequence
check_group Checks0 Checks1 Checks2 Sound MersenneFamily
check_group Checks3 Checks4 Checks5 SingleFile
compile_module Verified
compile_module Conclusion
echo 'All proof modules checked.'
