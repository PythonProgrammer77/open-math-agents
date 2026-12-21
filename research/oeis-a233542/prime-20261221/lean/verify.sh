#!/usr/bin/env bash
# Arguments are a cached formal-conjectures checkout and paths to the two earlier A233542 supplements.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="${1:-${OMA_FC:-}}"
old="${2:-$src/../../A233542}"
prev="${3:-$src/../../A233542-Research}"
prev="$(cd "$prev" && pwd)"
(cd "$prev" && sha256sum -c SHA256SUMS >/dev/null)
old="$(cd "$old" && pwd)"
(cd "$old" && sha256sum -c SHA256SUMS >/dev/null)
cd "$fc"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[[ "$(git rev-parse HEAD)" == "$pin" ]] || { echo "Expected formal-conjectures commit $pin" >&2; exit 2; }
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
compiler="$(lake env which lean)"
cd "$build"
mkdir OMAReductions
# Compile only the imported proved declarations. No open statement is needed.
sed '1cimport Mathlib' "$prev"/lean/Arithmetic233.lean > Arithmetic233.lean
{
  echo 'import Mathlib'
  echo 'namespace OMA.R_oeis_a233542_R3'
  sed -n '/^theorem square_defect /,/^$/p' "$prev"/reductions/oeis-a233542.R3.lean
  echo 'end OMA.R_oeis_a233542_R3'
} > OMAReductions/R_oeis_a233542_R3.lean
cp "$src"/*.lean .
compile_module() {
  echo "Checking $1"
  "$compiler" -j1 -s 65536 -o "$1.olean" "$1.lean"
}
check_group() {
  local -a pids=()
  local name pid
  local rc=0
  for name in "$@";do
    compile_module "$name" &
    pids+=("$!")
  done
  for pid in "${pids[@]}";do wait "$pid" || rc=1;done
  return "$rc"
}
"$compiler" --version
check_group Arithmetic233 OMAReductions/R_oeis_a233542_R3
compile_module Powers233
check_group Clean233 Gap233
check_group Cover233 Level233 Protected233
compile_module Pair233
compile_module Discriminant233
echo 'All proof modules checked.'
