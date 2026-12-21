#!/usr/bin/env bash
# Arguments are a cached formal-conjectures checkout and the earlier A233542 supplement.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="${1:-${OMA_FC:-}}"
old="${2:-$src/../../A233542}"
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
mkdir OMAStatements OMAReductions
cp "$old"/lean/OMAStatements/S_oeis_a233542.lean OMAStatements/
cp "$old"/reductions/oeis-a233542.R2.lean OMAReductions/R_oeis_a233542_R2.lean
cp "$src"/../reductions/oeis-a233542.R3.lean OMAReductions/R_oeis_a233542_R3.lean
cp "$old"/lean/{Entries,Trial,CertTest,Sound,Checks{0..5},Verified}.lean .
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
compile_module OMAStatements/S_oeis_a233542
check_group Entries Trial Arithmetic233 OMAReductions/R_oeis_a233542_R3 OMAReductions/R_oeis_a233542_R2
check_group CertTest Variable233 Family233 Trace233
check_group Checks0 Checks1 Checks2 Sound Choices233
check_group Checks3 Checks4 Checks5 Explicit233
check_group Verified Table233
check_group Conclusion233 Many233 Equivalent233
echo 'All proof modules checked.'
