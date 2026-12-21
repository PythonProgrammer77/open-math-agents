#!/usr/bin/env bash
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
mathlib_project=${1:?pass the pinned FormalConjectures checkout}
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
cd "$mathlib_project"
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
for mod in SignedPlane TernaryStructure SignedTransport EnumeratorCertificate MacWilliamsMoments PlaneEnumerator MixedLift SigningRigidity SignedSecants MomentCertificate MinimumOrbits LineComplexity MinimumPlane NeutralPaths ProjectiveRays ArcClassCover KernelNeighborhoods ShiftPacking SubsetComplement OddSets; do
  lake env lean -DwarningAsError=true -R "$root" -o "$build_dir/$mod.olean" "$root/$mod.lean"
  lake env leanchecker -v "$mod"
done
