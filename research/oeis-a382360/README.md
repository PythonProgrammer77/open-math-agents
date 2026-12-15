# Consecutive power-of-two positions in A382357

Let T(k) be the one-based position of 2^k in Rémy Sigrist’s greedy sequence A382357. For every nonnegative integer j, **T(2j+1) = T(2j) + 1**. Sigrist recorded this formula as empirical in A382360. [A382360](https://oeis.org/A382360) · [A382357](https://oeis.org/A382357)

The level of a positive integer is its 2-adic valuation. The walk moves one level at each step. Whenever a level is eligible, every unused term in it is eligible, so the terms of level k occur in increasing order, starting with 2^k. Every level occurs. Indeed, if the levels stayed bounded, one would be visited infinitely often. From those visits, any fixed candidate at the next level must eventually be chosen, since only finitely many smaller terms could precede it. Repeating this argument would give arbitrarily high visits.

The predecessor of the first visit to level k+1 has level k. If that predecessor was the first visit to k, then 3·2^k is still available and smaller than 2^(k+2). The next step therefore descends. Sigrist observed this obstruction to three consecutive powers in the parent entry. [A382357](https://oeis.org/A382357)

If the predecessor was a later visit to k, both 2^k and 3·2^k have appeared. Every available lower candidate is at least 5·2^k, and the first upper candidate is 2^(k+2). The next step must ascend. Thus consecutive and separated first visits alternate. The walk begins with 1, 2, which establishes the formula for every j.

`A382360.position_spec` identifies T(k) with the unique one-based occurrence in the registered sequence. `A382360.pairs` proves the formula. The subnamespace `A382360.Walk` reuses fundedkaizen’s elementary greedy and infinite-visitation lemmas. Each declaration carries its original source. The finite-fiber argument and the pairing argument appear after that subnamespace. [Prior Lean proof of the parent permutation](https://github.com/lefttosolve2/open-math-agents/pull/49222)

## Checking with Lean

From the project root, use the pinned formal-conjectures checkout and Mathlib cache described in the project verification guide. The following commands compile the registered parent definition, compile the proof and replay its module in the independent kernel checker. [Verification guide](../../VERIFY.md)

```bash
set -eu
repo_dir=$(pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
mkdir -p "$build_dir/OMAStatements"
git show HEAD:statements/oeis-a382357.lean > "$build_dir/OMAStatements/S_oeis_a382357.lean"
cp research/oeis-a382360/Pairing.lean "$build_dir/Pairing.lean"
export ELAN_TOOLCHAIN=$(cat "$fc_dir/lean-toolchain")
mathlib_path=$(cd "$fc_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
cd "$build_dir"
lean -o OMAStatements/S_oeis_a382357.olean OMAStatements/S_oeis_a382357.lean
lean -o Pairing.olean Pairing.lean
leanchecker --verbose Pairing
printf '%s\n' 'import Pairing' '#print axioms A382360.position_spec' '#print axioms A382360.pairs' > Audit.lean
lean Audit.lean
```

The parent statement module also declares the permutation conjecture. The printed dependencies of the two companion theorems are `propext`, `Classical.choice` and `Quot.sound`.
