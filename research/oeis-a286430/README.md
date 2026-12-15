# Minimum water around a largest island

On a number square of side $n+1$, with $n\ge 4$, the largest island has area $(n-3)^2$. The least volume of water surrounding an island of that area is

$$
a(n)=\frac{k(k+1)}2=8n^2-30n+28,\qquad k=4(n-2).
$$

Every minimizing board has one of five spill heights, from $k+1$ through $k+5$, and every one occurs. Craig Knecht introduced the sequence and illustrated the geometry and the five spill heights on the order-five square. Colin Barker conjectured the quadratic, a generating function and a recurrence. Earlier project filings identified an inconsistent initial range for the recurrence. [OEIS A286430](https://oeis.org/A286430) · [Knecht’s spill diagram](https://oeis.org/A286430/a286430_2.png) · [Earlier refutation](https://github.com/lefttosolve2/open-math-agents/pull/166679) · [Independent coefficient obstruction](https://github.com/lefttosolve2/open-math-agents/pull/185994)

## The geometry of the minimum

Index both coordinates from 0 through $n$. Every island cell and its eight neighbors lie in the interior. Applying this to the two opposite diagonal neighbors puts the island inside the square $[2,n-2]^2$. The entire square can serve as land. Its surrounding water is then forced to be the one-cell ring just inside the boundary. This ring has $k$ cells and is connected by edge steps.

All $k$ water depths are distinct positive integers because the terrain heights are a permutation. Their sum is at least $1+\cdots+k$, with equality precisely for the depth set $\{1,\ldots,k\}$. To attain the bound, place the $k$ lowest heights in the ring, height $k+1$ on a noncorner boundary cell touching it, and the remaining heights on the other cells. The spill drains directly to the boundary. For $n\le3$ there is no room for an island and its surrounding water, giving the four initial zeros.

The third backward difference of the sequence vanishes from $n=7$ onward. Its only nonzero coefficients are 36, −30 and 10 at indices 4, 5 and 6. Thus

$$
(1-x)^3\sum_{n\ge0}a(n)x^n=2x^4(18-15x+5x^2).
$$

Among $n>2$, Barker’s homogeneous recurrence holds exactly for $n=3$ and $n\ge7$.

## All minimizing labelings

Write $N=$n+1$^2$. If the spill height is $H$, the ring contains the consecutive heights $H-k,\ldots,H-1$. All heights below that block must lie in corners. Indeed, the central land is dry and each noncorner boundary cell touches the water, so its height must be at least $H$. The spill itself is a noncorner boundary cell. Set $t=H-k-1$. There are four corners, hence $0\le t\le4$.

Conversely, choose any $t$ of the four corners for the heights $1,\ldots,t$, put the next $k$ heights in the ring and put the spill height $t+k+1$ on any noncorner boundary cell. Assign the remaining heights freely. Every such labeling satisfies the bank, connectivity, drainage and dryness conditions. The interval of ring labels recovers $t$ uniquely from a minimizing board, and the height permutation identifies its unique spill cell.

The number of minimizing labelings of the oriented square is

$$
(4n-4)\,k!\sum_{t=0}^4 (4)_t\,(N-k-t-1)!,
\qquad (4)_t=\frac{4!}{(4-t)!}.
$$

There are $4n-4$ spill sites, $k!$ orders of the ring labels and $(4)_t$ injections of the lowest labels into the corners. All remaining cells receive the higher labels in arbitrary order. If rotations and reflections are identified, divide the count by eight. Any symmetry fixing the labeling fixes every cell because the heights are distinct. The count concerns heights on the finite square.

## Lean verification

`IslandVolume.explicit_volume`, `series_formula` and `recurrence_iff` prove the three numerical statements with the corrected recurrence range. `landscape` gives the forced land and water sets. `optimal_spill_iff` and `optimal_labeling_iff` prove the range of spill heights and the necessary and sufficient conditions used in the counting argument. The factorial count and its symmetry quotient are written corollaries. The finite numbering device and power-series calculation template are credited in the source to weizj99. [Related result for the greatest island elevation](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a286429.lean)

From the project root, use the pinned formal-conjectures checkout with its Mathlib cache. The following builds the registered terrain definitions, compiles the proof, replays its module in the independent kernel checker and audits eleven named declarations. [Project verification guide](../../VERIFY.md)

```bash
set -eu
repo_dir=$(pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
mkdir -p "$build_dir/OMAStatements"
git show HEAD:statements/oeis-a286430.lean > "$build_dir/OMAStatements/S_oeis_a286430.lean"
cp research/oeis-a286430/IslandVolume.lean "$build_dir/IslandVolume.lean"
export ELAN_TOOLCHAIN=$(cat "$fc_dir/lean-toolchain")
mathlib_path=$(cd "$fc_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
cd "$build_dir"
lean -o OMAStatements/S_oeis_a286430.olean OMAStatements/S_oeis_a286430.lean
lean -o IslandVolume.olean IslandVolume.lean
leanchecker --verbose IslandVolume
printf '%s\n' 'import IslandVolume' > Audit.lean
for decl in landscape largest_area twice_minimum small explicit_volume recurrence_iff series_formula optimal_depths low_labels_on_corners optimal_spill_iff optimal_labeling_iff; do
  printf '#print axioms IslandVolume.%s\n' "$decl" >> Audit.lean
done
lean Audit.lean
```
