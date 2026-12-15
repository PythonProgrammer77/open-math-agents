# Counting lower triangular arrays with at most one unequal neighbor

R. H. Hardin counted colorings of the lower triangle of a square. Each cell has at most one horizontally or vertically adjacent cell of a different color. New color labels appear in increasing order in a row-major scan. Hardin proposed an order-nine recurrence for four colors, and Colin Barker gave the corresponding empirical generating function. Both hold. There is an explicit rational generating function for every finite palette. [Four-color conjectures](https://oeis.org/A194773) · [General table](https://oeis.org/A194778)

Write $L+1$ for the side length and $K+1$ for the number of available colors. Let $H_K(L)$ be the canonical count. For the table entry $T(n,k)$ take $K=k$ and $L=n+2k-3$. The four-color column $a(n)$ starts at $n=1$ and uses $L=n+3$.

## Cut positions

The edges joining unequal colors form a matching. In every complete two-by-two square, one such edge forces an unequal edge on the opposite side. The other two edges have equal endpoints. Consequently, a change between rows propagates across their entire common width. A change between columns propagates down their entire common height.

Number the $L$ possible cut positions from zero. Let $i$ denote the boundary between rows $i$ and $i+1$, and $j$ the boundary between columns $j$ and $j+1$. Two row cuts cannot be consecutive, and the same holds for column cuts. A row cut and a column cut require $i<j$. If $j\le i$, cell $(i+1,j)$ has two unequal neighbors. These conditions also suffice. The row cuts divide the upper part into horizontal bands. The column cuts divide the lower part into vertical bands. The bottom of the last horizontal band and the left of the first vertical band share a central region. The monochromatic regions, in their order along the diagonal, thus form a path. Consecutive regions receive different colors.

The project's three-color proof already gives this geometry and the two weighted counting recurrences at weight two. The Lean source credits the adapted declarations and extends them to arbitrary palette size. Its proof of the row-major correspondence orders the blocks by the first index of each block. [CydeWeys’s three-color contribution](https://github.com/lefttosolve2/open-math-agents/pull/60529) · [Earlier contribution by pmaster](https://github.com/lefttosolve2/open-math-agents/pull/53583)

For $t$ choices at each change, let $F_L(t)$ count the resulting weighted cut patterns. The all-blank pattern contributes one. For $s\ge1$ cuts there are two possibilities with just one orientation. Each has at least one blank between cuts. When both orientations occur, there are $s-1$ places for the change of orientation. On either side of that change the same gap condition holds, and the change itself requires no blank. Thus the coefficient of $t^s$ is
$$2\binom{L-s+1}{s}+(s-1)\binom{L-s+2}{s},$$
with a binomial coefficient taken as zero when the positions do not fit. Summing over $L$ and $s$ gives
$$F(t,x)=\sum_{L\ge0}F_L(t)x^L=\frac{(1-x)(1+tx)^2}{(1-x-tx^2)^2}.$$
Indeed, for each $s\ge1$, the two contributions to the series in $L$ are $2x^{2s-1}/(1-x)^{s+1}$ and $(s-1)x^{2s-2}/(1-x)^{s+1}$. For $t=0$ the result is $1/(1-x)$.

## A finite palette

Fix the apex color as zero. The symmetric group on the remaining $K$ colors acts by relabeling. Each orbit contains exactly one row-major canonical array. If a permutation fixes $j$ of those colors, then, at each cut, a fixed coloring has exactly $j$ choices different from the preceding region. A permutation with exactly $j$ fixed colors occurs in $\binom Kj D_{K-j}$ ways, where $D_m$ is the number of derangements on $m$ letters. Burnside's lemma gives
$$\sum_{L\ge0}H_K(L)x^L =
  \frac{1}{K!}\sum_{j=0}^K \binom Kj D_{K-j}F(j,x).$$

There is an equivalent finite-difference formula. Let $R_L(q)$ count the labeled arrays with $q$ available colors. We have $R_L(0)=0$ and $R_L(q)=qF_L(q-1)$ for $q\ge1$. A partition with $r$ color classes has $(q)_r=r!\binom qr$ labelings. Taking $r$ forward differences at zero selects precisely those partitions with $r$ classes, multiplied by $r!$. Therefore $H_K(L)=\sum_{r=0}^{K+1}\Delta^r R_L(0)/r!$. Lean proves this version, including the bijection between partitions and canonical arrays.

The displayed rational function also gives the minimum order of an eventual homogeneous constant-coefficient recurrence. For $K\ge2$ its denominator in lowest terms is
$$(1-x)\prod_{\substack{1\le j\le K\\j\ne K-1}}(1-x-jx^2)^2.$$
Indeed, $D_0=1$, $D_1=0$, and a cycle of length $m$ gives $D_m>0$ for $m\ge2$. Distinct quadratics in the product differ by a nonzero multiple of $x^2$ and have constant coefficient one. The numerator of $F(j,x)$ has roots $1$ and $-1/j$, at which its quadratic denominator factor takes the values $-j$ and $1$. Each denominator factor is consequently present in just one nonzero summand and survives addition. The minimum order is $4K-3$ for $K\ge2$. For $K=0,1$ the orders are one and four. Deleting an initial segment preserves these orders because each denominator has constant coefficient one. This last minimality argument is a written corollary. The two-color column is also recorded as a double-staircase count. [OEIS A055244](https://oeis.org/A055244)

## The four-color conjectures

At $K=3$, Burnside gives $6H_3(L)=F_L(3)+3F_L(1)+2$. The four initial slot counts are $1,3,7,17$. Removing them and shifting to $a(1)=43$ gives
$$\sum_{n\ge1}a(n)x^n=
\frac{x(43-110x-174x^2+486x^3+303x^4-706x^5-310x^6+318x^7+153x^8)}
{(1-x)(1-x-x^2)^2(1-x-3x^2)^2}.$$
For $n\ge10$ the recurrence coefficients from $a(n-1)$ through $a(n-9)$ are $5,-2,-22,21,35,-34,-26,15,9$. With $a(0)=0$, the residual at $n=9$ is $153$. The structural proof verifies the full source claims without enumerating arrays. [A194773](https://oeis.org/A194773)

## Lean verification

The standalone module uses Mathlib. In the namespace `TriangleArrays`, `raw_seams` and `pair_series` identify the geometric count and its generating function for arbitrary palettes. `canonical_count` verifies the actual row-major convention, and `full_palette` gives the all-palette finite-difference formula. `four_color_conjectures` proves the empirical series and recurrence, and `recurrence` gives its boundary discrepancy. Run the following from the project root with the pinned formal-conjectures checkout and Mathlib cache. [Project verification guide](../../VERIFY.md)

```bash
set -eu
repo_dir=$(pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
cp research/oeis-a194778/ArrayCount.lean "$build_dir/ArrayCount.lean"
export ELAN_TOOLCHAIN=$(cat "$fc_dir/lean-toolchain")
mathlib_path=$(cd "$fc_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
cd "$build_dir"
lean -j1 -o ArrayCount.olean ArrayCount.lean
leanchecker --verbose ArrayCount
printf '%s\n' 'import ArrayCount' > Audit.lean
for decl in raw_seams singleCount_add_two pairCount_add_two raw_partition_sum forget_bijective canonical_count difference_counts full_palette raw_zero single_series pair_series six_count four_gf recurrence four_color_conjectures; do
  printf '#print axioms TriangleArrays.%s\n' "$decl" >> Audit.lean
done
lean -j1 Audit.lean
```
