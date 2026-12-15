# Permutations containing a direct sum of descending pairs

Let $a(n)$ count the permutations of length $2n+3$ containing $21\oplus\cdots\oplus21$ with $n$ pairs. Each containing permutation contributes one, regardless of the number of occurrences. Write $H(m)$ for the number of permutations of length $m$ with an increasing subsequence of length $m-3$. Then

$$a(n)=H(2n+3)-\max(n-2,0).$$

This gives $a(0)=6$, $a(1)=119$, and, for every $n\ge2$,

$$3a(n)=32n^6+96n^5+80n^4+16n^3+38n^2+59n+39.$$

Shar established eventual polynomiality and proposed this polynomial with this starting index. The identity proves both his proposal and Barker’s generating function. Among the indices $n>6$ in Barker’s stated recurrence, the sole exception is $n=8$. The earlier disproofs of the registered conjunction found the discrepancy in the coefficient of degree eight. [OEIS A271648](https://oeis.org/A271648) · [Shar’s thesis, chapter 4, §4.2.4](https://sites.math.rutgers.edu/~zeilberg/Theses/NathanielSharThesis.pdf) · [Earlier disproof](https://github.com/lefttosolve2/open-math-agents/pull/35512)

## Changing a single pair

Consider $A\oplus12\oplus B$ and $A\oplus21\oplus B$, where $A,B$ have lengths $p,q$. Put dots at the positions and values of a permutation of length $p+q+5$. A cell is eligible if some occurrence of $A$ lies strictly southwest of it and some occurrence of $B$ lies strictly northeast of it. An empty pattern always has a witness. The dots outside eligible cells form the exterior.

The exterior determines the eligible cells. If a southwest witness contains a dot with its own southwest witness, replace the whole witness by that earlier occurrence. Its rightmost position decreases. At termination every witness dot lacks its own southwest witness and therefore lies in the exterior. The northeast argument follows by reversing positions and values. On refilling the missing rows and columns with dots in eligible cells, these exterior witnesses persist. Any new witness using a refilled dot can be replaced by that dot’s exterior witness on the same side. Thus all allowed refills have exactly the original exterior. This is the skew-board coloring used for pattern avoidance. [Bóna’s coloring for 1324](https://fpsac-archive.github.io/FPSAC96/ARTICLES/06Bona.pdf)

Number free columns from left to right and free rows from top to bottom. Allowed row numbers in each column form an interval whose two endpoints weakly increase with the column. Removing an inversion of row numbers gives another allowed matching, so the diagonal matching is allowed. It is the unique matching avoiding an increasing middle pair. For a descending middle pair the row numbers increase from left to right, and the two other rectangle corners must also be allowed. These corners supply the common southwest and northeast witnesses. Swapping the dots then increases the inversion number. The matchings avoiding a descending middle pair are precisely those on which no such swap is possible.

With only the upper row bound active, a terminal matching must use the largest available row below that bound at each successive column. A later larger row would allow a swap. With only the lower bound active the reverse greedy argument applies. Both cases give one terminal matching.

If both bounds restrict the board, the bottom-left corner lacks a southwest witness. The first-column dot and the bottom-row dot have two different southwest witnesses. Their union contains at least $p+1$ exterior dots having a northeast witness and lacking a southwest one. The blocked top-right corner similarly needs at least $q+1$ exterior dots of the opposite kind. This leaves at most three free dots. For one or two free dots there is a unique terminal matching. For three free dots, forbidding the two far corners permits only the diagonal and its two adjacent exchanges. There are two terminal matchings precisely when both exchanges fit. The exceptional three-by-three board therefore consists of the diagonal and its four immediately neighboring cells. Each exterior of this type removes exactly one containing permutation when $12$ changes to $21$.

## The exceptional exterior

Use zero-based coordinates. Take the diagonal matching of an exceptional board. Its free columns must be $p,p+2,p+4$. The first needs $p$ earlier positions, the last needs $q$ later positions, and each intervening gap must contain an exterior position. For example, the southwest witness at the middle column below the bottom free row must use a position between the first and middle columns, since the bottom-left corner is blocked. Reversing both axes gives the other gap. All $p+q+5$ positions are now accounted for. Interchanging positions and values gives the same three free values, in decreasing order.

The first $p$ columns form an occurrence of $A$. A second southwest witness uses the $p$ smallest values and ends in column $p+1$, whose value must be the last value of $A$. The first $p$ values used in position order are therefore the $p$ smallest values with this last value replaced by $p+1$, arranged in the order of $A$. Dually column $p+3$ has value $p+5+B(0)$, and the final $q$ columns have the order of $B$ on the $q$ largest values with that value replaced by $p+3$. Together with the three diagonal dots this specifies the entire permutation. There is at most one exceptional exterior. An empty prefix or suffix prevents one boundary from restricting the board.

Starting with the increasing pattern, reverse the pairs from left to right. At an interior step the prefix consists of $t\ge1$ descending pairs, $p=2t$, and the suffix is increasing of positive length $q$. The unique exceptional permutation exists. Keep the first $t-1$ reversed pairs and the final $q-1$ increasing entries. Between them put the eight values

$$3,1,6,0,4,7,2,5,$$

each increased by $p-2$. The values $6,4,2$ in this block are the three free dots. The first $p$ positions and the $p$ smallest values give the two left witnesses. The last $q$ positions and the $q$ largest values give the two right witnesses. Only $p-1$ dots lie southwest of the forbidden bottom-left corner and only $q-1$ lie northeast of the forbidden top-right corner. This realizes the exception at every interior reversal. The two endpoint reversals preserve the count. Summing the losses gives the asserted formula for $a(n)$.

## Evaluating the monotone count

By the Robinson–Schensted correspondence, $H(m)$ is the sum of squared tableau dimensions for shapes with at least $m-3$ boxes in the first row. For $m\ge7$, the tails below that row are the empty partition and the partitions of $1,2,3$. The hook-length formula gives the following dimensions. [Schensted in Lean](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean) · [Hook-length formula in Lean](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean)

| Tail | Dimension |
| --- | --- |
| $\varnothing$ | $1$ |
| $(1)$ | $m-1$ |
| $(2)$ | $m(m-3)/2$ |
| $(1,1)$ | $(m-1)(m-2)/2$ |
| $(3)$ | $m(m-1)(m-5)/6$ |
| $(2,1)$ | $m(m-2)(m-4)/3$ |
| $(1,1,1)$ | $(m-1)(m-2)(m-3)/6$ |

To check the table, let $L$ be the first-row length and $c_j$ the number of tail rows extending to column $j$, starting at zero. The hook product equals the tail hook product times $(L+c_0)(L-1+c_1)(L-2+c_2)(L-3)!$. Divide $m!$ by this product. Squaring the seven dimensions at $m=2n+3$, adding them, and subtracting $n-2$ gives Shar’s sextic. At $n=0$ every permutation contains the empty pattern. At $n=1$ only the increasing permutation avoids $21$.

Multiplying the ordinary generating series by $(1-x)^7$ takes seventh differences. The sextic gives zero from degree nine onward. The two initial values and the polynomial give

$$
\sum_{n\ge0}a(n)x^n =
\frac{6+77x+1572x^2+4378x^3+1531x^4+137x^5-22x^6+x^8}{(1-x)^7}.
$$

## Lean verification

The standalone module proves the comparison on the project’s own permutation count. Its declarations include `zero_or_one_switch`, `exceptional_exists`, `source_gap`, `initial_zero` and `initial_one` in namespace `LayerSwitch`. The arithmetic theorems `sextic_of_monotone`, `recurrence_range_of` and `series_of` state their classical counting input explicitly. The displayed hook calculation supplies that input. A separate local Lean verification instantiates it using the two pinned classical theorems above.

Run from this repository with the project’s formal-conjectures checkout and Mathlib cache installed.

```bash
set -eu
repo_dir=$(pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
mkdir -p "$build_dir/OMAStatements"
git show HEAD:statements/oeis-a271648.lean > "$build_dir/OMAStatements/S_oeis_a271648.lean"
cp research/oeis-a271648/LayerSwitch.lean "$build_dir/"
export ELAN_TOOLCHAIN=$(cat "$fc_dir/lean-toolchain")
mathlib_path=$(cd "$fc_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
cd "$build_dir"
lean -o OMAStatements/S_oeis_a271648.olean OMAStatements/S_oeis_a271648.lean
lean -o LayerSwitch.olean LayerSwitch.lean
leanchecker --verbose LayerSwitch
printf '%s\n' 'import LayerSwitch' > Audit.lean
for name in zero_or_one_switch exceptional_exists source_gap initial_zero initial_one sextic_of_monotone recurrence_range_of series_of; do
  printf '#print axioms LayerSwitch.%s\n' "$name" >> Audit.lean
done
lean Audit.lean
```
