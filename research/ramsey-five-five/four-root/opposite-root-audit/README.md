# Independent audit of opposite-root populations

Both frame tables reproduce byte for byte. In the stronger count, 1,427,874 population orbits pass all joint tests across 7,950 frames. The 1,735,546 initial population orbits occupy 8,126 frames. The supplied set of 8,142 canonical frames includes 16 frames with no admissible degree assignment.

| Stage | 343 canonical histograms | 321 canonical histograms and marked local maxima |
|---|---:|---:|
| Nonnegative populations | 1,735,546 | 1,735,546 |
| Fit a degree histogram | 1,697,845 | 1,635,224 |
| Pass the joint tests | 1,482,245 | 1,427,874 |
| Pass for the 451-edge root color at $S=1$ | 15,420 | 14,456 |
| Pass for the 452-edge root color at $S=1$ | 7,175 | 3,655 |

The last two entries count support in the stated color orientation. Under the original tests 3,023 tables pass both orientations and 19,572 pass at least one. Under the stronger tests 2,053 pass both and 16,058 pass at least one. The comparison tests are necessary conditions on an actual graph. In particular, each root-subset interval optimizes the exterior degrees separately, and the support count permits different assignments in different intervals.

## The frame and its symmetries

Fix a monochromatic four-clique and call its color red. Its heavy edges form a perfect matching and one has same-color codegree at least twelve. Write $d_i$ for its four ambient root degrees, $c_{ij}$ for its edge codegrees and $t_i$ for the number of common red neighbors of the triple omitting root $i$. The other 39 vertices are partitioned by the subset of roots to which they are red-adjacent. The four-contact cell is empty. The triple cell omitting $i$ has size $t_i-1$, and the pair cell $ij$ has size $c_{ij}-t_k-t_l$ for the two opposite roots $k,l$. Subtracting all multi-contact cells through $i$ from $d_i-3$ gives its singleton cell. Subtracting the fourteen nonempty-mask cells from 39 gives the empty-mask cell. For an edge $ij$, the $d_i-1-c_{ij}$ red neighbors of $i$ that are blue neighbors of $j$ form a $(4,4)$ graph, hence $d_i\le c_{ij}+18$.

An independent enumeration first fixes the unique heavy matching as 01 and 23. The small $(3,5)$ catalogs give the possible degrees of the endpoints of every marked edge in a common-neighbor graph. Sort the two endpoints in each matched pair and exchange the pairs to sort their triangle labels. After requiring all pair cells nonnegative and a feasible assignment in the original degree range 18 through 24, 17,200 labeled tuples remain. Sorting the labels under all four-root permutations recovers the exact set of 8,142 input frames.

For fixed $t,c$, a root permutation acts within its frame exactly when it preserves every pair and triple intersection count. Across the input, 7,132 stabilizers have order one, 910 have order two, 92 have order four and eight have order eight. The population cells are determined by $t,c,d$, so quotienting the four degrees by this group quotients all population tables. Recoloring makes the marked clique red and requires considering both orientations of each global histogram. For an independent Burnside check, a degree vector fixed by a permutation is constant on each cycle. The singleton bounds give an interval per cycle, and the zero-cell bound requires $\sum d_i\le43+\sum c_{ij}-\sum t_i$. The resulting orbit count agrees on every input frame. [Burnside and catalog audit](check_frames.py)

## Triangle and receiver cuts

Write $M(19),\ldots,M(23)=(90,96,100,105,110)$. Each red root neighborhood has at most four independent high vertices. Three of its vertices are the other marked roots, exactly one of which is high. Thus the red triangle count is at most half of $9(d_i-3)+12+\sum_{j\ne i}c_{ij}$, rounded down. The twelve allows three additional high vertices to exceed nine by four each. Cap this value by $M(d_i)$. At degree 19, a maximum requires that the three pairs consisting of each marked degree and the opposite local edge's common-neighbor count occur in one of the 201 maximum root graphs. Those local counts are the $t_j$ belonging to the omitted marked vertex $j$. Counting every triangle in the catalog gives 21,847 triangles and 82 distinct triples of marked pairs. At degree 21, the nine certified maximum sequences permit 39 submultisets of three degrees. An impossible maximum increases the required red deficit by one. Both marked lists and all 321 degree histograms with their exact residual deficits were checked independently. [Input audit](check_inputs.py)

At a red root of degree 19 or 20 reaching its maximum, four high neighbors have ambient red degree sum at least 86. Exactly one is its marked mate. Its three exterior high neighbors must have red contact to the root and blue contact to the mate, because heavy neighbors of a vertex form an independent set. Distinct roots of the red clique cannot share an exterior high neighbor, for the same reason applied at that neighbor. Thus every subset $A$ of maximizing roots needs at least $3|A|$ eligible exterior vertices in its union of cells. Its mates' ambient degrees plus the sum of the largest $3|A|$ exterior degrees must reach $86|A|$. Each low-degree root prevented from reaching its maximum costs one additional red triangle deficit. The algorithm tests all subsets and compares the resulting required total with the largest admitted red deficit.

For an ambient histogram with $m$ red edges, let $D_i$ be the combined deficit of both colors at marked root $i$. Counting red edges outside its red neighborhood gives

```
D_i = M(d_i) + M(42−d_i) − choose(42−d_i,2) + m
      − sum of ambient red degrees of its red neighbors.
```

For any subset of roots $A$, an exterior ambient degree has coefficient equal to its number of red contacts to $A$. Let $n_j$ be the number of exterior vertices with coefficient at least $j$. There are at most three positive levels. If $B_k$ is the sum of intersection sizes over all $k$-subsets of $A$, then $n_1=B_1-B_2+B_3$, $n_2=B_2-2B_3$ and $n_3=B_3$. The maximum weighted exterior sum is the sum of the $n_1$ largest ambient degrees, plus the sum of the $n_2$ largest, plus the sum of the $n_3$ largest. The minimum uses the three corresponding sums of the smallest degrees. This follows by aligning sorted ambient degrees with sorted coefficients. The implied interval for the combined deficits of $A$ must intersect its red-deficit lower bound and the total deficit minus the requirements outside $A$. The independent implementation uses these three prefix sums. [Population recount](recount.cpp)

At $S=1$, the exceptional vertex has degree 20 or 22 in the root color. At its degree-20 side the necessary receiver sum 86 excludes the 96-edge maximum, since all 42 potential neighbors have degree 21. Its two neighborhoods therefore have exactly 95 and 105 edges. On the 451-edge side, a degree-21 vertex adjacent to the exceptional vertex requires at least 99 red triangles and a nonneighbor requires 100. The two conditions exchange at 452 edges. The recount tries each possible location of the exceptional vertex, either a marked vertex of its degree or one populated exterior cell, and checks all four roots together.

## Reproduction

Run the following commands with the paths to the four-root input directory, the irregular-root directory, and the complete small graph6 catalogs. The independent recount takes the original input tables directly. Its two output tables can be compared to the published per-frame results.

```sh
c++ -O3 -std=c++20 recount.cpp -o recount
./recount "$FOUR/matching-frames.tsv" "$FOUR/receiver-survivors.tsv" base.tsv
./recount "$FOUR/matching-frames.tsv" "$FOUR/joint-histograms.tsv" strong.tsv "$FOUR/marked-local-maxima.tsv"
cmp base.tsv "$FOUR/joined-frames.tsv"
cmp strong.tsv "$FOUR/joined-tight-frames.tsv"
python3 check_frames.py "$FOUR" "$SMALL"
python3 check_inputs.py "$FOUR" "$IRREGULAR" "$SIGNATURES_TSV"
```

The SHA-256 hashes of the two independent outputs are `b505e8d9a399a651cb577fb3eacdd949b43db3b057c035015932ec95115249cd` and `086847b5d9ef9678217914055fc262472a37c628c3f92f44dd7ca5275fd6d538`.
