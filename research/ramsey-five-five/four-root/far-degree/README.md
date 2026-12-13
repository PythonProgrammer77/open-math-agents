# At most two vertices have red degree 19 or 23

In a red-blue coloring of the complete graph on 43 vertices with no monochromatic five-clique, assume no monochromatic four-clique contains two adjacent edges whose own-color codegrees are at least ten. Then **at most two vertices have red degree 19 or 23**. The exceptional set in the computation consists of every vertex whose red degree differs from 21. The count of two in the theorem refers only to its degree-19 and degree-23 members.

The inputs from the preceding local results are as follows. All red degrees lie between 19 and 23. The respective maxima for the number of own-color triangles at a vertex of own degree 19 through 23 are 90, 96, 100, 105 and 110. At an own-degree-19 or own-degree-20 vertex attaining its maximum, four heavy neighbors have total own-color ambient degree at least 86. The heavy neighbors of any vertex are pairwise joined in the opposite color, so there are at most four. The proofs of the degree-sum input come from the complete order-19 extremal layer and the certified order-20 link constraints. [Order 19](../noadj-endpoint19/README.md) · [Order 20](../noadj-low-equality/degree-sums.md)

Write \(b=n_{19}+n_{23}\). Goodman's identity gives total deficit \(L=(n_{21}-11b)/2\) from the two-color site maxima. Thus \(b\le3\). Suppose \(b=3\) and choose the color orientation with at most 451 red edges. There are 40 degree lists. Consider all 80 choices of the red deficit from zero through \(L\), with the complementary amount in blue. The verification uses every choice, including choices that fail the separate triangle congruences.

Let \(X\) be the vertices of degree other than 21, and set \(w_i=d_i-21\) on \(X\). If \(u\in X\) has red and blue deficits \(r_u,b_u\), its required weighted red-neighbor sum in the graph on \(X\) is
\[
\sum_{v\in X,\ uv\text{ red}} w_v
=M(d_u)+M(42-d_u)-r_u-b_u-\binom{42-d_u}{2}+m-21d_u.
\]
Here \(m\) is the number of red edges. This follows from the local identity \(t_R(u)+t_B(u)=\binom{42-d_u}{2}-m+\sum_{v\in N_R(u)}d_v\). It eliminates all ordinary vertices from the signed degree equations for the exceptional graph.

Distribute up to each color's available deficits over \(X\). Any unused deficits can be carried by the ordinary vertices. Within an equal-degree class choose one sorted order of the pairs of colored deficits. The graph on \(X\) has 4, 6, 8 or 10 vertices, and its edges are determined by a finite search subject to the displayed equations.

At a maximizing degree-19 or degree-20 root, the four heavy neighbors must supply two units above the baseline degree 21. In particular the root has one heavy neighbor of own degree 23, or has two heavy neighbors of own degree 22. Both types of recipient are in \(X\). The second choice requires the two recipients to be joined in the opposite color. The roots assigned to any single recipient must also be pairwise joined in the opposite color and number at most four. Choose recipients for all maximizing low-degree roots in both colors of the same exceptional graph.

| Stage | Count |
| --- | ---: |
| Oriented degree lists | 40 |
| Red and blue deficit splits | 80 |
| Distributions of those deficits on the exceptional vertices | 904 |
| Labeled exceptional graphs meeting their signed equations | 16,300 |
| Such graphs avoiding both five-cliques | 14,964 |
| Every required root has a recipient choice, considered separately | 842 |
| Recipient choices consistent across all roots | **0** |

The counts of graphs include their prescribed degree classes, colored deficit markings and red deficit split. The standard-library Python checker selects the remaining vertex with the fewest possible adjacency rows and assigns a singleton or a pair of positive recipients. The independent C++ checker constructs rows in label order and tests reciprocal exceptional heavy-neighbor subsets. No previously generated histogram file, optimization solver or graph catalog is required for either finite count. [Python checker](verify.py) · [Independent C++ checker](check.cpp) · [All 80 counts](census.tsv)

```sh
python3 verify.py --compare census.tsv
c++ -O3 -std=c++17 check.cpp -o check
./check | sort > checked-cpp.tsv
sort census.tsv > expected.tsv
cmp checked-cpp.tsv expected.tsv
```

## Applying the receiver test with two far-degree vertices

Of the 290 degree histograms in the earlier combined integer-star and common-neighbor frontier, 66 have exactly two vertices of red degree 19 or 23. For each of those 66, the exceptional-core search uses all possible colored deficits obeying the separate triangle congruences. One case is excluded. The histogram is
\[
(n_{19},n_{20},n_{21},n_{22},n_{23})=(0,14,24,3,2).
\]
The other 65 have explicit exceptional graphs satisfying their signed degree equations, both colors' receiver requirements, and all five-clique tests within the exceptional set. The ordinary vertices have not been attached in these witnesses. [Input histograms](b2-inputs.tsv) · [All 65 witnesses](b2-models.json) · [Exact replay](b2-verification.txt)

In the excluded case the total deficit is one, all in red. At least thirteen red-degree-20 vertices need witnesses. The two degree-23 recipients can cover at most eight. At least five roots must therefore receive pairs from the three degree-22 vertices. If the blue graph on these three recipients omits an edge, all permissible blue pairs share one vertex, which can receive at most four assignments. Thus the three degree-22 vertices form a blue triangle. The SAT proof exhausts all exceptional graphs, including this forced triangle.

The encoding uses one variable per exceptional edge, two unary deficit counts per vertex, and directed receiver choices from maximizing roots. Equal-degree labels may be ordered by their adjacency lists outside the pair. A lexicographically least upper-triangle bit string under permutations of an equal-degree class satisfies this ordering because comparison with an adjacent label swap first sees an incident edge to an outside vertex. The encoding imposes the weighted red-neighbor sum at each exceptional vertex, ensures enough ordinary vertices to accommodate its remaining red degree, and forbids both colors' five-cliques on the exceptional set. The independent verifier reads the 65 colored witnesses directly and reconstructs the 8,445-variable, 55,105-clause formula for the sole negative record. [Encoding](receiver_sat.py) · [Portable checker](verify_b2.py) · [Compressed DRAT proof](b2-exclusion.drat.gz)

```sh
python3 verify_b2.py --checker /path/to/drat-trim --frontier /path/to/intersection.tsv
```
