# A degree deficit forced by a specific 24-vertex neighborhood

**Theorem.** Let a graph on 43 vertices contain neither a five-clique nor an independent five-set. Suppose a vertex v has the graph H on line 259331 of McKay's complete order-24 (4,5) catalog as its neighborhood, with indexing starting at one. Every neighbor of v has degree at most 23. Across the 24 neighbors, the sum of 23 minus their host degrees is at least **five**. Thus their total deficit from 24 is at least **29**. If exactly one of these neighbors has degree below 23, it has host degree 18 and internal degree 10 in H. The same result applies with the colors reversed. [McKay's catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The 2018 gluing argument implies the degree-23 upper bound for these neighbors. The graph H has eight vertices of degree 10 and sixteen of degree 11. A neighbor with host degree 24 would give adjacent full-degree roots with at most 11 common neighbors, a case the published gluing calculation and its extension test exhaust. This argument applies at order 43 because the two-root union has order at most 42. [Angeltveit and McKay, Sections 2 and 6](https://arxiv.org/pdf/1703.08768)

For an outside vertex y, put S(y) equal to the vertices of H nonadjacent to y. There are 18 such columns. An eligible S contains no independent four-set. Give each vertex h of H weight 1000 if its internal degree is 10, and 739 if its internal degree is 11. Give a red triangle a weight according to the number of its internal-degree-11 vertices.

| Number in triangle | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Triangle weight | 0 | 190 | 153 | 65 |

For a set S let its cost be the sum of its vertex weights and the weights of all red triangles in its complement inside H. Exhausting the 16,777,216 subsets of H gives **1,599,663** eligible sets, with minimum cost **11,084**. The triangle weights in H sum to **21,440**. A red triangle can be contained in at most three exterior red neighborhoods since its common neighbors are independent, can number at most four, and already include v. Thus the total triangle contribution, over all columns, is at most three times 21,440.

A vertex h of H occurs in exactly 19 + d_H(h) − d(h) of the sets S(y). When all neighbors have degree 23, the vertex contribution would be Σ_h w(h)(d_H(h)−4) = **130,768**. Subtracting this baseline and the entire triangle budget from the column minimum gives

$$
\sum_{h\in H} w(h)(23-d(h))\ \geq\ 18\cdot11084-3\cdot21440-130768=4424 .
$$

The summands have nonnegative deficits by the 2018 gluing restriction. No weight exceeds 1000, so at least five units of deficit are required. If just one host degree is below 23, it cannot be below 18, and five units at weight 739 would be insufficient. This proves the final assertion.

The earlier uniform triangle and vertex prices stored for this same H permit degree 23 at every neighbor. The gluing rule excludes degree 24 but also permits this assignment by itself. The displayed inequality rules it out. A search of the 2018 gluing calculation, the subsequent order-46 computation, recent endpoint and switching papers, and the preprints on the degree-24 class located no earlier statement of this five-unit restriction. Priority remains subject to independent review. [Order-46 computation](https://arxiv.org/html/2409.15709v2) · [Degree-24 preprint](https://rstation.ai/problems/ramsey_5_5/papers/33)

## Reproduction

The alternate integer checker constructs the graph from its original graph6 line, computes independence numbers by deleting one vertex, and counts weighted triangles by splitting edges into the three possible degree pairs. The price discovery implementation used a column-generation LP and a subset summation transform. The proof uses only the integral weights in the table and the exhaustive integer calculation. Lean verifies the abstract double count and the conversion from the weighted gap to five units. The catalog entry and the exhaustive graph calculation are outside the Lean kernel. [Independent checker](weighted_check.cpp) · [Lean proof](WeightedDeficit.lean) · [Common-neighbor lemma](CommonTriangle.lean)

```sh
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6
echo '83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0  r45_24.g6' | sha256sum -c -
c++ -O3 -std=c++20 weighted_check.cpp -o weighted_check
echo 259331 > graph-id.txt
./weighted_check r45_24.g6 graph-id.txt
```

Expected output gives the line index, edge count, number of high-degree vertices, minimum, triangle-weight sum, baseline vertex budget, margin and eligible-subset count.

```text
259331 128 16 11084 21440 130768 4424 1599663
```
