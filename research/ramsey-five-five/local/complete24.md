# The aggregate triangle and degree relaxation for every dense neighborhood

For a degree-24 vertex in a possible order-43 Ramsey graph, let H be its red neighborhood. For each exterior vertex y, define S as the vertices of H nonadjacent to y. Each S is free of independent four-sets. At size k define m(k) to be the least number of triangles in H−S among all such sets, taking the size as unavailable if there is no such set. Each triangle is counted in at most three exterior red neighborhoods. This gives an integer problem with 18 columns, counts n(k) summing to 18, and Σ n(k)m(k) ≤ 3t(H).

Minimize Σ k n(k) over these integer counts. If the optimum is M, double counting incidences in the 18 columns gives a local degree deficit Σ_{h∈H}(24−d(h)) ≥ M + 120 − 2e(H). The value is exact for this particular aggregate relaxation. It can underestimate the true deficit because it permits repetitions of size-optimal columns without imposing their simultaneous vertex frequencies or their mutual compatibility.

The table contains every size minimum and the resulting optimum for all **1,027** catalog entries with at least 128 edges. The producer found triangle and independence counts by vertex deletion and minimized triangle cost at fixed total column size. An independent checker recomputed all size minima with subset transforms, then minimized total size at each available triangle budget. It matched every table entry. [Complete profile table](size-profile.tsv) · [Producer](size_profile.cpp) · [Independent verifier](check_size_profile.cpp) · [Verification output](size-verified.txt)

| Catalog line | Edges in H | Minimum deficit from 24 |
| ---: | ---: | ---: |
| 161943 | 128 | 28 |
| 214411 | 130 | 26 |
| 214503 | 130 | 26 |
| 326186 | 132 | 30 |

For these four types the size constraint alone is stronger than the 24 deficit units implied by the conditional edgelessness of the degree-24 class. The lower bounds in the table use only the one-root argument and the named neighborhood. A fifth type requires vertex- and triangle-specific weights to obtain 29. The exact minimum host deficit for these types remains unknown. [Weighted theorem](weighted-result.md)

```sh
c++ -O3 -std=c++20 size_profile.cpp -o size_profile
./size_profile r45_24.g6 > regenerated-profile.tsv
c++ -O3 -std=c++20 check_size_profile.cpp -o check_size_profile
./check_size_profile r45_24.g6 regenerated-profile.tsv
cmp regenerated-profile.tsv size-profile.tsv
```
