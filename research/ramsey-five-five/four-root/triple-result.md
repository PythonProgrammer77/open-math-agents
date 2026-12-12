# Joint compatibility of six links at a marked red four-clique

In a hypothetical regular order-43 Ramsey graph, the reciprocal averaging argument designates a monochromatic four-clique whose score is at least 3/67. Color this four-clique red. The six common red neighborhoods of its root pairs each induce a triangle-free graph with no independent set of five. The joint test below removes 98 of the 13,867 regular red-root population records passing the separate six-link test. The result concerns a four-clique selected to meet the score bound. It does not exclude a population at a different four-clique or rule out a regular graph.

| Red degree | Input records | Excluded marked populations | Verified projected witnesses |
| --- | ---: | ---: | ---: |
| 20 | 2,095 | 15 | 2,080 |
| 22 | 11,772 | 83 | 11,689 |

Every excluded population has an independently generated CNF and an externally verified DRAT refutation. For each remaining record, the independent verifier checks the six crossing matrices, their exact rational score and all blue five-sets on the triple-cell vertices. A projected witness meets these local conditions. It leaves the outstanding adjacencies in a full order-43 graph unspecified.

## Four triple cells

Fix red-clique roots 0, 1, 2, 3. Let t_i be the number of common red neighbors of the other three roots, including root i itself. The outer vertices red to all roots except i form a set T_i of size t_i−1. Every T_i is a blue clique, since a red edge inside T_i would complete a red five with the three common roots.

Write c_ij for the red codegree of roots i,j. Their common-red graph L_ij is a (3,5)-graph of order c_ij. Write k,l for the other two roots. In L_ij, k and l form a red edge. Its endpoints have respective degrees t_l,t_k. The neighbors of l other than k form T_k, and the neighbors of k other than l form T_l. Enumerating the complete McKay catalogs of orders 6 through 13 therefore gives the possible labeled cross-edge matrices on T_k by T_l and the possible red edge counts h_ij of L_ij. The other vertices in this link belong to the cell red to exactly i and j. [McKay’s Ramsey graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

For a fixed assignment of six crossing matrices, each link contributes (2c_ij−19)/h_ij to the score. Take the largest attainable contribution separately for each prescribed matrix. Every real coloring with the marked clique has score at most this sum. In the projected structure the six links can realize their chosen denominators together since their free edges are disjoint once the triple-cell labels are fixed. Every set of five triple-cell vertices must contain a red edge. No further red-five restriction is needed on this particular subsystem. A red clique uses at most one vertex from each T_i, and any root counted with those vertices cannot be one of their missing roots.

The first enumeration explicitly permutes the vertices of the two endpoint neighborhoods in every catalog link. It then searches the six matrix choices, marking precisely which five-sets contain a red edge. The independent verifier instead canonicalizes each bipartite matrix under row and column permutations, reads the source catalogs directly, and calculates contributions with exact fractions. For a rejected record it encodes the crossing-edge bits, the catalog's possible conditional scores, the blue-five restrictions and the score threshold into CNF. CaDiCaL produces the refutation and drat-trim checks it. The proof archive contains only the 98 verified negative cases.

## A six-vertex example

For the degree-22 input at data row 43, t=(1,2,3,4) and the six codegrees in 01,02,03,12,13,23 order are (11,11,9,10,9,8). The triple cells have sizes 0,1,2,3. Their eleven variable edges have 2,048 colorings. Exactly 1,484 respect the catalog links and 1,444 also avoid a blue five. Six reach the score cutoff when the blue-five restriction is ignored. All six contain a blue five. The best blue-five-free score is 10237/240240, strictly less than 3/67. The separate-link maximization gave 1873/40040, strictly above that threshold.

For the two degree-20 pilot populations the counts of labeled blue-five-free configurations satisfying the marked score condition are 585,295 and 987,990. The 12-vertex red/blue graphs in pilot_a-triple.g6 and pilot_b-triple.g6 give concrete projected witnesses. Vertices 0–3 are the roots and vertices of T_0 through T_3 follow, in order.

## Files and replay

The population file is regular.tsv from the reciprocal-score census. The tab-separated inner-audited.tsv records the row ID, degree, status and proof or witness data as applicable. The WITNESS records give the rational score and the six integer matrices in missing-root pair order 01,02,03,12,13,23. In a matrix for T_i by T_j, bit r·|T_j|+s is one for a red edge between row r and column s. Each UNSAT record has the SHA-256 digests of its CNF and DRAT proof. Row IDs start at one after the header in regular.tsv.

Set CADICAL and DRAT_TRIM to the solver and verifier executables if they are not on PATH. The independent replay reads the original eight graph6 catalogs, regular.tsv and the primary result file. The latter can be reconstructed by compiling inner.cpp with C++20 and running it on link-matrices.tsv and regular.tsv with a primary budget of 10,000 nodes per row. The independent replay decides the three primary budget cases by SAT.

```sh
c++ -O3 -std=c++20 inner.cpp -o inner
./inner link-matrices.tsv regular.tsv 10000 0 > regular-inner.tsv
python3 audit_inner.py catalogs regular.tsv regular-inner.tsv regenerated-proofs > regenerated-audit.tsv
```

A positive end-to-end check of the full rooted-graph CNF uses an order-42 catalog graph in each color orientation. All 207 pairs incident to the last six nonroot vertices were left free. The solver recovered the two colorings. A separate implementation checked all 850,668 five-subsets in each model and every CNF clause. The two unrestricted order-43 completion tests with fixed regular root populations reached their 12-second wall-clock limits. They produced no claim of satisfiability or unsatisfiability.
