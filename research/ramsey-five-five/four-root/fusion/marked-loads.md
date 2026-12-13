# Common-blue neighbors of marked root pairs and triples

This local condition independently rules out 27 of the 2,095 degree-20 and 193 of the 11,772 degree-22 marked four-clique populations in regular.tsv. Its overlap with the previous 129 exclusions contains 72 records. Adding the 148 new records leaves **2,055 degree-20 and 11,535 degree-22 populations** in this combined ledger. Every count concerns the four-clique chosen to have reciprocal score at least 3/67. Each surviving local witness specifies six catalog flags and their score. It leaves the rest of the graph unspecified.

Fix a red four-clique on roots 0–3. Write Q_a for root a together with all outer vertices red to the other three roots and blue to a. It is an independent set in red because a red pair in Q_a would complete a red five with those three roots. Its size is the census parameter t_a. For the three red edges ij among the other roots, the entire Q_a belongs to the common-red link L_ij. Moreover, any two of those three links intersect in exactly Q_a.

Suppose t_a=3 and let τ_ij be the number of vertices of L_ij blue to every vertex of Q_a. The three sets counted this way are pairwise disjoint. Their union forms a red clique, because a blue pair would extend Q_a to a blue five. Any two of the sets have a common red root j, so two counts sum to at most 3. The sum of all three is at most 4. In particular, at most one of the three links may have τ=2. For t_a=2 their union lies in the common blue neighborhood of a blue pair and has at most 13 vertices by R(3,5)=14. Two of the sets also lie in a common root's red neighborhood, so their union has at most 8 vertices by R(3,4)=9. [Ramsey catalogs and references](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The counts and the reciprocal denominator must describe the same pointed catalog graph. With missing roots a,b, the root group Q_a is exactly the neighborhood of b in L_ij, and Q_b is the neighborhood of a there. Each ordered marked red edge of each (3,5) catalog graph therefore gives h and the two τ values without a separate graph search. Choose one flag for each of the six edge links. Impose the pair and triple upper bounds for each t_a of size two or three and the reciprocal lower bound of 3/67.

The C++ implementation used integer scores scaled by a common denominator. The independent Python checker rebuilt the marked flags from graph6, verified every positive witness and exhausted every negative using exact fractions. The underlying blue-triple obstruction and the cross-multiplied comparison 121/2856 < 3/67 have separate Lean statements in PairTripleLoad.lean. The two implementations also agree on all 109 possible central edge-count cases in the 22 regular-22 populations with a codegree-six edge.

Of those 22, the previously surviving records 7137, 7148, 7161, 7344, 8045, 8049 and 8052 now fail for every central graph. Three more, 8059, 8615 and 9237, require a nine-edge central link in this projection. The row IDs start at one after the regular.tsv header.

For 8059 the ordered root codegrees are (9,12,12,12,12,6), with t=(3,3,4,4). The four order-12 links have marked-tip degrees 3,4. Every 20-edge donor matching these tips has two common blue neighbors of the marked independent triple. A donor with at most one such neighbor has at least 21 edges. Hence at each of roots 0 and 1 the two 12-links contribute at most 5/20+5/21. The order-9 link has at most 17 edges. If the order-6 link had at most 8, the score would be at most 2(5/20+5/21)−7/8−1/17=121/2856. This is below 3/67 by 461/191352. Its only possible nine-edge triangle-free graph is K3,3.

The directed faces red to 2 and blue to 3, or conversely, each have 15 vertices at 8059. In the 640 catalog Ramsey (4,4,15) graphs, exactly 149,364 ordered choices of two triangle-free eight-subsets share an independent triple. They give 7,134 distinct ten-block red-edge count patterns. Five explicit graph neighborhoods of size 22 survive direct checks for a red four-clique, a blue five-clique, all cardinalities and both high-link edge counts of 21. Fixing both directed faces to the same one of those five need not work. For the first witness, blue triangle {1,39,40} forces red crossings between {14,15} and {29,30}. Together with the internal red pairs and common red root 0 these give a red five. This computation suggested the general bound on two τ counts above.

## Replay

The C++ catalog parameter is the directory with r35_6.g6 through r35_13.g6. Set RAMSEY_FOUR_ROOT and RAMSEY_CATALOG as for the earlier joint-catalog certificate. The baseline overlap check reads combined.tsv and alternatives.tsv. The output triple-load-all.tsv.xz can be unpacked and independently audited without running the C++ search.

```sh
c++ -O3 -std=c++20 audit_triple_load.cpp -o audit_triple_load
./audit_triple_load "$RAMSEY_CATALOG" "$RAMSEY_FOUR_ROOT/regular.tsv" c6 > triple-load-audit.tsv
./audit_triple_load "$RAMSEY_CATALOG" "$RAMSEY_FOUR_ROOT/regular.tsv" all > triple-load-all.tsv
python3 triple_load.py > triple-load-c6.tsv
cmp triple-load-c6.tsv triple-load-audit.tsv
python3 verify_load_census.py
```
