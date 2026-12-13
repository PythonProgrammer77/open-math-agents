# Preserving each marked link's full profile

Every entry here concerns an unavoidable red four-clique (K) with score at least 3/67 in a hypothetical regular order-43 graph. The input is the reciprocal-score census in regular.tsv. Its one-based row IDs exclude the header. In degree 20 the coupled tests exclude 15 of the 2,095 input populations. In degree 22 they exclude 114 of 11,772. The regular cases still have 2,080 and 11,658 candidate marked populations, respectively.

The previous matrix and block filters independently excluded 115 distinct populations. Fourteen further degree-22 populations are impossible when the matrix, edge total and block totals must all come from the same marked link. Their IDs are 1074, 1075, 1119, 1209, 1215, 1274, 1349, 1353, 1824, 1955, 1956, 1977, 1978 and 6319. Each surviving population has a triple-cell matrix pattern whose link and edge-count intervals survive propagation. Feasibility of a full integer assignment or a 43-vertex coloring remains open.

## Correlated tuples

For roots i,j and the complementary roots a<b, write P for the cell red to exactly i,j. Let T_a contain outer vertices red to all roots except a. The common-red graph L_ij has vertex set P, T_a, T_b and the roots a,b. It is triangle-free, and every five of its vertices contain a red edge. For each ordered red edge in each member of the complete Ramsey (3,5) graph catalogs on 6–13 vertices, enumerate the possible row and column labelings of T_a by T_b. Record six integers together: the matrix, the total edge count h, and the counts of red edges within P, between P and T_a, between P and T_b, and between T_a and T_b. In the code the last four counts use the tip orientation of each routine. The two orientations are interchanged expressly on input. This yields 22,956 distinct labelled entries, independently regenerated using 392 canonical orbit keys. [McKay’s Ramsey graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The exact integer interval constraints and reciprocal lower bound in the four-root census apply to every candidate. For a fixed triple diagram, allow only the tuples with that exact crossing matrix. A negative interval result excludes that diagram. Where necessary, branch over all possible matrix-conditioned domains, demanding that every five triple vertices contain a red edge. This is exhaustive because the surviving matrices in a split partition the incoming domain. The compressed matrix entries, diagram files and exact table outputs preserve the classifications and the witness IDs.

The first pass checked the existing independent matrix witness for each eligible population. Of 44 cases whose first witness failed, an exhaustive joint search found 30 alternatives and ruled out the other 14. Every alternative passed an independent exact-rational interval and blue-five check. The second proof implementation independently reconstructed the catalog data, generated integer inequalities using the Python four-root specification and propagated them with rational scores. Its 158 branch-tree nodes comprise 79 elementary interval contradictions, 47 branching nodes, and 32 Boolean leaf refutations verified externally with drat-trim. The proof archive includes every negative CNF, every DRAT certificate, and the complete JSON branch trees. A leaf bearing a numerical contradiction records the inequalities or domains that became incompatible.

There are also new diagram exclusions in the t=(1,2,3,4) stratum. At degree-22 population 14, of 111 canonical blue-five-free diagrams meeting the reciprocal bound independently, 107 survive the block correlation. For each of the words 508, 892, 956 and 1020 the signed row for cell 13, red-root mask 1 and blue-root mask 2 must have size at least 2. The joint tuples force its size to equal 1. The 38 surviving populations in this 42-row stratum are counted by fused1234.tsv, including row 14. Four rows were already excluded by the earlier projected tests.

## Reproduction

The C++ drivers accept the include directory of block_propagate.cpp through the standard compiler include path. Set RAMSEY_FOUR_ROOT to the directory containing that file, aggregate.py, link-roles.tsv, link-blocks.tsv and regular.tsv. Set RAMSEY_CATALOG to the directory containing r35_6.g6 to r35_13.g6. Run in the directory containing the fusion scripts. Set CADICAL and DRAT_TRIM to the solver and proof checker executables if they are outside PATH. The first existing witness table is inner-audited.tsv from the separate matrix census.

```sh
python3 prepare_fusion.py
c++ -O3 -std=c++20 -I"$RAMSEY_FOUR_ROOT" fixed_all.cpp -o fixed_all
c++ -O3 -std=c++20 -I"$RAMSEY_FOUR_ROOT" alternatives.cpp -o alternatives
c++ -O3 -std=c++20 -I"$RAMSEY_FOUR_ROOT" fused.cpp -o fused
./fixed_all matrix-profiles.tsv "$RAMSEY_FOUR_ROOT/regular.tsv" ../inner-audited.tsv > fixed-all.tsv
./alternatives matrix-profiles.tsv "$RAMSEY_FOUR_ROOT/regular.tsv" fixed-all.tsv 50000 > alternatives.tsv
./fused matrix-profiles.tsv shape1234.tsv "$RAMSEY_FOUR_ROOT/regular.tsv" details1234.tsv > fused1234.tsv
python3 audit_fusion.py
python3 certify_cases.py regenerated-certs
```

The simple local attachment of a single full L_ij to all four triple cells always works if the triple-cell graph with the four roots already avoids monochromatic fives. Write Q_r={r}∪T_r. Join P in red to all of Q_i and Q_j. A red clique uses at most one vertex of each of the two red-independent classes Q_i,Q_j and at most two from the triangle-free link. A blue clique meeting P is contained in the link. Coupling different pair cells or adding their global degree conditions is therefore essential for stronger constraints on a single marked link.
