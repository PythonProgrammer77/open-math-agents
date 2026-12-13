# Joint exterior rows for anchored regular four-cliques

The listed four-root populations cannot occur at an anchor of score at least \(3/67\) in a regular graph on 43 vertices without a five-clique or independent five-set. Each row-dual certificate addresses a population that passed both the preceding interval propagation and the inner-core search. The separate secondary-clique census records the earlier status of all its exclusions. The ledger preserves the 2,095 degree-20 and 11,772 degree-22 populations as separate indexed rows. [Certified populations](closed-populations.md) · [Complete ledger](population-status.tsv) · [Input and certificate digests](manifest.json)

Let \(C=(0,1,2,3)\) be a red four-clique. The index uses triangle codegrees \(t_i=|N_R(C\setminus\{i\})|\), including root \(i\), and pair codegrees \(c_{ij}=|N_R(i)\cap N_R(j)|\) in lexicographic pair order. The cell \(U_i\) of exterior vertices joined to all roots except \(i\) has size \(t_i-1\). It is independent. The known graph \(F\) consists of the four roots and the four sets \(U_i\). Its remaining unspecified choices are the six bipartite graphs between these sets.

For a pair of roots \(a,b\), the graph on \(N_R(a)\cap N_R(b)\) has no triangle or independent five-set. It contains the complementary root pair \(i,j\), the sets \(U_i,U_j\), and the vertices adjacent to exactly \(a,b\) among the four roots. Write \(h_{ab}\) for its edge count. The checker marks each oriented edge of each appropriate small Ramsey catalog graph, tries every labeling of its two private endpoint neighborhoods, and retains the six-block possibilities that can attain the anchor score \(\sum_{a<b}(2c_{ab}-19)/h_{ab}\ge3/67\). It checks every remaining core for monochromatic fives and covers the surviving labeled cores by explicit permutations within each \(U_i\). [Complete small graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

For fixed \(F\), an exterior row \(w\) specifies the color from one additional vertex to each vertex of \(F\). A legal row has neither a red four-clique in its red neighbors nor a blue four-clique in its blue neighbors. An integer variable \(x_w\) counts the rows of that kind. Root-cell populations fix their sums. Every named vertex of \(F\) has exactly its required degree after adding the rows. For any disjoint red clique \(A\) and blue clique \(B\) in \(F\), their joint cell has size at most \(R(5-|A|,5-|B|)-1\). Known core vertices and all selected exterior rows contribute to this bound.

Each of the six common-neighbor graphs must select a complete catalog entry with its marked edge, labeling and shared bipartite block. For the vertices in its private pair cell, the selection fixes the entire multiset of rows restricted to the two relevant \(U_i\) and \(U_j\), the number of edges within that cell, and the denominator \(h_{ab}\). All three quantities are constrained to come from the same selection. Exterior rows shared with other parts of the system must provide precisely those projected multiplicities.

## A degree budget at a secondary blue four-clique

For any blue four-clique \(Q\), let \(n_j\) count the other 39 vertices with precisely \(j\) red neighbors in \(Q\). Then \(n_0=0\). Each of the four blue triangles of \(Q\) has at most three common blue neighbors outside \(Q\), giving \(n_1\le12\). In a regular host of red degree \(d\), counting incidences with \(Q\) gives

\[
n_3+2n_4=4d-78+n_1\le4d-66.
\]

Whenever \(t_i=4\), the three vertices of \(U_i\) and root \(i\) form such a blue four-clique. The other three roots contribute six units to the left-hand side. Fix \(j\ne i\), and let \(a,b\) be the two remaining roots. Each vertex \(w\in U_j\) contributes \(\max(0,\deg(w,U_i)-1)\). Each vertex of the private pair cell \(D_{ab}\) contributes one unit precisely when it sees all three vertices of \(U_i\) in red. All these values, for both endpoints \(i,j\), are fixed by the same pointed (3,5) donor that supplies \(h_{ab}\). The three donor contributions at each saturated position must sum to at most \(4d-72\).

A finite dynamic program takes the six donors together, respecting all four budgets, and finds the largest achievable anchor score. Its value is certified independently for every census row. This test excludes 65 degree-20 populations and zero degree-22 populations. Among the 65, 62 previously had a concrete triple-cell witness, one reached its earlier search budget, and two were already excluded. [Every per-population optimum](secondary-budget.tsv) · [Independent catalog and dynamic-programming checker](check_secondary_budget.py) · [Separate C++ computation](secondary_budget.cpp)

Keeping the actual bipartite blocks of all six donors also enforces the simultaneous absence of an independent five-set in their four shared triple cells. This identifies three additional degree-20 rows. Rows 4918 and 9479 had concrete earlier triple-cell witnesses. Row 5686 reached the earlier search budget. The independent checker exhausts these rows directly from the pointed catalogs. The full six-block search preserves its explicit unresolved statuses and its candidate masks for rows that pass. [Degree-20 census](joint-core-20.tsv) · [Degree-22 census](joint-core-22.tsv) · [Independent triple-block checker](check_secondary_core.py) · [Complete search implementation](secondary_core.cpp)

The regular degree-20 population 7424 gives a direct example. In all four surviving rooted-core orbits the secondary blue four-clique of root 3 already has eight common red neighbors. This gives \(2n_4\ge16\), whereas its allowance is 14.

## Exterior edge and row certificates

Further variables count edges between remaining root cells. Each cell satisfies the regular degree sum, including its row incidences into \(F\). For every signed union defined by the roots, the contributions from edges inside \(F\), from rows, and between remaining cells obey the appropriate asymmetric Ramsey edge bounds. The small (3,5) catalog and its (3,4) subfamily give exact extrema for these cells. The checker also uses the supplied (4,4) catalogs on 15–17 vertices, elementary Turán bounds, and the published edge extrema for (4,5) graphs. At any vertex, the red and blue triangle counts sum to \(\binom{42-d}{2}-43d/2+d^2=201\) for each regular degree \(d\in\{20,22\}\). [Angeltveit–McKay, Appendix A](https://arxiv.org/pdf/2409.15709#page=13) · [Catalogs and extremal layers](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

Every realization gives integral row, selector and edge variables within their recorded upper bounds. A certificate supplies positive integer multipliers for valid inequalities. If their weighted sum is \(a\cdot x\le b\) and \(0\le x_j\le u_j\), the checker verifies in integer arithmetic that \(\sum_j\min(0,a_j)u_j>b\). This excludes the entire core orbit, including all completions of its remaining edges. The standard-library checker constructs its catalog data and constraint coefficients independently of the search code. [Independent checker](check_regular_exterior.py) · [Verification transcript](verification.txt)

## Reproduction

Set `RAMSEY_CATALOG` to a directory containing `r35_3.g6` through `r35_13.g6` and `r44_15.g6` through `r44_17.g6` from McKay’s data page. Pass the unchanged upstream `regular.tsv`. Its SHA-256 is `9942da658d66c2f14921837330380e5c732d825520163e0b669a1d173654c818`. The wrapper checks every raw catalog hash, every published certificate, and the correspondence of all 13,867 rows to that input. It requires only Python 3.10 or later. [Input catalog source](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

```sh
export RAMSEY_CATALOG=/path/to/catalogs
python3 check_exterior_package.py /path/to/regular.tsv
```

The optional search generator uses NumPy and HiGHS through `highspy`. The archived certificates remain independent of the solver version. To regenerate certificates for specific row indices, run the following command with the same catalog directory and regular census.

```sh
python3 generate_exterior_package.py /path/to/regular.tsv 2069 2094 --output recovered
```

These exclusions apply to the specified anchored configurations. The remaining census records require further constraints or searches for their base graphs and exterior edges.
