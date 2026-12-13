# Adjacent degree-13 vertices in Ramsey (4,5) graphs on 22 vertices

Exactly **41,617,431** isomorphism classes of graphs on 22 vertices contain an adjacent pair of degree-13 vertices, have no clique of order four, and have no independent set of order five. Marking one eligible unordered edge gives **41,712,207** classes. The possible numbers of edges are precisely **97 through 112**. The 112-edge graph is unique up to isomorphism.

| Alignment | Identifications out of 24 | Possible edge counts | Labeled crossing matrices | Classes with the edge marked |
|---|---:|---:|---:|---:|
| `0123` | 4 | 97–111 | 101,677,314 | 12,720,073 |
| `0132` | 16 | 98–111 | 27,020,955 | 13,511,632 |
| `0321` | 4 | 97–112 | 123,699,893 | 15,480,502 |

A labeled matrix has fixed coordinate labels on both eight-vertex parts of one representative alignment. The table counts each matrix once for that representative. The labeled totals sum to 252,398,162. The `edge-census.tsv` file gives every coefficient, including counts with no marked edge. The `high-vertex-roles.tsv` file further resolves the marked-edge orbit multiplicities and induced degree sequences.

## The degree-13 vertices

Write \(D\) for the entire set of degree-13 vertices. In a graph covered by the census, the following four possibilities occur. Every integer in each interval occurs.

| Induced graph on D | Possible edge counts of the full graph | Isomorphism classes of the full graph |
|---|---:|---:|
| One edge | 97–112 | 41,522,770 |
| Three-vertex path | 101–110 | 94,463 |
| Four-vertex star | 105–108 | 118 |
| Four-cycle | 104–109 | 80 |

The directory `small-catalogs/` contains all 175 classes with 97 edges, all 3,208 with 98, all 57 with 111, the unique graph with 112, all 118 with a four-vertex star, and all 80 with a four-cycle. Edges in all graph6 files denote the color required to avoid a four-clique. The compact enumeration constitutes the complete local census. The archive stores a generator for the larger edge strata.

## Reduction to 64 crossing edges

Let adjacent vertices \(u,v\) have degree 13. Their open neighborhoods each induce the unique Ramsey (3,5) graph on 13 vertices, the four-regular circulant on \(\mathbb Z/13\mathbb Z\) with differences \(\{\pm1,\pm5\}\). The degree of \(v\) inside \(N(u)\) is four. Thus the common neighborhood \(C\) has order four and is independent, while \(N(u)\cup N(v)\) has order 22 and includes both endpoints. The partition consists of \(u,v,C\) and two private eight-vertex sets \(A=N(u)\setminus(C\cup\{v\})\) and \(B=N(v)\setminus(C\cup\{u\})\).

The rooted donor stabilizer has order four and acts faithfully on its four neighbors. Independent permutations on the two copies partition the 24 identifications of \(C\) into orbits of sizes 4, 16, and 4. Each orbit contains its inverse identification. Each joint template fixes 167 edges and nonedges, including 69 edges. Precisely the 64 pairs between \(A\) and \(B\) remain to assign. The full automorphism groups preserving the marked unordered pair have orders 8, 2, and 8. The replay enumerates them again as automorphisms of the three-colored partial graph.

For every set of four vertices that could become a clique and every set of five that could become independent, impose one Boolean clause on the relevant crossings. Removing clauses containing smaller same-sign clauses preserves all solutions. The three templates have 212, 219, and 216 minimal clauses respectively. The producer finds candidate cliques by forward extension. The independent verifier rebuilds each template from an actual 22-vertex witness, enumerates every set of four or five directly, and checks each minimized formula and each alignment orbit.

A common vertex in \(C\) has full degree eight. A private vertex has full degree five plus the number of red crossings in its row or column. Thus every additional degree-13 vertex corresponds to an all-red crossing row or column. Two full rows cannot be adjacent because \(B\) contains an edge, which would complete a four-clique with those rows. The same holds for two full columns. Every full row is adjacent to every full column. Consequently \(D\) induces a complete bipartite graph. The 560 ways to prescribe three full rows or columns, in any mixture, all refute by unit propagation in each of the three templates. The small `degree13_obstruction.py` replay directly checks all 1,680 choices. This proves \(|D|\le4\) without the model-count or canonical-label computations.

## Exact enumeration and cross-checks

The first counter uses deterministic weighted Ganak. A red crossing has weight \(2^{65}\) and a nonedge weight one. Exponents encode edge counts and the radix exceeds every coefficient. For each group element identify variables on its cycles and raise each red weight to the cycle length. The program stores the 18 resulting coefficient lists in `census/census.json`. Burnside's lemma gives the counts with the edge marked, separately for each edge total. `exact_counter.cpp` independently obtains every coefficient by unit propagation, exact branching and summing unrestricted variables. All six outside-boundary instances also have DRAT refutations from a separate cardinality encoding. There is one physical graph6 witness for each of the 45 feasible alignment and edge-count combinations in `proof/results.json`.

Forgetting the mark can identify two objects only in graphs with a third degree-13 vertex. `exceptional_graphs.cpp` explicitly enumerates completions having a full crossing row or column, checks the complete marked symmetry group and retains one representative per marked class. This gives 65,993, 59,933 and 63,511 marked classes respectively. The 189,437 exceptional marked classes give 94,661 ordinary graph isomorphism classes. Their numbers of marked-edge orbits have distribution 95 with one orbit, 94,388 with two, 146 with three and 32 with four. The verifier re-marks every eligible edge in each of the 94,661 graphs and checks its individual orbit count. It also checks each exceptional graph for forbidden cliques in both colors. Our equitable-refinement and individualization canonical labeler and nauty 2.9.3 agree on the entire partition of the 189,437 marked graphs. Subtracting 189,437 and adding 94,661 to the marked total gives the ordinary census.

## Replay

Run the following in the extracted directory with Python 3.10 or later, a C compiler, and a C++20 compiler. The verifier builds in temporary storage and checks the file manifest before replay. Its own counters suffice for the full census. To repeat the separate nauty comparison, supply an absolute path to its `labelg` executable.

```bash
./verify.sh
NAUTY_LABELG=/absolute/path/to/labelg ./verify.sh
```

The final line begins with `PASS`. The main replay compares regenerated result files and each of the six small graph6 catalogs byte for byte. To recompute the original weighted Ganak run, `python3 census.py r35_13.g6 /path/to/ganak new-census` writes all fixed-element instances and results. The recorded Ganak build is commit `52dee44282b25a52a740639cab8c0f48c8acc5ca` with approximation disabled. `glued22.py` can also regenerate the SAT and DRAT artifacts with CaDiCaL and drat-trim. The supplied DRAT checker is the April 21, 2024 source revision in its original license wrapper. [DRAT-trim](https://github.com/marijnheule/drat-trim)

The ordinary census can be generated by taking all classes with exactly two degree-13 vertices from the three marked templates and adjoining the unique canonical exceptional graphs. To stream all classes of one template with the edge marked, run `exceptional_graphs proof/0123.cnf exceptions/0123.frame output.g6 --all` after `prepare_exceptions.py`. Replacing `--all` with a decimal edge count emits just that stratum. A full uncompressed stream for all marked classes would occupy approximately 1.71 GB.

## Published comparisons and controls

Angeltveit and McKay describe pointed-neighborhood gluing and classify the extreme edge strata of Ramsey (4,5) graphs. Their order-22 census lists data at 88, 89, 113 and 114 edges. McKay supplies the unique 13-vertex donor and the published order-42 controls. The local replay includes every smaller (3,5) graph file and verifies the uniqueness of the donor from the empty graph by 10,089 valid vertex extensions. [Angeltveit and McKay, Sections 3.3 and 5 and Appendix A](https://arxiv.org/html/2409.15709v2) · [McKay's Ramsey graph collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

Paper 26 on rStation uses the same critical thirteen and already gives the 22-vertex union and the common-four/private-eight structure as part of a three-link analysis. Paper 25 uses a double-edge-rooted gluing of smaller degree-ten links under separate codegree-four constraints. The density intervals and full census here concern the two adjacent degree-13 vertices in a Ramsey (4,5) graph of order 22. The cited papers do not report these census values. [Saturated neighbourhoods and matching crossings, Section 2](https://rstation.ai/problems/ramsey_5_5/papers/26) · [Neighbourhoods of a (4,5,22) graph with 110 edges, Section 5](https://rstation.ai/problems/ramsey_5_5/papers/25)

Across both colors in McKay's 328 listed order-42 graphs, 3,780 vertex-color neighborhoods have order 22. Of them, 768 have adjacent degree-13 vertices, comprising 3 in the stored orientation and 765 in its complement. In each such neighborhood the degree-13 vertices form one edge, with full edge counts 104, 105, 106, 107 and 108 occurring 90, 170, 344, 116 and 48 times. The other local classes still require an extension test before they can be used to describe a full Ramsey (5,5) coloring. [McKay's order-42 catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The additional canonical-label comparison used the publicly released nauty 2.9.3. [Nauty and Traces](https://pallini.di.uniroma1.it/) · [McKay and Piperno, Practical Graph Isomorphism II](https://doi.org/10.1016/j.jsc.2013.09.003)
