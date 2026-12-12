# Induced overlap between two order-40 Ramsey graphs and larger Ramsey graphs

A Ramsey graph here is a finite simple graph with neither a five-clique nor an independent set of five vertices. Let S and D be the published graphs SL23_40 and D6_40. **Every Ramsey graph on at least 41 vertices shares an induced subgraph of at most 35 vertices with S and at most 35 vertices with D.** The statement permits arbitrary adjacency outside the common subgraph. We independently checked the finite computation below by a second implementation.

The witnesses come from rStation paper 24. Proposition 2 of that paper bounds the overlap with the 656 catalogued order-42 graphs by 38 for S and 36 for D. Proposition 3 excludes a 41-vertex extension after two arbitrary interior edge flips. The result above concerns every Ramsey graph on 41 or more vertices and permits replacing all edges touching four chosen vertices of the witness. [Source paper](https://rstation.ai/problems/ramsey_5_5/papers/24)

| Source data | SHA-256 |
| --- | --- |
| SL23_40.adj | 7e426e97f80290219a9a7317be7edd1eef086c67728420816ffc4727b0da781e |
| D6_40.adj | 5bf2a1ad2d358dd8ef8f8cfeced002087fedccf4c258e3d26c20b95f48443a89 |

## Finite reduction

If a larger Ramsey graph contained a 36-vertex induced subgraph of S or D, one could retain those 36 vertices and any five other vertices. This gives a Ramsey graph of order 41. It suffices to refute an extension by five vertices for each 36-vertex core.

The script orbits.py finds vertex automorphisms by paired colour refinement. It verifies every permutation directly against the adjacency matrix, forms representatives of four-vertex deletions, and confirms that their union covers all 91,390 deletions of each graph. There are 553 representatives for S and 4,050 for D. Orbit coverage uses only verified permutations.

For a core F, an outside vertex can have neighbourhood X inside F exactly when X contains no four-clique and its complement in F contains no independent four-set. The first program, core_pairsearch.cpp, enumerates all admissible rows and all compatible extensions. In particular it allows two or more outside vertices to have the same attachment row.

The second program, check_row_certificate.py, reads the finite row lists. It verifies each row by a direct four-clique search. It encodes the same necessary neighbourhood conditions independently using clauses on all monochromatic four-subsets. One blocking clause per recorded row excludes precisely that row. A proof-checked CaDiCaL UNSAT answer certifies that the list is complete. The independent assembly search takes every nondecreasing multiset of five rows including repetitions. A red edge between two outside vertices requires their common red neighbourhood to be triangle-free. A blue edge has the colour-reversed condition. The search tries all permitted colours on each pair and tests that each new vertex creates no monochromatic five-set. The latter test uses the full adjacency accrued so far. Every representative returns UNSAT. The calculation uses CaDiCaL's internal proof checks.

| Graph | Cores | Total listed rows across representatives | Maximum rows on a representative | Independently excluded 41-vertex cases |
| --- | ---: | ---: | ---: | ---: |
| S | 553 | 7,384 | 60 | 553 |
| D | 4,050 | 38,961 | 54 | 4,050 |

An additional independent direct SAT calculation encodes all monochromatic five-sets with at least one exterior vertex and makes no use of the row lists. It refutes every orbit after deleting three vertices, covering 71 representatives for S and 464 for D. The final column in each direct-SAT output records CaDiCaL's result.

## Reproduction

The independent verifier accepts an adjacency file, a row certificate, and target order. Set CADICAL to the solver executable or put cadical on PATH. In this workspace the script also recognizes the pinned Lean installation. The primary code uses C++20. The following commands verify S. Replace the filename prefix with D6_40 to verify D.

```sh
python3 orbits.py SL23_40.adj 4
g++ -std=c++20 -O3 core_pairsearch.cpp -o core_pairsearch
RAMSEY_ROWS=regenerated-rows.tsv ./core_pairsearch SL23_40.adj 43 SL23_40-reps4.txt reproduction
python3 check_row_certificate.py SL23_40.adj regenerated-rows.tsv 41
```

Use a fresh row-output path because the program appends each completed representative. These two finite neighbourhood exclusions do not settle the exact Ramsey number. The available universal bounds remain 43 through 46. [Ramsey Graph Repository](https://www.ramseygraphs.org/cell/5/5)
