# Equality at 103 triangles has host order exactly 35

**Theorem.** In a graph avoiding both five-cliques and independent five-sets, suppose adjacent vertices u and v have degrees 23 and 24. If u lies in exactly 103 triangles, the graph has exactly **35 vertices**. The bound 103 is attained at order 35. Every host of order at least 36, including a possible 43-vertex Ramsey graph, satisfies **t(u) ≥ 104**.

The earlier sharp lower bound excludes neighborhoods with 101 or 102 edges. For equality, McKay's extremal archive contains all 4,424 order-23 neighborhoods with 103 edges. The independent sweep aligns them with the complete 352,366-type order-24 catalog, marking the positions of the other endpoint. A common link must match by an actual graph isomorphism. [Lower bound and 35-vertex witness](mixed-degree.md) · [Catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

| Part of the reduction | Count |
| --- | ---: |
| Exact labeled isomorphisms between the two common links | 1,959,081,218 |
| Left after the first forced-crossing test | 2,059,448 |
| Left after bounded propagation in the first implementation | 4,076 |
| Admit at least one complete coloring of the union | 1,365 |
| Distinct marked donor pairs admitting such a coloring | 1,165 |
| Distinct order-23 / order-24 donor types occurring | 28 / 577 |

Every viable alignment has **12 common neighbors**. The four blocks in the closed-neighborhood union have sizes 2 (the roots), 12 (common red neighbors), 10 (neighbors only of u), and 11 (neighbors only of v). This proves that any equality host already has order at least 35. Each of the 28 order-23 graphs has a single admissible marked position in its catalog labeling. A 23-vertex neighborhood at equality therefore has at most one full-degree neighbor.

Every additional vertex must be blue to both roots to preserve their degrees. For each viable alignment, keep every unknown edge between the two exclusive sides free, and ask for one exterior row blue to both roots. All 1,365 formulas are unsatisfiable. Each produced a separately checked DRAT refutation. A different program handles all 4,076 residual alignments by branching on crossings and excluding all legal exterior rows. It uses no SAT solver and requires no limit on search depth. It also covers residuals whose union already has at least 36 vertices. Either argument excludes a larger host by restricting it to the union and one exterior vertex. [Independent combinatorial replay](ceiling-audit.md)

There is a compact description of every equality configuration. Choose a marked pair in the relation, use one of its admissible link isomorphisms, and complete the crossing edges between the two exclusive shores subject to the forbidden-five constraints. There are no exterior vertices. A witness in a relation row demonstrates attainability for that pair. The row may represent many crossing colorings. The count 1,365 counts isomorphisms of the links and **does not** count isomorphism classes of equality graphs.

**Sharpness at order 36.** An explicit 36-vertex witness attains 104. Its verifier checked all 376,992 five-sets. The order-43 minimum under the marked-edge hypotheses is still undetermined. [Order-36 witness and verification](mixed-104-witness.md)

**Common-link structure.** A separate program checked the graph6 witness in each of the 1,165 marked-pair rows for the degree constraints and both forbidden cliques. It identified each common link by explicit isomorphism against the 12-entry (3,5;12) catalog. Only catalog lines 4, 7 and 9 occur, with 885, 124 and 156 marked donor pairs respectively. The full-degree endpoint can lie in any number of triangles from **119 through 128**. The 10-vertex exclusive shore of the degree-23 endpoint has 16 or 17 edges. The 11-vertex shore on the full-degree side has 21 through 27. These invariants depend only on the marked donors, so they hold for every crossing completion represented by that row. [Structure checker](equality_structure.py) · [Full structure counts](equality-structure.txt) · [Common-link catalog](https://users.cecs.anu.edu.au/~bdm/data/r35_12.g6)

This ceiling concerns the marked 23/24 case at equality. It leaves hosts with 104 or more triangles at u, and all hosts without such a marked pair. The independent 2018 computation used two full-degree roots; the subsequent order-46 computation used the high-edge 23-vertex layers. The 103-edge mixed pair is outside those gluing families. [2018 gluing](https://arxiv.org/pdf/1703.08768) · [Later gluing families](https://arxiv.org/html/2409.15709v2#S5)
