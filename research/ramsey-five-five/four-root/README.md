# Rooting every hypothetical order-43 Ramsey graph at a monochromatic four-clique

A good coloring has no monochromatic five-clique. Every good coloring on 43 vertices would contain one of the configurations here. The published Ramsey interval remains 43 through 46. Excluding every compatible extension of these configurations would prove equality. [Angeltveit and McKay](https://doi.org/10.1002/jgt.70029)

## Why the root is unavoidable

Write c(e) for the number of common neighbors of an edge in its own color and h(e) for the number of monochromatic four-cliques containing it. The common-neighbor graph has no own-color triangle and no opposite-color five-clique. Its number of edges is h(e). Let T count all monochromatic triangles and put S = Σ(d(v)−21)² for the red degrees. Counting bichromatic wedges gives 2T = 5719 + S. The handshake lemma makes S positive and odd. Count both colors in every sum below. [McKay and Radziszowski](https://users.cecs.anu.edu.au/~bdm/papers/r55.pdf) · [Complete common-link catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

Assign a monochromatic four-clique K the score Σ(2c(e)−19)/h(e) over its six edges. Summing over all such cliques counts 2c(e)−19 once per covered edge. An uncovered edge has c(e)≤4, so the total score is at least 6T−19·903 = 3S. A triangle has at most four neighbors in its color, whence the number of monochromatic four-cliques is at most T. Some K therefore has score at least 3S/T. This includes every candidate even if all its degrees are 20 or all are 22. Exchange colors to make the selected clique red. This choice can put the denser color at the root.

Every edge of this K has c≥6. At least three of its edges have c≥10, or two do and one has c≥11. These statements follow from the exact edge-count extrema in the complete small catalogs. Each possible edge contributes at most (c−7)/20, and the six codegrees sum to at most 72. Therefore at least 2S four-cliques have positive score. Regular 20/22 colorings would have at least 86. The clique whose score reaches the stronger cutoff 3S/T is the one used in the tables. [Proof and catalog extrema](heavy-quartet.md)

## The 15 population classes

Label the red roots 0 through 3. For a subset A of the roots, x_A counts exterior vertices red precisely to A. The all-four class is empty because its vertex would complete a red five. The others sum to 39. Let d_i denote the red root degrees, c_ij the common red degrees of pairs, and t_i the number of common red neighbors of the triangle opposite i, **including root i**. Every t_i lies between 1 and 4. For complementary index pairs ij and kl the entire table is

* x_{0123 minus i} = t_i−1.
* x_{ij} = c_ij−t_k−t_l.
* x_i = d_i−Σ_{j≠i}c_ij+Σ_{j≠i}t_j.
* x_empty = 43−Σ_i d_i+Σ_{i<j}c_ij−Σ_i t_i.

All numbers must be nonnegative. These equations invert the counts of vertices that see a specified subset in red. They determine each population even when the graph is irregular. The members of a triple class form an independent red set. For any family of cells sharing r fixed red roots and at least one fixed blue root, the induced graph has no red clique of size 5−r and no blue four-clique. A blue pair from two cells is impossible when it would extend an already known blue triangle. The analogous rule holds in red. Exact signed-cell capacities and both colors of five-set clauses enforce further restrictions. [Signed-cell theorem](SignedCells.lean)

Two adjacent heavy edges, say 01 and 02, have common-link intersection equal to the whole red common neighborhood of triangle 012. It contains root 3 and is independent, of size t_3. Two disjoint heavy edges, say 01 and 23, have disjoint red common links, because a shared vertex would see all four roots in red. The calculation retains both possibilities. Some cliques admit a choice of either kind.

For pair ij its red common link contains the opposite marked edge kl. The degrees of k and l within that link are t_l and t_k. The remaining vertices of the link are in three cells, namely the ij-only class and the two triple classes extending ij. A pointed catalog graph fixes four red edge counts in those cells: edges inside the pair class, edges from that class to each triple class, and edges between the two triple classes. All six pointed links must agree at their shared vertices. After fixing all six labeled links, exactly those exterior pairs whose red root sets intersect in fewer than two roots have a free color. Before any links are chosen there are 741 exterior pairs. In the 34,926 counted frames the number still free after fixing compatible links ranges from 489 to 618. [Exact link profiles](link-blocks.tsv) · [Free-pair census](frames-unfixed.tsv)

## Exact sizes of the outer search

The first enumeration uses the score cutoff 3/2860, nonnegative populations, degrees 18–24, and a matching catalog edge at each of the six positions with the specified endpoint degrees. It maximizes each score term separately over the allowed link edge counts. The unrestricted column uses published Ramsey inputs only. An optional last column imposes the more recent claim that two degree-24 vertices cannot be red-adjacent at order 43. That claim depends on an upstream computational reduction as well as terminal refutations. [Endpoint preprint](https://rstation.ai/problems/ramsey_5_5/papers/33)

| Population filter, modulo all permutations of the four roots | Count |
| --- | ---: |
| Triangle and pair codegree frames admitting some root degrees | 34,926 |
| Distinct 15-cell population tables across all degrees | 9,223,808 |
| After matching incident triangle profiles in each full-degree neighborhood | 8,841,347 |
| After also requiring the stronger score given the four marked degree deviations | 8,511,630 |
| After also imposing the full-degree independence premise | 7,778,445 |
| Red 20-regular case with its actual S=43 threshold, before crossing filters | 2,095 |
| Red 22-regular case under the same conditions | 11,772 |

The first table counts marked populations. One graph could realize many. The untested endpoint premise is dispensable for the coverage argument. The 761 possible pointed triangle profiles at a full-degree root were derived from all 50,167,445 triangle occurrences in the complete 352,366-graph order-24 catalog. The population counts were obtained by Burnside's lemma on the stabilizer of each frame and independently by direct integer enumeration and canonicalization. Shape 1 in the audit means the high edges have adjacent pairs only, shape 2 means disjoint pairs only, and shape 3 means both are available. [First census](population-counts.tsv) · [Independent census with refinements](population-audit.tsv) · [Full-degree relation](four-root-h24.tsv)

## Joint integer and graph feasibility

The integer model uses one red edge total for every unordered pair of cells, including internal cell edges. Every marked link selects a catalog profile and all its prescribed counts agree with those cell variables. Exact degree sums constrain each cell. Red and blue triangle counts at each root are computed from the same variables and obey the published local edge extrema. Signed cells around a further vertex bound its red and blue neighbors simultaneously. Two disjoint packs of same-color cliques in two cells require a distinct opposite-color crossing in each product whenever a complete crossing would produce a forbidden five. The complete graph model uses one Boolean per unknown exterior pair and forbids both colors on every five-set. Marked roots and the order of the cells break root and population-label symmetries. [Integer model](aggregate.py) · [Graph SAT encoding](root_sat.cpp)

The regular d=20 population indexed by t=(2,3,3,4) and c=(9,10,9,10,10,9) has an integer witness even after exact link-block profiles and clique-packing inequalities. The 15 counts in increasing mask order are (8,2,0,2,0,3,4,3,0,3,5,2,4,2,1). Each of the 582 inequalities and equalities and all 721 variable bounds can be checked in exact rational arithmetic. The 12 vertices formed by its roots and triple classes also admit a checked coloring. An extension to the other 31 vertices remains unresolved. The broad graph SAT pilot ended at its time limit. Its two order-42 positive controls recovered genuine good graphs in both color orientations. [Integer witness](regular20-blocks.json) · [Colored 12-vertex example](pilot_a-triple.g6) · [SAT controls](controls-verified.txt)

Interval propagation using the exact six pointed-link blocks, reciprocal inequality, both-color root triangle counts, packing cuts and signed row bounds excludes 34 regular-22 populations. All 34 were independently refuted in rational Python, case by case. All 2,095 regular-20 populations survive this particular interval test. A survivor may still violate the integer program or have no graph realization. Other overlapping tests require a set union before reporting a combined count. [Full propagation ledger](propagation.tsv) · [Independent refutations](propagation-certified.txt)

The remaining theorem is that the simultaneous crossing and exterior rows of **every** covered positive-score four-clique fail on 43 vertices. Neither the 103-triangle ceiling for a 23/24 edge nor exhaustion of the known 42-vertex graphs supplies it. An equivalent global sufficient inequality would cap the total reciprocal score below 3S, contradicting the incidence identity above. Prior work on order 45 forced saturated triangles, and prior work studied several maximal links. The numerical Ramsey bound and local catalog results belong to their original authors. Originality of the particular 43-vertex reductions remains subject to mathematical review. [Mixed-degree classification](../local/equality-structure.md) · [Prior work on saturated triangles](https://rstation.ai/problems/ramsey_5_5/papers/1) · [Prior work on marked links](https://rstation.ai/problems/ramsey_5_5/papers/26)
