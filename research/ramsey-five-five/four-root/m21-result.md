# The sharp independent-high maximum on 21 vertices is 100 edges

Let `F` be a 21-vertex graph with no four-clique and no independent five-set. Assume that its vertices of degree at least ten form an independent set. Then `F` has at most **100 edges**. Two explicitly checked graphs attain the bound. Their four high degrees are respectively `(10,11,13,13)` and `(11,11,12,13)`. The exhibited graphs give these two signatures, and a complete classification of equality is separate from the upper bound.

Suppose there are at least 101 edges. A neighborhood of any vertex is a triangle-free graph with independence number at most four, hence every degree is at most thirteen. With at most four high vertices, the degree sum is bounded by `9·21+h(c−9)`, where `h` is their number and `c` the maximum degree. Reaching 202 forces `h=4`, `c=13`. The seventeen low vertices have total degree at most 153, hence the four high degrees sum to at least 49.

Fix a high root at degree thirteen. Its thirteen neighbors induce the unique `(3,5;13)` graph. If this is the only degree-thirteen vertex, the other three high degrees must all be twelve, and all low degrees must equal nine. The certificate `single13` refutes this single case. [McKay's common-neighborhood graph catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

If two vertices of degree thirteen have distinct neighborhoods, both neighborhoods lie among the same 17 low vertices. Their intersection has size 9, 10, 11, or 12. Assign the published thirteen-vertex graph to each high vertex, identify two induced isomorphic subsets of the intersection size, and add their nonoverlapping vertices. Up to independent relabeling of each graph this gives 48, 10, 6, and 1 sufficient labeled diagrams at the four respective intersection sizes. The list may identify fewer isomorphisms than needed for coverage. Each of the 65 resulting finite cases has a separate DRAT refutation. The overlap checker independently enumerates every pair of labeled subsets and every isomorphism of their induced graphs, then verifies that an image of a listed diagram covers it.

It remains possible that all degree-thirteen vertices share the same neighborhood. Three such independent vertices would be nonadjacent to the same four low vertices outside their common neighborhood. Each pair of those four vertices would have to be adjacent, because otherwise it would complete an independent five-set with the three high vertices. The four low vertices would then form a forbidden four-clique. Thus precisely two vertices have degree thirteen, both with the same neighborhood. The remaining high degrees sum to at least 23 and are at most twelve each, so they are either eleven and twelve, or twelve and twelve. Certificates `twin11` and `twin12` refute these cases.

Each case fixes the chosen 13-vertex neighborhood inside `F`, the four independent high vertices, and any stated overlap or degree constraints. The CNF forbids every clique of size four and independent set of size five. An upper bound on the sum of degree shortfalls expresses the lower bound of 101 edges. Every edge incident to a high vertex of degree `d` must have between `d−9` and four common neighbors in `F`. Indeed the vertices in its neighborhood that avoid the other endpoint induce a triangle-free graph of independence number at most three, and common neighbors of an edge are independent. These valid redundant constraints are included in the CNFs.

For a single fixed link, the two interchangeable groups of exterior vertices can be sorted by their adjacency vectors to it. A lexicographic minimum of the sorted high rows over all link automorphisms makes the first high row lexicographically minimal in its orbit. With two pinned links, only the unmarked high vertices of equal prescribed degree, and the low vertices outside both neighborhoods, are sorted. Each order admits a labeling of every possible graph.

The portable package includes the 68 proofs, their SHA-256 manifest, the raw diagram list, an independent CNF reconstruction, an exhaustive overlap-coverage checker, the two witnesses, and the source of `drat-trim`. Only one proof is checked at a time. The largest rooted degree-13 pair with equal neighborhoods is covered by the two smaller `twin11` and `twin12` proofs above.

```sh
cc -O2 drat-trim.c -o drat-trim
python3 verify_21_overlap.py overlap-forms.json
python3 replay_m21.py
python3 verify_independent_high_examples.py witnesses.g6
```
