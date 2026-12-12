# Independent audit of the order ceiling for 103 triangles

Let a Ramsey graph be a finite simple graph with no five-clique and no independent five-set. Suppose a red edge joins a vertex u of red degree 23 to a vertex v of red degree 24, and u lies in exactly 103 red triangles. **Such a graph has at most 35 vertices.** The supplied 35-vertex graph attains this ceiling. Together with the separate exclusion of 101 and 102 triangles and the catalog minimum of 101, u lies in at least 104 triangles whenever the host order is at least 36.

## Inputs and scope

The complete catalogs of red K4-free, blue K5-free rooted neighborhoods give 4,424 possible 23-vertex graphs with 103 edges and 352,366 unrestricted order-24 graphs. The earlier alignment enumerator compares their common red-neighborhood graphs, tests every isomorphism, and filters 1,959,081,218 alignments down to 4,076 residuals. This audit takes those 4,076 residuals as its input. It reconstructs both full neighborhoods, with all edges between the two private sides initially unassigned. The finite proof depends on the published catalogs and the coverage of that alignment enumerator. [McKay’s catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Published catalog counts, Appendix A](https://arxiv.org/pdf/2409.15709#page=13)

The first two record IDs in each alignment use one-based catalog line numbers. Root and graph vertex labels use zero-based numbering. The fields are the 23-vertex catalog line, the marked vertex in that graph, the 24-vertex catalog line, the marked vertex there, the common-neighborhood size, and the corresponding 24-vertex labels in increasing order of the 23-vertex labels.

## Reduction

Let U be the union of the red neighborhoods of u and v. It contains both roots because uv is red. Every vertex outside U has blue edges to both roots. If U has 35 vertices, a host on at least 36 supplies an exterior vertex x. It suffices to retain U and x. If U already has at least 36 vertices, it suffices to rule out a completion of U itself.

The verifier propagates necessary edge colors. A red vertex, edge, triangle, or four-clique can have at most 24, 13, 4, or 0 common red neighbors respectively. The bounds follow from R(4,5)=25, R(3,5)=14, R(2,5)=5 and the forbidden five-clique. The same bounds hold in blue. When assigning a potential ij edge, the verifier checks the new cliques containing ij and previously existing cliques that would gain a common neighbor. If both colors violate these bounds, the branch closes. If only one color remains possible, it is forced.

For a 35-vertex union, every known red four-clique supplies a clause forbidding x from seeing its four vertices all red. Every known blue four-clique supplies the opposite clause. Unit propagation and a complete binary search decide whether any attachment row survives these necessary conditions, respecting all already-forced edges. When this cannot close a branch, the verifier tries both colors for an unset union edge. Every search is finite, and this verifier has no branch limit or external solver dependency.

## Audit result

| Union order | Residual alignments | Larger-host condition excluded |
| --- | ---: | --- |
| 35 | 3,048 | A 36th vertex blue to both roots |
| 36 | 21 | A completion of the union |
| 37 | 234 | A completion of the union |
| 38 | 574 | A completion of the union |
| 39 | 10 | A completion of the union |
| 40 | 189 | A completion of the union |

All 4,076 return UNSAT. The search visits 77,022 branch nodes, with at most 1,133 nodes for one alignment. Necessary edge-color propagation closes 30,617 leaves. The independent attachment-row test closes 9,932 leaves. These counts satisfy the binary-forest identity of 77,022 nodes across 4,076 roots.

The separate SAT proof tests the 1,365 alignments known to have a completion on 35 vertices. This audit tests the entire preceding 4,076-alignment set and does not use that classification or its DRAT proofs.

## Reproduction

After obtaining r4523.103.g6 and r45_24.g6 from the catalog, run the following commands in the directory containing the verifier and the sorted residual list.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic verify_ceiling.cpp -o verify_ceiling
./verify_ceiling r4523.103.g6 r45_24.g6 equality103-residuals.tsv > ceiling-sorted.tsv
```

| File | SHA-256 |
| --- | --- |
| r4523.103.g6 | d94c69156d7baa23574667a31618087b2fc1d1ff79ca8fe84c1a3ef555c05aa3 |
| r45_24.g6 | 83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0 |
| verify_ceiling.cpp | e38f2b8af8432e220d29f38d5e386b346581196a89c1a2af1628037cbdaf135e |
| equality103-residuals.tsv | 7e63e53781c9bb3fdd1a413c55328ffbfd7b92a93b5d32675b7bf4b3581535e6 |
| ceiling-sorted.tsv | 8a98f534f30e61aed2ff0cea5bd8026e9d3785657753c6cbe3af2e9abe423dff |
