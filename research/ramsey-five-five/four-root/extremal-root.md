# Every remaining opposite-only host has a double-extremal 21-vertex root

**Theorem.** Every good order-43 coloring has a monochromatic four-clique with two adjacent edges of own-color codegree at least ten, or a vertex with 21 neighbors in each color for which both own-color neighborhood graphs have exactly 100 edges and the vertices of local degree at least ten are independent in their respective own colors. In the latter branch there also exists a four-clique with two opposite high edges, one of codegree at least twelve. These two roots can be different.

Assume there is no monochromatic four-clique with two adjacent high edges. The high neighbors of a vertex in one color form an independent set in that color. Indeed a same-color triangle with two high edges extends to a four-clique: inside the triangle-free common link of a high edge an isolated vertex would leave at least nine other vertices without a triangle or an independent four. This contradicts R(3,4)=9. The (4,5;24) catalog then rules out degrees 24 and 18 in either color. [Proof and complete degree-24 scan](independent-high.md)

For each color neighborhood of order i=19,20,21,22,23, its upper bounds on edges are respectively **90, 96, 100, 105, 110**. The center entry is sharp. A complete marked two-link case split, 68 independently reproduced CNF/DRAT pairs, and two actual 100-edge examples certify it. The other entries come from the complete upper edge strata or the specified rooted degree and link certificates. The proof uses sharpness at order 21. [Local ceilings](independent-high-local.md) · [Proof of the center maximum](m21-result.md) · [Reconstruction and proof archive](m21-certificate.tar.gz) · [Independent replay](m21-replay.txt)

Put n=number of vertices of degree 21, a=number of degree 20 or 22, and b=number of degree 19 or 23. These counts are invariant under color exchange. The red squared degree deviation from 21 is S=a+4b. Let T be the number of all monochromatic triangles. Goodman's identity gives 2T=5719+S. A vertex of the first, second or third group sees at most 200, 201 or 200 monochromatic triangles respectively. Define L as the sum over vertices of their deficit from those maxima, using both colors at the same vertex. Summing the two expressions for the triangle count yields

\[
2L=400n+402a+400b-3(5719+a+4b)=n-11b.
\]

Thus n≥11b. If n=0, b=0 as well and the entire host has even degrees, a case excluded in the [four-neighbor argument](disjoint-method.md). So n>0. Every degree-21 vertex not achieving 100 in **both** colors spends at least one unit of L. Consequently at least \((n+11b)/2\) of the degree-21 vertices achieve both maxima. In particular at least one such root is unavoidable. [Lean arithmetic](BranchArithmetic.lean)

## The remaining gluing problem

At such a vertex fix its own-color graphs A and B on the 21 red and the 21 blue neighbors. There are 441 cross pairs. The complete (4,5) *extremal edge-layer* archive for order 21 contains edge counts 77, 78, 106 and 107. It does not classify the graphs attaining 100 under the additional high-independence restriction. The two published-with-this-work examples certify attainability on one side. The degree sum 200 forces three or four high vertices and at least two of degree ≥12. The neighborhoods of those two vertices are therefore available from the complete (3,5;12) and (3,5;13) catalogs. Every candidate pair of 21-vertex donors can in principle be obtained by gluing their two selected small links and checking all remaining internal edges. [High-edge layer archive](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

For a red edge xy of A with one endpoint of degree ≥10 in A, every permissible crossing matrix M must satisfy

\[
|M_x\cap M_y|\le8-|N_A(x)\cap N_A(y)|.
\]

The central vertex is one common red neighbor of x and y. A tenth would make that edge high and give a red triangle with two high edges. The blue transpose has the same constraint for rows of blue crossings into A. Every 5-set intersecting both shores must also contain both colors, and all resulting ambient degrees are 19 through 23. [Fixed-donor SAT encoding](extremal_glue.py)

The graph-wide census starts with all 44,528 handshake-valid histograms on degrees 19 through 23 after choosing the color with at most 451 edges. Exactly 730 satisfy n≥11b. Testing admissible neighbor degree sums separately at each site excludes three further histograms. Summing the lower and upper neighbor-degree sums against the identity that their total equals the sum of squared degrees excludes nine more. The resulting **718** is a count for those three necessary tests. It precedes more specialized restrictions and carries no existence assertion. Both implementations inspected every histogram. [Counts](noadj-histograms-sharp.txt) · [Independent check](noadj-histograms-sharp-audit.txt) · [Ledger](noadj-histograms-sharp.tsv)

A complete proof would need to exclude all 441-edge gluings for the full class of double-extremal donors in this branch, and also all graphs in the adjacent-heavy branch. No enumeration in this package settles either of these statements. The published numerical interval remains 43 through 46. [Angeltveit and McKay](https://doi.org/10.1002/jgt.70029)
