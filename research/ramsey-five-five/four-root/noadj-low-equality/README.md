# A heavy neighbor forced by a 96-edge degree-20 link

In a red-blue coloring of the complete graph on 43 vertices with no monochromatic five-clique, call an edge heavy when it has at least ten common neighbors in its own color. Assume no monochromatic four-clique contains two adjacent heavy edges. If a red-degree-20 vertex lies in 96 red triangles, at least one of its red-heavy neighbors has ambient red degree at least 22. The colors may be exchanged. In fact the four heavy neighbors have ambient red degree sum at least 86. At a 95-edge root with four heavy neighbors the sum is at least 83. [Degree-sum proof](degree-sums.md)

Let \(u\) be the vertex and \(F\) its red neighborhood. Its heavy neighbors form an independent set in \(F\). Indeed, a red triangle containing two heavy edges at \(u\) extends to a red four-clique. In the triangle-free common-neighbor graph of either heavy edge, an isolated vertex would leave at least nine vertices inducing a triangle-free graph with independence number at most three, contrary to \(R(3,4)=9\). Thus there are at most four heavy neighbors. The separately certified 20-vertex local bound with at most three high vertices gives at most 95 edges. Hence there are four heavy neighbors \(Q\), forming a blue four-clique.

For a vertex outside \(Q\), write \(j\) for its number of red neighbors in \(Q\), and let \(n_j\) count such vertices. We have \(n_0=0\). For each blue triple in \(Q\) there are at most three additional common blue neighbors outside \(Q\), since all common blue neighbors of a blue triple form a red clique. Thus \(n_1\le12\). If \(D\) is the sum of the four ambient red degrees in \(Q\), counting incidences gives

\[
n_3+2n_4=D-78+n_1\le D-66.
\]

Assume all four degrees are at most 21, so \(D\le84\). The root \(u\) contributes two to \(n_3+2n_4\). Write \(S=V(F)\setminus Q\). The 16 vertices in \(S\) therefore send at most \(2\cdot16+16=48\) red edges to \(Q\). In \(F\), their total degree is at most \(16\cdot9=144\). Since \(2e(F)=192\), both bounds hold with equality. All four ambient degrees in \(Q\) are 21, and every vertex in \(S\) has degree nine in \(F\) and at least two neighbors in \(Q\). The remaining 22 vertices, all blue neighbors of \(u\), have either one or two red neighbors in \(Q\). Exactly twelve have one, three at each of the four choices of that neighbor.

## The finite local implication

Suppose a 20-vertex graph \(F\) has no four-clique or independent five-set. It has an independent four-set \(Q\), each of whose vertices has degree between ten and thirteen. The other 16 vertices have degree nine and at least two neighbors in \(Q\). Suppose the degree sum over \(Q\) equals 48. Then every vertex of \(Q\) has degree twelve and shares its neighborhood with another vertex of \(Q\).

A maximum-degree vertex of \(Q\) has degree 12 or 13. Its neighborhood is triangle-free with independence number at most four. The complete catalogs have one possible graph on 13 vertices and twelve on 12 vertices. The 13-vertex case is impossible. At degree 12 the degree sum forces all four degrees to be 12. If one vertex of \(Q\) had a neighborhood distinct from those of the other three, mark it as the root. Each of the twelve catalog graphs at that root gives an unsatisfiable instance. [Catalog source](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [CNF constructor and replay](verify_low_equality.py) · [Hashes](manifest.json) · [Replay transcript](verification.txt)

The constructor fixes the complete graph on the marked vertex's neighbors, then checks all four- and five-subsets in \(F\). Unary thresholds enforce the specified degrees, the degree sum, and the minimum number of contacts to \(Q\). For each edge \(vw\) incident to a high vertex, its common neighbors are an independent set of size at most four. The nonneighbors of \(w\) within \(N_F(v)\setminus\{w\}\) have order at most eight by \(R(3,4)=9\). Thus the common-neighbor count is at least \(d_F(v)-9\). Within the three other heavy vertices and the low vertices outside the fixed neighborhood, rows into the fixed neighborhood may be sorted. One can first choose the minimum over all three heavy rows and all automorphic relabelings of the fixed neighborhood, then sort the remaining rows. This justifies the symmetry clauses.

## The opposite-color contradiction

Label the four heavy vertices \(q_i\). Write \(m_{ij}\) for the number of blue neighbors of \(u\) having red contacts to exactly \(q_i,q_j\) in \(Q\). Each \(q_i\) has twelve neighbors in \(S\), one red edge to \(u\), three red neighbors in singleton rows, and red degree 21, so \(\sum_{j\ne i}m_{ij}=5\).

For \(i\ne j\), put \(J_{ij}=|N_F(q_i)\cap N_F(q_j)|\). Both sets have size 12 in \(S\), so \(J_{ij}\ge8\). Since \(q_i,q_j\) form a blue edge and have ambient red degree 21 each, their blue codegree is \(J_{ij}+m_{ij}\). Indeed their ambient red codegree is \(1+J_{ij}+m_{ij}\), and their blue codegree is one less. Every monochromatic edge has own-color codegree at most thirteen by \(R(3,5)=14\).

Take a pair \(q_i,q_j\) with identical neighborhoods in \(F\). Then \(J_{ij}=12\), making their blue edge heavy and giving \(m_{ij}\le1\). The other two incident edges at \(q_i\) in the blue four-clique must be light. Their intersections are at least eight, so their multiplicities are at most one each. This gives \(\sum_{j\ne i}m_{ij}\le3\), contrary to the required five.

## Consequence for two adjacent degree classes

Suppose the ambient red degrees are 20 and 21, with \(2r\) degree-21 vertices \(H\). At degree 20 the host result and the separate 20-vertex local maximum give \(t_R\le95\), where \(t_R\) counts the red triangles at a vertex. The local bound on a 22-vertex link gives \(t_B\le105\). At degree 21 the two 21-vertex links each have at most 100 edges. Write \(s_v=|N_R(v)\cap H|\). Counting edges through the two neighborhoods gives \(t_R+t_B=201+s_v-r\) at degree 20 and \(200+s_v-r\) at degree 21. Hence \(r-s_v\ge1\) for every degree-20 vertex and \(r-s_v\ge0\) for every degree-21 vertex. The sum of these deficiencies is \(43r-21(2r)=r\), so \(r\ge43-2r\). Any such host therefore has at least 30 degree-21 vertices. The argument also applies to red degrees 21 and 22 after exchanging colors. This numerical consequence uses the separate certified local bounds at orders 20, 21, and 22.

The corresponding finite restrictions for three-heavy links at orders 20, 21 and 22 include a four-heavy conclusion in both colors at any degree-20 vertex attaining both ceilings. [Three-heavy certificates and proofs](high-three.md)

## Reproduction

Use the complete graph6 catalogs `r35_12.g6` and `r35_13.g6` from McKay’s data page, Python 3.10 or later, and a compiled DRAT checker. The script reconstructs the CNFs directly, decompresses each proof, checks the input and proof digests, and verifies every refutation. The optional `--build-proofs /path/to/cadical` regenerates the proofs and manifest.

```sh
python3 verify_low_equality.py --catalog /path/to/catalogs --checker /path/to/drat-trim
```
