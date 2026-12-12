# The sharp 35-vertex witness has no extension

The [35-vertex witness](witness103.g6) attains the lower bound of 103 triangles for a degree-23 vertex adjacent to a degree-24 vertex. It has **no good one-vertex extension, even if the two endpoint degrees may change**. Consequently it cannot occur as an induced subgraph of a good graph of order 36 or more. This establishes maximality of this witness. The other colorings of the two overlapping neighborhoods require their own checks. [Sharp mixed-degree theorem](mixed-degree.md)

Use one Boolean variable for the color of each new edge. Each existing red four-clique requires at least one new edge to be blue. Each existing independent four-set requires at least one new edge to be red. These two clause families characterize a good extension exactly because the original graph is good. Fixing both endpoint variables to blue gives the marked version. A direct branching calculation for the marked version explored 47 nodes and found zero rows. A separate encoding with both endpoint variables free produced an independently checked UNSAT proof. [Direct row search](rooted_rows.py) · [Separate CNF encoder](witness_extension.py) · [Unmarked DRAT proof](witness-unmarked.drat.xz)

```sh
python3 witness_extension.py witness103.g6 witness-unmarked.cnf
xz -dc witness-unmarked.drat.xz > witness-unmarked.drat
drat-trim witness-unmarked.cnf witness-unmarked.drat
python3 rooted_rows.py witness103.g6 rows.txt 23 22
```

**A global necessary condition for equality at order 43.** Write m for the number of edges in the color of the marked edge, W for the number of vertices of degree 24 in that color, and r for the number of full-degree neighbors of the degree-23 endpoint u. Then the number of triangles through u is at least **m − 381 + r − W**. In particular, if that number is 103 and r ≥ 1, then m ≤ 483 + W. Under the independent-degree-24-set preprint, W ≤ 4, so **equality is impossible above 487 edges in the color of the marked edge**. This is an upper bound on the density of a host containing an equality pair, distinct from a global upper bound on all hosts. [Published 19-vertex maximum](https://arxiv.org/html/2409.15709v2#A1) · [Degree-24-set assumption](https://rstation.ai/problems/ramsey_5_5/papers/33)

Indeed, the 19 vertices outside the closed neighborhood of u have total degree at most 23·19 + W − r. Hence the neighbors of u have total degree at least 2m − 23 − 23·19 − W + r. If t and t′ are the edge counts in the red neighborhood and complementary nonneighborhood, then t+t′ = C(19,2) − m + Σ_{v∼u}d(v). The complement on the 19 nonneighbors is a (4,5) graph with at most 92 edges, giving the stated inequality.
