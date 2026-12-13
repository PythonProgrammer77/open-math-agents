# A 95-edge degree-20 neighborhood with four neighbors of degree 21

In a red-blue coloring of the complete graph on 43 vertices with no monochromatic five-clique, assume that no monochromatic four-clique contains two adjacent edges of own-color codegree at least ten. Let a red-degree-20 vertex z have 95 edges in its red neighborhood. Suppose its four red-heavy neighbors Q all have ambient red degree 21. Their four red codegrees with z have sum at most 47. The other 38 vertices may have any degrees allowed by the original coloring.

Let A be the 16 red neighbors of z outside Q and B its 22 blue neighbors. The four Q vertices are mutually blue. A red triangle on two heavy red edges extends to a four-clique, since an isolated vertex in the triangle-free common-neighbor link of one heavy edge would leave at least nine vertices with neither a triangle nor an independent four-set. This proves the asserted independence. Give each member of A or B a four-bit mask of its red contacts to Q. The zero mask would make a blue five-clique. At most three singleton masks can equal any given bit, since those vertices and the corresponding vertex of Q all lie in the common blue neighborhood of three other Q vertices.

Write p for the sum of the four heavy red codegrees. The low vertices of A have degree at most nine in the 20-vertex red neighborhood, hence p≥190−16·9=46. If B has b_j vertices of contact weight j, then its total contact weight is 80−p. Consequently b_1−b_3−2b_4=p−36, which with b_1≤12 gives p≤48.

At p=48, twelve vertices of B are singletons, three of each kind. Ten have weight two. All A masks have weight at least two. Counting their total weight shows there are m pair masks, 16−2m triple masks and m full masks. The triple and full vertices induce a triangle-free red graph L, since three such masks intersect and a red triangle among them together with z and its common marked neighbor is impossible. Its independence number is at most four, so |L|=16−m≤13. For each blue Q edge its blue codegree equals the number of common red contacts in A and B. Indeed the red codegree also counts z and the two ambient red degrees are 21 each. Summing over the six blue Q edges therefore gives 58+m. The heavy blue edges in Q form a matching and every own-color edge has codegree at most thirteen. Thus 58+m≤62, and m equals three or four.

When m=3, L is the unique order-13 triangle-free graph with no independent five-set. It is four-regular. There are 47 edges inside A. Let Y be its three pair vertices. The vertices of L need at least 21 edges into Y, because their individual degree deficits from nine in the 20-vertex neighborhood sum to at most two. More explicitly, ten triple vertices and three full vertices with four neighbors in L would require 23 contacts with Y at deficit zero. Hence all 21 edges outside the 26 edges of L are between L and Y. In particular Y is independent.

The two contact enumerators recover the same 29 joint A,B multisets up to permutations of Q. There are 21 distinct A multisets. For each A multiset the CNF fixes its Y masks and one complete catalog graph on L. If L has twelve vertices, all twelve catalog graphs are tested, and if it has thirteen vertices, the unique graph is tested. Clauses enforce the exact counts of the four sorts of triple vertex, prohibit red four-cliques or blue five-cliques in the 20-vertex link, and impose total low-vertex deficit two. At a Q vertex of local degree c, its neighborhood is triangle-free with independence number at most four. Its vertices have degree at most four and at least c−9 therein by R(3,4)=9. The remaining symmetry clauses reorder equal-mask Y vertices and choose a least triple-mask indicator across automorphisms of L and permutations preserving the contact multiset. This choice is independent of how Y is sorted.

All 98 CNFs are unsatisfiable and their proofs pass DRAT verification. The input hashes pin the complete order-12 and order-13 graph6 catalogs. [McKay's graph catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

Run from the package directory with Python 3.10 or later.

```sh
python3 verify_p48.py --catalog /path/to/catalog --checker /path/to/drat-trim > replay.txt
cmp verification-p48.txt replay.txt
```

The transcript includes a SHA-256 digest for every reconstructed CNF and decompressed proof. The verification reads the exact VERIFIED line on the trivial-conflict path of drat-trim, whose main function returns status one on that path.
