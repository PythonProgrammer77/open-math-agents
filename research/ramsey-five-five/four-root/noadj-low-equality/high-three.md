# Three heavy neighbors at a 100-edge degree-21 link

Assume the same 43-vertex coloring and the absence of a monochromatic four-clique with adjacent heavy edges. If a red-degree-21 root \(u\) belongs to 100 red triangles and has exactly three red-heavy neighbors, at least one of those neighbors has ambient red degree at least 22. In particular, if the maximum ambient red degree is at most 21, a 100-edge red link at a degree-21 root has four heavy neighbors. A link with at most two has at most 98 edges by its degree sum. [Definitions and the triangle extension argument](README.md)

Write \(Q\) for the independent triple of red-heavy neighbors, \(F=N_R(u)\) for the 21-vertex red link, and \(S=V(F)\setminus Q\). Put \(a_i=d_F(q_i)\) and let \(D_i\) be the ambient red degree of \(q_i\). For a pair of heavy neighbors, let \(J_{ij}\) be their number of common red neighbors in \(S\) and let \(P_{ij}\) be their number of common red neighbors among the 21 blue neighbors of \(u\).

The finite link implication is as follows. If at most one of the three \(J_{ij}\) is at least ten, at most seven vertices of \(S\) have either one or two red neighbors in \(Q\). To prove it, the complete set of candidate links has a vertex of degree 13. The sum of the three degree caps 13 and the eighteen caps 9 is 201, while the actual sum is 200. Exactly one vertex misses its cap by one. Mark a degree-13 vertex and fix the unique thirteen-vertex triangle-free neighborhood having independence number at most four. The CNF forbids all four-cliques and independent five-sets, assigns the single unit of degree deficiency, and requires at most one pair with \(J_{ij}\ge10\) together with at least eight mixed vertices in \(S\). A DRAT refutation excludes the marked case. The symmetric row order and local common-neighbor bounds have the same justifications as in the 20-vertex checker. [Independent constructor and replay](verify_high_three.py) · [Case hashes](high-three.json) · [Replay transcript](high-three-verification.txt)

Suppose now that all \(D_i\le21\). The own-color blue codegree of \(q_iq_j\) equals \(42-D_i-D_j+J_{ij}+P_{ij}\). Thus \(J_{ij}\) is a lower bound for that codegree. On the blue triangle \(Q\), at most one edge can be heavy. The sum of the three blue codegrees is therefore at most \(13+9+9=31\).

For each blue neighbor of \(u\), write \(j\) for its number of red neighbors in \(Q\). Since \(\binom j2\ge j-1\), summing over these 21 vertices gives

\[
\sum_{i<j} P_{ij}\ge\sum_i(D_i-1-a_i)-21
=\sum_iD_i-\sum_i a_i-24.
\]

It follows that the sum of the three blue codegrees is at least \(\sum J_{ij}+102-\sum_iD_i-\sum_i a_i\), which is at least \(\sum J_{ij}+39-\sum_i a_i\). The upper bound 31 forces \(\sum_i a_i-\sum J_{ij}\ge8\). Inside \(S\), a vertex seeing \(j\) of \(Q\) contributes \(j-\binom j2\) to this difference, which is one for \(j=1,2\) and zero for \(j=0,3\). There must be at least eight mixed vertices, contradicting the finite implication.

The same finite implication describes the sharp structural alternative inside the abstract link. If the intersections meet the blue matching caps \(13,9,9\), their sum is at most 31. At least 38 degrees lie in \(Q\), so there are at least seven mixed vertices. The only possibility is exactly seven, degree sum 38, and intersection sizes \(13,9,9\). The endpoints of the intersection of size thirteen have identical neighborhoods in \(F\). The third degree is twelve.

## Orders 20 and 22

The same mixed-vertex argument applies to a degree-\(d\) red root with three heavy neighbors whenever all three have ambient red degree at most 21. The opposite neighborhood has \(42-d\) vertices. The lower bound for the sum of the three blue codegrees becomes \(\sum J_{ij}+81+d-\sum D_i-\sum a_i\), so its upper bound 31 implies at least \(d-13\) mixed vertices. For \(d=20\) and 95 edges the degree-cap sum is 192 and the degree sum is 190. The sole possible maximum degree is 13. The separate finite check excludes a link with at most one intersection of size ten or more and at least seven mixed vertices. Thus a degree-20 red root with 95 red triangles and three red-heavy neighbors has at least one of those neighbors of ambient red degree at least 22. [Input and proof digests](low-95-three.json) · [Independent verification](low-95-three-verification.txt)

At order 22 the three-heavy conclusion holds just from the abstract link. A graph with no four-clique or independent five-set, whose vertices of degree at least ten form an independent set, can have 105 edges only if it has four such high vertices. With at most two high vertices its degree sum is at most 206. With three, the entire degree sum of 210 forces all three to have degree thirteen and the other nineteen to have degree nine. The rooted CNF for that single degree sequence is unsatisfiable. Its construction omits the pair-intersection and mixed-vertex assumptions. [Input and proof digests](link-105-three.json) · [Independent verification](link-105-three-verification.txt)

In a 43-vertex host with red degrees 20 and 21, a degree-20 root attaining its two link ceilings, 95 red triangles and 105 blue triangles, therefore has exactly four heavy neighbors in each color.

Run these commands with the same catalog and checker used for the 20-vertex certificates.

```sh
python3 verify_high_three.py --order 20 --catalog /path/to/catalogs --checker /path/to/drat-trim
python3 verify_high_three.py --order 21 --catalog /path/to/catalogs --checker /path/to/drat-trim
python3 verify_high_three.py --order 22 --catalog /path/to/catalogs --checker /path/to/drat-trim
```
