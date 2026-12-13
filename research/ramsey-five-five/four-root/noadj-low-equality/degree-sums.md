# Ambient degree sums at a four-heavy degree-20 root

In the 43-vertex branch without adjacent heavy edges in a monochromatic four-clique, let \(u\) have red degree 20 and four red-heavy neighbors \(Q\). Write \(D=\sum_{q\in Q}d_R(q)\) and \(t=e(N_R(u))\). If \(t=95\), then \(D\ge83\). If \(t=96\), then \(D\ge86\). The four-heavy hypothesis follows automatically at 96 from the separate three-heavy edge bound. These conclusions allow all individual ambient degrees permitted in the branch.

The four vertices in \(Q\) form a blue clique. With \(n_j\) the number of other vertices joined in red to exactly \(j\) of \(Q\), there are two degree bounds. Counting red incidences gives \(n_3+2n_4=D-78+n_1\le D-66\), since \(n_0=0\) and \(n_1\le12\). Within \(Q\) its heavy blue edges form a matching. The six blue codegrees therefore sum to at most \(2\cdot13+4\cdot9=62\). They also sum to \(12+3n_1+n_2\). Combining the identities gives \(n_1+n_4\le D-67\).

Write \(S=N_R(u)\setminus Q\), of size 16. In the red link of \(u\) the vertices of \(S\) have degree at most nine, so at least \(2t-144\) edges join \(S\) to \(Q\). The root consumes two units of \(n_3+2n_4\). Hence \(S\) sends at most \(32+D-68=D-36\) such edges and \(D\ge2t-108\), giving the preliminary thresholds 82 and 84. If equality holds then each vertex of \(S\) has red-link degree nine and sees at least two of \(Q\). Also \(n_1=12\), so the second clique bound gives \(n_4\le D-79\). As \(u\) is counted in \(n_4\), at most \(D-80\) vertices of \(S\) see all four of \(Q\).

At \(t=95,D=82\), the sum of the four heavy red-link degrees is 46 and at most two vertices of \(S\) can be adjacent to the entire heavy quartet. The root of maximum degree in \(Q\) has degree 12 or 13. For all 13 possible complete small neighborhood donors the finite refutation rules out the resulting link. The check only requires the marked donor, a 46-edge cut, degree nine and at least two heavy contacts at each light vertex, and at most two full rows. [Constructor](verify_low_equality.py) · [95-edge hashes](manifest-95.json) · [Replay](verification-95.txt)

At \(t=96,D=84\), the sum of the heavy red-link degrees is 48 and at most four vertices of \(S\) can be adjacent to all four of \(Q\). The independently certified twin property says that all four heavy red-link degrees equal 12 and every vertex has an identical heavy row partner. No three rows can coincide, since any one such row misses four vertices of \(S\), all of which must see at least two of \(Q\). There are therefore two pairs of identical rows. Their four-vertex missed sets are disjoint, leaving eight vertices in \(S\) adjacent to all four. This contradicts the bound of four. [Twin property and its independent verification](README.md)

It remains to exclude \(t=96,D=85\). Write \(A\) for the number of \(Q\)-to-\(S\) red edges, \(s_1,s_4\) for the numbers of vertices of \(S\) with that many red contacts to \(Q\), and \(s_{3,i}\) for the vertices in \(S\) with three red contacts including \(q_i\). The 22 blue neighbors of \(u\) send \(D-4-A\) edges to \(Q\). Each has at least one red contact, so at least \(48+A-D\) of them are singleton rows. It follows from \(n_1\le12\) and \(n_1+n_4\le D-67\) that
\[
A+s_1\le49,\qquad A+s_1+s_4\le54.
\]

There is also an individual bound \(s_{3,i}+2s_4\le D+d_R(q_i)-91\le17\). To see it, let \(J_{ij}\) and \(P_{ij}\) be the numbers of common red neighbors of \(q_i,q_j\) in \(S\) and in the blue neighborhood of \(u\), respectively. Their ambient blue codegree is \(42-d_R(q_i)-d_R(q_j)+J_{ij}+P_{ij}\). The three such codegrees incident to \(q_i\) sum to at most 31. If \(a_i\) is the number of neighbors of \(q_i\) in \(S\), and \(s_{1,i}\) the number seeing only \(q_i\), then
\[
\sum_{j\ne i}P_{ij}\ge d_R(q_i)-4-a_i+s_{1,i},\qquad
\sum_{j\ne i}J_{ij}-a_i+s_{1,i}=s_{3,i}+2s_4.
\]
The first inequality uses the at most \(3-s_{1,i}\) singleton rows at \(q_i\) outside \(F\). The last step uses the separate order-24 catalog result that all ambient degrees in this branch are at most 23.

The degree sum of \(S\) in \(F\) is \(192-A\), giving \(A\ge48\). At \(A=48\) every light vertex has degree nine. At \(A=49\) one has degree eight and the other fifteen have degree nine. A maximum red-link degree of twelve allows only \(A=48\), with twelve possible small neighborhood donors. At maximum degree thirteen the unique small donor gives one case for each value of \(A\). All fourteen CNFs with the displayed inequalities are unsatisfiable. [Constructor](verify_degree_sum.py) · [Digests](sum-85.json) · [Independent replay](sum-85-verification.txt)

An additional quartet inequality follows from the degrees of the opposite pair within each blue common-neighbor link. Write \(b_i\) for the total number of exterior singleton rows at \(q_i\). An edge \(q_iq_j\) of blue codegree \(c\) has a triangle-free common-neighbor graph with independence number at most four. Its opposite roots \(q_k,q_\ell\) have degrees \(1+b_\ell\) and \(1+b_k\) in that graph. Every vertex in it has degree at least \(c-9\). Consequently \(c\le10+\min(b_k,b_\ell)\). Covering the heavy edges of \(Q\) by a perfect matching and applying these two improved caps gives
\[
n_4+\lceil n_1/2\rceil\le D-73.
\]
Indeed the two matching caps together lose at least \(\lceil(12-n_1)/2\rceil\) from 26, and the four light edges each have codegree at most nine.

For the 95-edge replay, add the target option to the existing command.

```sh
python3 verify_low_equality.py --target 95 --catalog /path/to/catalogs --checker /path/to/drat-trim
python3 verify_degree_sum.py --catalog /path/to/catalogs --checker /path/to/drat-trim
```
