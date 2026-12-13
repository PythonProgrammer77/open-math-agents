# A second unavoidable four-clique at order 43

**Theorem.** Every two-coloring of the complete graph on 43 vertices avoiding a monochromatic five-clique has a monochromatic four-clique with at least one of the following properties.

* Two adjacent edges each have at least ten common neighbors in their color.
* Two opposite edges each have at least ten common neighbors in their color, and one has at least twelve.

This dichotomy and the reciprocal-score theorem can select different cliques. Their simultaneous existence provides two constraints on the same graph. The argument below uses the complete small (3,5) catalogs and has no dependence on the preprint concerning degree-24 vertices. [Ramsey catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

## Proof

Write c for an edge's own-color codegree. Call c≥10 heavy, call c=10 or 11 small, and call c=12 or 13 large. The upper bound 13 follows from R(3,5)=14. Assume both configurations in the theorem are absent. At any vertex u, its heavy neighbors of one color form an independent set in that color. Indeed, if uv and uw are heavy red and vw is red, w lies in the common red link of uv. That triangle-free link has at least ten vertices and no independent five. The nonneighbors of w in the link form a (3,4) graph of size at most eight, so w has a neighbor in the link. The resulting red four-clique contains the two adjacent heavy edges. Consequently each of the 86 vertex-color choices has at most four heavy neighbors. The total number H of heavy edges is at most 172.

Let S=Σ(d(v)−21)², let E count even-codegree edges across both colors, and let A=Σ_e(2c(e)−19). Goodman gives A=3S, and S is a positive odd integer. At any vertex, the sum of its incident codegrees within either color is twice the number of triangles there in that color. Every odd-degree vertex therefore needs at least one even-codegree incident edge in each color. At most S vertices have even degree, because each even degree contributes at least one to S. Counting both colors gives E≥43−S. [Parity lemmas](EvenCodegrees.lean)

For an edge of codegree c, take its common-neighbor graph J. Every edge xy of J is the opposite edge of a monochromatic four-clique containing the original edge. Assign that incidence a charge from the supplied table, indexed by the category of c and the unordered J-degrees of x,y. The values in the file are integers scaled by 120. In actual charge units the link inequalities are

$$\sum_{xy\in E(J)}\gamma(c,\deg_J x,\deg_J y)
\ \ge\ 43(2c-19)+42\mathbf1_{c\text{ even}}+7-48\mathbf1_{c\ge10}.$$

Every unwanted four-clique has total charge at most zero. To check this, assign the four triangle common-neighbor counts independently from 1 to 4. For edge ij the degrees of the opposite roots in its link are the common-neighbor counts of its two incident root triangles. Allow zero or one heavy edge, or two opposite heavy edges both of codegree at most 11. Ignore a label only if it occurs on no catalog edge. The two finite checks cover 1,030 graphs including orders 0 through 13 and 5,011 admissible labeled unwanted four-clique patterns. [Integer prices](matching-charges.json) · [Independent verifier](verify_matching_bound.py) · [Outputs](matching-audit.txt)

Sum the charges over incidences in the two orders. The inequalities yield

$$129S+42E\ \le\ -7\cdot903+48H\ \le\ 1935.$$

Together with E≥43−S this gives 87S≤129 and hence S=1. There are then 2,860 monochromatic triangles and the sum of all edge codegrees is 8,580. The number of odd-codegree edges is even, so E is odd. Since E≥42, E≥43. Both inequalities above must be equalities. In particular E=43, H=172, every vertex has four heavy neighbors in each color, and every edge and every four-clique used a tight certificate row.

The finite verifier also reads off all tight categories. The only low codegree is 9. The heavy edges of each monochromatic four-clique consist of a single 12, a single 13, a pair (10,11), or a pair (11,11). Any pair here consists of opposite edges. The 381 labeled tight rows are included in the verifier totals.

Let x_j be the number of edges with codegree j for j=10,11,12,13. We now know x10+x12=43 and x11+x13=129. Counting excess above 9 gives x10+2x11+3x12+4x13 = 8580−9·903 = 453. These equations imply x12+x13=76, so the whole graph has **152 incidences with large edges**.

Now fix an ordinary vertex u: its degree in each color is 21, since S=1 gives just one exceptional vertex. Its four red-heavy neighbors form an independent set. Suppose v and w are two such neighbors with uv small and uw large. Within the red neighborhood of u, the neighbor sets of v and w have sizes at least 10 and 12. They both lie among the 17 neighbors outside the heavy four, so they have at least five vertices in common. If xy is a red edge in that intersection, the four-clique uvxy needs a heavy edge opposite its small edge uv. Thus xy is heavy. In the four-clique uwxy, the large edge uw must be alone, so xy is low. Hence the intersection is an independent set of at least five, a contradiction. The four red-heavy edges at u are therefore all small or all large. The same conclusion holds in blue.

Exchange the colors so the exceptional vertex z has red degree 20. There are 451 red edges. At an ordinary u, the red and blue triangle counts through u sum to

$$\binom{21}{2}-451+\sum_{w\in N_R(u)}d_R(w)
=200-\mathbf1_{uz\text{ red}}.$$

For the identity, count red edges between the red and blue neighborhoods of u from the red side, then subtract the red edges inside its blue neighborhood from all pairs on that side. The eight heavy edges at u consequently contribute either 20 or 22 units above the baseline 9, since each incident triangle contributes to two codegrees. Eight small edges contribute at most 16. Thus at least one complete group of four at every ordinary u is large. The 42 ordinary vertices already require at least 168 large incidences, exceeding the available 152. This proves the theorem.

## Size of the associated two-link starts

McKay's complete order-10 through order-13 (3,5) catalogs supply 313, 105, 12 and 1 graphs. Their numbers of distinct marked-edge types, allowing automorphisms, are 3,195, 1,271, 89 and 1. The opposite case permits seven unordered size pairs. Taking an unordered pair of marked links with at least one order-12 or order-13 member yields **406,035** abstract starts, before testing crossings or the other two root degrees. The two links are disjoint because a common vertex would make a five-clique. Their distinguished edges supply the opposite root pairs.

For adjacent heavy edges the two links have a common independent set of size 1 through 4, the common neighborhood of their triangle. Mark a vertex in each link, match its neighbors to the neighbors of the other mark, and quotient by their pointed automorphisms and exchange of the two links. There are **12,859,916** abstract starts. Marking a selected fourth vertex in the shared independent set gives **44,731,309**. A second calculation uses Burnside's lemma on unordered pairs of labeled links and reproduces the counts. These are template counts, separate from the 15-cell population counts and the unknown global graph completions. [Enumeration](marked_frames.py) · [Independent orbit formula](burnside_frames.py) · [Totals](marked-frames-audit.txt)

Earlier papers established two-root gluing, codegree bounds and order-45 saturated-triangle restrictions. A priority search located no previous instance of this particular order-43 dichotomy. The argument leaves both displayed extension families unresolved. [2018 gluing](https://arxiv.org/pdf/1703.08768) · [Later gluing](https://arxiv.org/html/2409.15709v2) · [Saturated triangle incidence](https://rstation.ai/problems/ramsey_5_5/papers/1)
