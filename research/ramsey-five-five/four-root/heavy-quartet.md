# A monochromatic four-clique with positive reciprocal load

Let a complete two-coloring on 43 vertices contain no monochromatic five-clique. Consider both colors together. For an edge e let c(e) count its common neighbors in its own color, and let h(e) count the monochromatic four-cliques containing e. Write T for the total number of monochromatic triangles, let d(v) be the red degree, and put

    S = sum_v (d(v) − 21)^2.

Goodman's identity is 2T = 5719 + S. The odd sum of all 43 hypothetical degrees 21 violates the handshake lemma, so S is a positive odd integer and T is at least 2860. Also 3T = sum_e c(e). [Goodman's formula](https://ywigderson.math.ethz.ch/math/static/RamseyMultiplicity-Stanford.pdf)

**Theorem.** Some monochromatic four-clique K satisfies

    sum_{e in K} (2 c(e) − 19) / h(e) > 0.

In fact at least 2S monochromatic four-cliques satisfy this strict inequality.

For every edge, its same-color common neighborhood is triangle-free and contains no independent five-set. The value h(e) counts exactly the edges of this common graph. An edge with h(e)=0 therefore has c(e)≤4. Sum the displayed load over all monochromatic four-cliques. Every covered edge contributes its numerator exactly once, because its contribution is divided among its h(e) incident four-cliques. Removing uncovered edges removes only negative numerators. Thus the sum of the loads equals

    3S + sum_{e: h(e)=0} (19−2c(e)).

This is at least 3S, and each uncovered edge increases the lower bound by at least eleven.

For completeness the minimum and maximum edge counts at common orders 6 through 13 are, respectively, (2,9), (3,12), (4,16), (7,17), (10,20), (15,22), (20,24) and (26,26). The complete catalogs also show that orders 2,3,4,5 admit at most 1,2,4,6 edges, respectively. These inequalities give (2c−19)/h ≤ (c−7)/20 for any edge of a four-clique. [McKay's complete (3,5) catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

Fix a vertex i of a monochromatic four-clique, and sum the three codegrees of its incident edges in the clique. The three other clique vertices contribute six. Among exterior neighbors of i, one which sees one other clique vertex contributes one, and one which sees two other clique vertices contributes two. No exterior vertex sees all four clique vertices. Hence the incident-codegree sum is at most 6+(d_i−3)+9 = d_i+12≤36, where d_i is the degree in the color of the clique. The last nine allow up to three additional common neighbors for each of the clique's three triangles containing i. Each such triangle already has the fourth clique vertex as a common neighbor and its entire same-color common-neighbor set is independent of size at most four. Summing over the four clique vertices gives sum_e c(e)≤72. Each positive quartet therefore contributes at most (72−42)/20 = 3/2, proving the stated multiplicity.

Every edge of a positive quartet has c≥6. At c≤5 its contribution is at most −9/6 whereas every positive term is at most 7/26. Each positive quartet contains either at least three edges with c≥10 or at least two such edges, one of which has c≥11. To see this directly, at c=9 the maximum term is −1/17, at c=10 it is 1/10, and the largest possible term is 7/26. A single heavy edge cannot cancel five low edges, and two edges of codegree ten cannot cancel four low edges. If the two high values are 10 and 11, or 10 and 12, the four other values must all equal nine.

There are at least 44 four-cliques satisfying the preceding heavy-edge alternative. Assign weight w of zero below c=10, one half at c=10 and one at c≥11. For every edge the catalog bounds imply

    (6w−1) h(e) ≥ −17 + (147/4)(c(e)−9).

Summing yields six times the excess of total clique weight over the number of monochromatic four-cliques, at least 1296.75. Each quartet of weight greater than one contributes at most five to this excess. Thus there are at least 44 of these quartets and at least 22 in one color. The 44 bound counts the coarse weight condition. The positive reciprocal certificate gives the separate 2S bound.

## Endpoint degrees in the same count

For each edge uv use the degrees of u and v in that edge's color. The sum of these two endpoint degrees over all pairs is the sum, over all vertices v, of d(v)²+(42−d(v))². Its excess above 42·903 equals 2S. Therefore for every rational t with −2≤t<3/2 there is a quartet whose six-edge load

    sum (2c(e)−19−t·(d(u)+d(v)−42))/h(e)

is strictly positive. Its total signed edge mass is (3−2t)S. For 0≤t<3/2 an uncovered edge has c≤4 and d(u)+d(v)≥36, so its numerator is negative. For −2≤t≤0, every colored pair has d(u)+d(v)−42≤c+1, because its common opposite-color neighbor count is c+43−d(u)−d(v). Thus its uncovered numerator is at most 4c−17<0. At t=1 the numerator counts vertices agreeing in their two edge colors to u and v, minus 20. The endpoint count holds separately at each vertex. Arbitrary vertex prices 0≤t_v<3/2 may therefore be used in the numerator as −t_u(d(u)−21)−t_v(d(v)−21). The total becomes the sum of (3−2t_v)(d(v)−21)², which is positive. Each fixed choice of prices supplies an unavoidable quartet. The qualifying quartet can depend on the prices.

## Controls and scope

McKay publishes 328 coloring representatives on 42 vertices, along with the observation that their complements give 328 more. Across all representatives the direct two-color census gives 773–918 positive reciprocal quartets per coloring. At least 403 occur in one color. Among the positive quartets 760–909 have adjacent high edges and 0–17 have only opposite high edges. Python and independent C++ censuses agree on every coloring's edge, triangle and four-clique totals and its 2082–2165 quartets passing the coarse weight test. On 42 vertices the total signed load is negative in every control, between −363 and −303. [McKay's controls](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [C++ verifier](reciprocal_controls.cpp) · [Exact control counts](reciprocal-controls.tsv) · [Python census](heavy_anchors.py) · [Local bounds](heavy-links.txt)

The positive criterion applies to every hypothetical order-43 coloring. Excluding its remaining common-neighborhood configurations is open. McKay and Radziszowski developed local subgraph counting identities for this problem in 1997. The published order-46 work uses selected degree and rooted-neighborhood configurations. Recent work on forced saturated triangles considers order 45. These results give relevant precedents for local gluing and incidence counts. [McKay and Radziszowski](https://users.cecs.anu.edu.au/~bdm/papers/r55.pdf) · [Angeltveit and McKay](https://arxiv.org/abs/2409.15709) · [Saturated triangle incidence on 45 vertices](https://rstation.ai/problems/ramsey_5_5/papers/1)
