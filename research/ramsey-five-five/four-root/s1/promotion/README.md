# Four receiver degrees at a 95-edge neighborhood

In a red/blue coloring of the complete graph on 43 vertices without a monochromatic five-clique, call an edge heavy if it has at least ten common neighbors of its own color. Suppose no monochromatic four-clique has two incident heavy edges. If a red-degree-20 vertex belongs to at least 95 red triangles, one of its red-heavy neighbors has ambient red degree at least 22. The colors can be exchanged.

This extends the four-receiver finite result in the separate single-exception archive. Its 95-edge conclusion for four receivers of degree exactly 21 uses 1,308 DRAT certificates and the simple tip inequalities. That archive also supplies the prior order-20 bound of 96, the upward-receiver theorem at 96, and the upward-receiver theorem at 95 with three heavy neighbors. The present proof handles four receivers each of red degree at most 21. It allows all possible ambient degrees elsewhere.

## Enlarging the outside rows

Let the root be z and let Q be its four red-heavy neighbors. They form a blue clique by the no-adjacent assumption and the minimum-degree statement for the common link of a heavy edge. Write A for the 16 other red neighbors of z and B for its 22 blue neighbors. For a member of A or B, its mask is the set of its red neighbors in Q. Every mask is nonempty. At most three singleton masks can have any given bit, since the complementary blue triple of Q has a common neighborhood which is a red clique of order at most four and already contains the remaining tip of Q.

Assume each q in Q has red degree at most 21. Its h neighbors in A give its red codegree with z, so h is at least 10. Write R(q) for the members of B red-adjacent to q. The degree bound gives |R(q)| ≤ 20−h ≤ 10. Let M consist of the vertices of B whose mask has size at least two. At most 12 vertices have singleton masks, and B has order 22, so |M| ≥ 10. For each q independently choose extra members of M outside R(q) until its row contains exactly 20−h vertices. This is possible since |R(q) ∪ M| ≥ 10. All new bits land in columns already of size at least two, so every singleton mask, and its individual bit, stays fixed.

For a blue edge ij in Q, the common blue neighborhood consists of the other two tips and the vertices of A or B whose masks avoid i and j. Thus each blue codegree only decreases as entries are added. The upper bound of 13 persists. The edges of Q that are heavy afterwards form a submatching of the original matching. The two tip inequalities

```text
c_ij ≤ 10 + s_k    and    c_ij ≤ 10 + s_l
```

also persist, since the individual singleton counts s_k and s_l are fixed. The ordinary enumeration's lower codegree range poses no extra requirement. In the promoted table P is at least 46, the total number of singleton masks is at least 10, and at most six can sit on bits i and j. Hence every blue book contains at least two tips and four singleton vertices.

All edges inside the root's red neighborhood stay fixed. The preceding finite result excludes precisely such a red source together with an ordinary-degree projected table satisfying these upper bounds and tip inequalities. It only uses the mask multiplicities in B. The construction therefore contradicts the finite result without needing to realize any of its changed bits as a new coloring of the whole graph. This distinction matters because an artificial flip could form a red five-clique in B and the finite exclusion does not use edges there.

The sum of the 20 red-neighborhood degrees is at least 190. Each heavy degree is at most 13 and every other degree at most nine, so there are at least three heavy neighbors. There are at most four by independence. The separate three-heavy result handles the third neighbor count and the 96-edge result handles the upper endpoint. This proves the stated implication.

## Independent finite check of the transfer

For the four-heavy 95-edge case let δ_i=21−d_R(q_i), Δ=Σδ_i, and P be the total number of red edges from Q to A. Then P≥46. Put k=48−P. Write a_j and b_j for the mask counts of weight j in A and B. Counting weights on B gives b₁=12−k+Δ+b₃+2b₄. All singleton masks together number at most 12, so Δ≤k≤2 under the assumed upper bounds on the four degrees. The nonzero receiver deficits to check are exactly the rows below. Source counts preserve the labels of the deficient tips up to permutations among equal degrees.

| P | Nonzero deficits | Joint table orbits | Source orbits | Joint orbits passing both tip inequalities |
|---|---|---:|---:|---:|
| 47 | 1 | 87 | 62 | 87 |
| 46 | 1 | 4,720 | 1,180 | 2,645 |
| 46 | 2 | 67 | 47 | 67 |
| 46 | 1, 1 | 139 | 98 | 139 |

The first enumeration starts with the six blue codegrees. The multiplicity of the mask with exactly the complementary two bits is its pair's blue codegree minus two tips and the singletons at those complementary bits. Each bit i is absent from exactly 18+δ_i of the 39 vertices outside Q, which determines the triple masks. The full mask follows by subtraction, including z. Every candidate total table is split between A and B. The vertices of A with at least three bits have triangle-free red graph, since any three such masks share a bit and a red triangle would give a red four-clique inside the neighborhood of z. They have no independent five-set, so a₃+a₄≤13 by R(3,5)=14. In the enumerator this gives a₄≥3−k+a₁. Its lower bound on the sum of the six blue codegrees is 61−2k+2Δ. Indeed that sum is 58−k+2Δ+a₁+b₃+3b₄+a₄, and is at most 62 by the heavy matching.

The second enumeration starts with all ordinary tables and deletes bits in every possible sequence compatible with the deficits. It only removes a bit from a mask of weight at least three, preserving every singleton. It tests the blue bounds again. The two resulting sets agree exactly in each row. The verifier then constructs a promoted image for all 5,013 tables and checks its membership in the previously certified ordinary table set.

An earlier 13-certificate result already gives total receiver degree at least 83 and hence independently rules out the two rows with total deficit two. The promotion proof and the two counts above do not use that result. This distinction attributes the extra exclusion to the cases with a single deficient tip and no degree above 21.

## Consequence for two adjacent degree classes

Suppose the only red degrees are 20 and 21, with 2r vertices of degree 21. All degree-20 vertices now have at most 94 red triangles and at most 105 blue triangles. Write s_v for the number of red degree-21 neighbors of v. Summing red incidences on its two neighborhoods gives t_R+t_B=201+s_v−r at degree 20 and 200+s_v−r at degree 21. The latter has t_R+t_B≤200 using the two 21-vertex local bounds. Thus r−s_v≥2 at each degree-20 vertex and r−s_v≥0 elsewhere. The sum is 43r−21·2r=r. For k=43−2r degree-20 vertices this yields 2k≤r, 2r≥36 and k≤7. Each degree-20 vertex has at least (k+1)/2 red neighbors among the k. In particular three exceptional vertices must form a red triangle; five exceptional vertices induce a red graph whose missing edges are a nonempty matching. The order-21 bound of 100 for independent high vertices is a separate previously certified input to this two-class corollary.

## Reproduction

The general finset promotion, the capacity, the inherited inequalities and the two class bounds are checked in Lean 4.33.1. The graph link exclusion uses the preceding certificate archive, whose SHA-256 manifest is `68b87945cc1ca45a5fd112d9891916ebf2249436b25dd4b58b3ed2e213f729b4`. The file `basis/all_masks.py` is the unchanged ordinary-table generator from that archive. The optional program below independently regenerates the ordinary masks and checks the two deficient-table enumerations.

```sh
python3 verify_profiles.py --source basis > replay.txt
cmp replay.txt verified-profiles.txt
python3 check_lean.py
```

Set `RAMSEY_LEAN_PROJECT` to the Lean project carrying the pinned Mathlib packages and `LEAN` to the matching compiler if the defaults differ. No fresh SAT search is needed for this extension.
