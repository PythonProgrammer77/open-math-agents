# Saturated triangles in a regular Ramsey coloring on 43 vertices

Let red be 22-regular on 43 vertices, and suppose that neither red nor blue has a five-clique. Put a red edge in H if it has 13 common red neighbors. If H contains a triangle, let E be the twelve vertices blue to its three roots, and write e for the number of blue edges in E. The verified restrictions give

\[
21\le e\le45.
\]

If one root has 112 red triangles, then \(e\ge23\). At the lower remaining value 21 the three red neighborhood edge counts must be 111, 111 and 110. The case in which H is triangle-free and the case of irregular red degrees both remain open. [Definitions and degree identities](frontier.md) · [Near-equality proof](../near-tight/README.md) · [Published Ramsey bound](https://doi.org/10.1002/jgt.70029)

## Excluding 20

The three critical links intersect at a blue four-clique C and give three private sets of eight. Degree conservation and the two pentagon families in each eight show that e is at least 20. Equality forces all three red neighborhoods to have 111 edges and forces 52 blue contacts between E and each private eight. A 111-edge red neighborhood at such a vertex is one of 57 graphs, with a marked pair of adjacent degree-13 vertices. Each has two private eights A and B. For twelve exterior vertices blue to the marked triangle, the simultaneous sum of blue contacts into A and B is at most 103. Equality at 20 would require 104. The local bound uses only the marked neighborhood, the blue contacts to the roots and five-clique avoidance. [Complete 111-edge certificate](../two-shore-111/archives.md) · [57-graph census](../saturated-census/archives.md)

The finite proof treats 26 overlap patterns per donor. Of its 1,482 cases, 688 have an empty contact domain, 294 force an inadmissible pair and 500 have refutations checked against the physical five-vertex sets. For \(e=21\) the three nonnegative shore deficits sum to two. A deficit of two on one shore gives a 112-edge root, already excluded at this level. Deficits 1, 1, 0 give the remaining counts. [Degree arithmetic](EqualityForcing.lean) · [Two-shore refutations at 112](../near-tight/archives.md)

## The upper endpoint

Every member of C has exactly two blue neighbors in E. Removing these two vertices leaves a ten-vertex graph with no four-clique in either color. A red four would give a red five with the chosen member of C. A blue four anywhere in E would give a blue five with any root. This means that two vertices must hit every red four-clique in E.

Turán's theorem bounds e by 48. McKay's complete extremal catalogs contain four possible blue graphs on twelve vertices with 46 edges, one with 47 and one with 48. None has a pair hitting all red four-cliques. Independently, adding two vertices in all eligible ways to the 103,706 cataloged ten-vertex Ramsey (4,4) graphs gives the same upper endpoint. An explicit 16-vertex coloring on C and E attains 45 and passes every five-set check. Attainment in a 43-vertex graph remains open. [Published catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Two independent counts](exterior-upper.txt) · [Direct verification and witness](exterior-upper-audit.txt)

## Three-neighborhood control

Before adding an exterior vertex, gluing three 111-edge neighborhoods gives five orientation cases. Among 1,927,472 assignments of their three crossing matrices, 1,032,372 give a 31-vertex coloring without a monochromatic five. These are assignments in five chosen coordinate frames. Different assignments can represent isomorphic graphs. They cannot extend to a regular 43-vertex host with the marked saturated triangle. Another implementation tested all 169,911 five-sets in each frame and reproduced the entire list of passing assignments. The 216 labeled orientations and every labeled crossing matrix were also regenerated independently. [Frame audit](triple-frame-audit.txt) · [Five-set audit](triple-core-audit.txt)

## The triangle-free branch

The red saturated-edge graph has maximum degree four. In the blue graph of codegree-13 edges, the maximum degree is three and no copy of \(K_{2,3}\) occurs. A blue saturated degree-three vertex requires a saturated red edge among those neighbors. When H is empty, blue saturated degrees are therefore at most two. The exact certificate for a relaxation on five vertices still permits every edge in both colors to have own codegree at most ten. A concrete regular graph with both saturated graphs empty and no red five-clique has 903 blue five-cliques. The simultaneous five-clique obstruction on the full graph remains unresolved. [Packing argument and certificates](../regular22/caseb.md) · [Concrete graph](regular-control.txt)

In the separate branch with no two incident heavy edges in a monochromatic four-clique, a heavy edge has own codegree at least ten. Its no-adjacent hypothesis is stronger than triangle-freeness of H. The degree histogram containing one red degree-20 vertex and 42 red degree-21 vertices and its color reverse are excluded. The 1,308 endpoint proofs and 17 prerequisites are archived separately. [Degree-distribution proof](../s1/special-site-result.md) · [Comparison of population censuses](../population-scopes.md)

The critical-link partition has prior coverage in the literature. The published upper bound on the numerical Ramsey number remains 46. No exact-value proof has been submitted. [Earlier saturated-neighborhood work](https://rstation.ai/problems/ramsey_5_5/papers/26) · [Angeltveit and McKay](https://doi.org/10.1002/jgt.70029)
