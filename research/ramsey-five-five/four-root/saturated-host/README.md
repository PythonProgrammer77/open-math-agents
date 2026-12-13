# A sharp order-33 bound from the unique 112-edge neighborhood

A coloring is *clean* if neither color contains a five-clique. A red edge is *saturated* if it has 13 common red neighbors. For a red triangle with vertices \(x_0,x_1,x_2\), write \(t_i\) for the number of red edges induced by the red neighborhood of \(x_i\).

**Sharp order bound.** In a clean coloring with all three edges of the triangle saturated, all three red root degrees 22, and \((t_0,t_1,t_2)=(112,111,111)\) up to permutation, the host has at most **33 vertices**. The graph `sharp-33.g6` attains the bound. The format uses red edges and the three marked roots have labels 0, 1 and 2. With local counts \((112,112,111)\), the sharp host order is **31**. The triple \((112,112,112)\) is impossible.

**Four-vertex degree bound.** In a clean 43-vertex coloring, suppose a saturated red triangle has two roots of red degree 22 with \(t=112\). Its four common red neighbors form a set \(C\) satisfying

\[
\sum_{c\in C}d_R(c)\le 86.
\]

The third root can have any feasible host degree. In particular a 22-regular red host permits at most one 112-edge neighborhood at a saturated red triangle.

**Complementary deficit.** In a 22-regular, clean, 43-vertex host, let \(E\) be the 12 vertices blue to all three vertices of a saturated red triangle. Then

\[
e_B(E)=353-\sum_i t_i\ge20.
\]

At each of its three roots \(t_R+t_B=201\), so the unique 112-edge red neighborhood is forced exactly when its blue neighborhood has 89 edges. The lower bound 20 is a necessary condition for a regular 43-vertex host.

## Why the neighborhood is forced

Every saturated red edge has the unique Ramsey (3,5) graph on 13 vertices for its common red link. Denote this four-regular graph by \(P\). For a saturated red triangle the intersection of its three red neighborhoods is the four neighbors of a tip in \(P\). They form the independent set \(C\). For each \(i\), the set \(P_i\) of eight vertices red to both of the other tips and blue to \(x_i\) completes \(C\cup\{x_i\}\) to a copy of \(P\). Together these sets and the roots form a 31-vertex core. Each root has 22 red neighbors already in the core.

The preceding exact order-22 neighborhood census gives the unique Ramsey (4,5) graph with 112 edges and adjacent vertices of degree 13, and all 57 such graphs with 111 edges. Both small catalogs are included here. The preceding full verification package has SHA-256 `327d408bc44b70b76608f159142f675902afac347b73df5095e39a4aae5e0ff7`. The present verification reconstructs every crossing matrix it needs from those ordinary unmarked graphs. The donor \(P\) is also included. [McKay's Ramsey graph collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The rooted donor stabilizer acts on \(C\) as the cyclic group \(H=C_4\). The six orientations of a rooted donor are the cosets of \(H\) in \(S_4\). The 112-edge graph occurs only at the `0321` alignment. Each orientation has a unique partner yielding that alignment, namely the other coset in its copy of the normalizer \(N(H)=D_8\). This partner relation is a perfect matching. Three pairwise partnered orientations are impossible. Two 112-edge neighborhoods in one triangle force the third alignment to be `0123`. The four labeled crossing matrices of the unique graph per fixed `0321` alignment give 16 joint choices, in three orbits of sizes 4, 8 and 4.

## The order bounds

For \((112,112,111)\), a `0123` alignment has exactly 60 physical 111-edge crossing matrices. Of the 960 normalized combinations with the two 112-edge layers, 720 give a clean core. Every one of the 720 allows zero exterior vertices blue to all three triangle roots. One of the clean cores is in `sharp-31.g6`. The package checks these statements by graph enumeration and independently replays three cardinality SAT refutations.

For \((112,111,111)\), fixing the unique 112-edge neighborhood leaves six positions for the third donor and four labeled matrices for the fixed overlap. Isomorphisms of the actual three-colored partial graphs divide these 24 possibilities into four classes. The only remaining core choices are the two 111-edge layers. Their exact counts and the valid one-vertex extensions are as follows. Here the last column gives the maximum number of pairwise compatible exterior rows in that frame.

| Orbit size | Candidate matrix pairs | Clean cores | Cores permitting one exterior | Maximum exterior |
|---:|---:|---:|---:|---:|
| 8 | 7,560 | 5,056 | 35 | 2 |
| 4 | 3,136 | 2,649 | 73 | 1 |
| 8 | 3,136 | 1,330 | 9 | 1 |
| 4 | 3,136 | 2,649 | 57 | 1 |

Every exterior vertex is blue to all three roots because their red degrees are 22. For a fixed core, its red contacts must avoid every red four-clique and meet every blue four-clique. The exact counter enumerates these rows. Two rows can be joined in red only if their common red contacts contain no red triangle, and analogously in blue. A repeated row admits at most one pair color because one side of its 31 contacts has size at least 16 while a Ramsey (3,5) graph has order at most 13. If it admits a pair color, three copies suffice in the upper-bound test because four copies in that color with a common neighbor in that color would form a five. The verifier checks the common neighbor exists for each such row.

Of the 11,684 clean cores, 174 admit a first exterior vertex and four allow two. The pair-compatibility test forbids three in every core. It provides the order-33 graph with two actual exterior vertices, checked independently for all monochromatic fives, for the three root degrees, and for the three codegrees and local edge counts. Four further SAT proofs exclude three unrestricted exterior vertices directly while constraining the two free local layers to have at least 111 edges. This second route also covers the larger threshold values.

## The four-vertex degree bound

Assume two 112-edge roots have red degree 22 and allow a larger degree at the third root. Each vertex of \(C\) has exactly 12 red neighbors in the 31-core, comprising the three roots and three vertices in each \(P_i\). In a host of order 43, the 12 remaining vertices are blue to both 112-edge roots. Call an exterior vertex uniform if it is red to all four members of \(C\). Counting missing red incidences from \(C\) shows that at least \(\sum_{c\in C}d_R(c)-84\) of the twelve are uniform.

Three uniform exterior vertices could have zero, one or two red contacts to the third root. Three red contacts there would give degree at least 25, exceeding the Ramsey (4,5) neighborhood bound. In each of the three normalized frames, fixing those three possible counts and leaving all other local crossings free gives nine independently reconstructed checked refutations. All three frames admit two uniform vertices. Hence at most two of the twelve are uniform, giving the degree bound.

## The complementary identity

The 31-core has \(\sum_i t_i-78\) red edges. The three pairwise private crossing counts are \(t_i-69\). The remaining fixed red edges comprise three root edges, 12 root-to-common edges, 48 root-to-private edges, 36 common-to-private edges and 30 edges internal to the three private eight-sets. If \(m_R\) is the total number of red edges and the host has order 43 with all three root degrees 22, ordinary degree summation therefore gives

\[
e_B(E)=144+m_R-\sum_{v\in E}d_R(v)-\sum_i t_i.
\]

Under 22-regularity this is \(353-\sum_i t_i\). If \(e_B(E)\le19\) then \(\sum_i t_i\ge334\). The local edge cap is 112. Two 112s are excluded by the four-vertex degree bound. With one 112 the only remaining sum of at least 334 is \(112+111+111\), excluded by the sharp order bound. This proves \(e_B(E)\ge20\).

## Replay and comparison

Run `./verify.sh` in the extracted directory. It requires Python 3.10 or later, a C compiler, and C++20. The runner checks its manifest, compiles the included checkers, and verifies all statements above. The final line starts with `PASS`. The four-vertex degree certificates use only physical five-set clauses. The independent equality route derives the two 111-edge lists from the supplied 57 graphs and checks every possible exterior row and compatible pair. A second route reconstructs the SAT clauses and replays DRAT refutations. The two verification routes start from the same explicitly stated small graph catalogs.

The critical-thirteen neighborhood and the saturated triangle's common-four/private-eight structure appear in earlier work. Angeltveit and McKay developed the general pointed-neighborhood gluing method. Neither cited work reports the order-33 signature or the four-vertex degree cap. The 328 published order-42 graphs and their complements contain no fully saturated monochromatic triangle, so they provide no positive control for this additional hypothesis. The earlier census finds 768 order-22 vertex-color neighborhoods with the required two-edge saturation in those controls. [Saturated neighbourhoods and matching crossings, Section 2](https://rstation.ai/problems/ramsey_5_5/papers/26) · [Angeltveit and McKay, Section 5](https://arxiv.org/html/2409.15709v2) · [McKay's order-42 collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
