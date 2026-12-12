# A maximum cut can prevent the two-colour choice

The pentagon conjecture asks for some homomorphism to the pentagon. Any such homomorphism has an independent set given by the inverse image of the nonadjacent colours 1 and 4. The following construction shows why choosing that independent set from a maximum cut can fail at every girth.

## The obstruction

A length-three walk with identical endpoints in C₅ would be a triangle. In a ring of an odd number of length-three paths, every C₅ colouring therefore uses at least three colours on the junctions. The Lean theorem `junctionsNeedThreeColours` checks this for arbitrary rings.

## Cubic graphs with a unique maximum cut

Fix a required girth `g`. Take an odd multiple `k` of three with `3k ≥ max(g,9)` and an odd `L ≥ max(g,5)`. Start with the circular sequence `zᵢ aᵢ bᵢ zᵢ₊₁` for `i` modulo `k`. For every `i`, keep `aᵢbᵢ` and add a fresh path of length `L−1` between its endpoints. The resulting graph has girth `min(3k,L)`. A simple cycle using a fresh path either closes around its own `aᵢbᵢ` or traverses the entire ring, using at least one edge for each `aⱼbⱼ` position.

Place every junction `zᵢ` in the independent side B, every `aᵢ,bᵢ` in A, and alternate along each fresh path. Exactly the `k` edges `aᵢbᵢ` are uncut. Each lies in a distinct edge-disjoint odd `L`-cycle. Every cut must therefore leave at least `k` edges uncut. There are `dA = k(L−3)/2` degree-two vertices in A and `dB = k(L+1)/2` in B.

Make the deficient vertices the leaves of a single bipartite tree, preserving their sides and giving each internal tree vertex degree three. To see that the leaf counts work, begin with two adjacent internal vertices, each with two leaves. Expanding an A-leaf gives two B-leaves and conversely. Expand an A-leaf `x = (dA+2dB−6)/3` times in total and a B-leaf `y = (2dA+dB−6)/3` times. These are nonnegative integers with `x ≥ y`. Alternate A and B expansions `y` times, then finish with `x−y` A-expansions. The positive target leaf count `dA` guarantees that these expansions are available. Identify the leaves with the deficient vertices.

Replace each tree edge `uv` by a fresh copy of a connected cubic bipartite graph of girth at least `max(g,6)`, with one edge `pq` deleted, and add `up,qv`. The deleted edge is not a bridge. Otherwise, comparing the sums of degrees on the two parts of its endpoint component would equate a multiple of three with a number one away from a multiple of three. The distance between `p,q` is at least `max(g,6)−1`. No new short cycle can cross a two-pole link, and cycles wholly inside one are long enough. All vertices of the result are cubic. The cut extends to cut every edge of every link and its two attachments.

For a direct existence argument for the bipartite cubic links, start with K₃,₃. Label each edge by its own basis vector of the finite vector space over F₂ indexed by the edges. Lift an edge with label `e` by joining `(u,t)` to `(v,t+e)` for every `t`. Every component is cubic and bipartite. A cycle of length at most the base girth would project to a closed cyclically nonbacktracking walk of that length, necessarily a simple cycle in the base. Its distinct basis labels have nonzero sum, so it cannot close upstairs. Iteration gives any finite required girth.

Deleting the edges of all `k` packed odd cycles leaves a connected spanning graph. The expanded tree connects all deficient vertices, and every remaining `aᵢ,bᵢ` is still joined to a junction. Any maximum cut has precisely one uncut edge in each packed odd cycle and cuts all edges of this connected spanning graph. Thus the exhibited cut is unique up to reversal. Its side B contains all `zᵢ`, so every C₅ homomorphism uses at least three colours on B. Side A contains edges and cannot be the preimage of an independent colour pair either.

The constructed graph does have a C₅ homomorphism. First colour the `3k`-cycle by one lap of C₅ and enough two-step backtracks. Each new path of length `L−1 ≥ 4` can join arbitrary prescribed colours: at length four the possible displacements modulo 5 are all five residues, and an additional edge can be prepended before applying the existing walk. Pick arbitrary C₅ colours at the internal tree vertices. To colour a link, choose colours at `p,q` adjacent to those of `u,v`. Take a walk in C₅ of length exactly `dist(p,q)` with these endpoint colours and extend it by backtracking beyond its last vertex. The distances from `p` of adjacent vertices differ by exactly one in any connected bipartite graph. The walk therefore assigns valid colours to every distance layer of the link.

## Checked instance and remaining question

`maximum_cut_witness.py` verifies one graph with `k=3, L=9`, 21,382 vertices, 32,073 edges, girth nine and unique maximum cut of size 32,070. It checks cubicity, the displayed C₅ homomorphism, the odd-cycle packing, the connectivity certificate and the positions of the junctions. The full general graph construction above is a mathematical argument. The ring obstruction and unrestricted length-at-least-four walk interpolation are kernel-checked in `RingObstruction.lean`, both with just `propext`, `Classical.choice` and `Quot.sound`.

What remains is to produce a globally compatible independent set or equivalent colouring in every sufficiently high-girth cubic graph. Maximizing cut size does not guarantee such a choice. This construction obstructs the method and gives no counterexample to the pentagon conjecture.
