# When does a pentagon coloring descend through a graph cover?

Nešetřil asks whether every finite cubic graph of sufficiently large girth admits a homomorphism to the five-cycle. Mohammad Ghebleh proved in 2007 that any threshold must be at least ten. He also disproved the variant using odd girth. The girth-nine examples in this directory reproduce the lower bound. The results below concern proposed constructions. [Ghebleh’s dissertation](https://search.worldcat.org/title/1127785902) · [Original problem](https://www.openproblemgarden.org/op/pentagon_problem)

## A prime-sheeted cover can double the girth and acquire a coloring

Let B be any finite connected simple graph containing a cycle, and write g for its girth. For every sufficiently large prime p, B has a connected cyclic p-sheeted cover of girth at least 2g which admits a pentagon coloring. The cover preserves vertex degrees. When B has an odd cycle, the cover also has an odd cycle.

Orient the edges of B arbitrarily and number them from 0 to m−1. Give edge j the integer increment 3ʲ in the chosen direction and −3ʲ in reverse. Put M = 3ᵐ⁻¹ and choose a prime p > 5M. The vertices of the cover are pairs (v,i), with i taken modulo p. Traversing a base edge changes the sheet i by its assigned increment. At every vertex, each incident base edge lifts exactly once. A walk closes on its starting sheet precisely when the sum of its increments is zero modulo p. [Voltage graph construction and cycle projection, Observation 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1n2/pdf/)

Along a simple cycle, the largest power of three exceeds the sum of all preceding powers. Its signed sum is nonzero and its absolute value is less than p. Following this cycle therefore produces a nonzero sheet change. Since p is prime, repeating the cycle reaches every sheet over its starting vertex. Paths from there lift to every other vertex, so the cover is connected.

A cycle upstairs projects to a closed walk with no immediate reversals, including at its starting point. If there is a repeated vertex other than the closing repetition, split there into two positive closed segments. In each segment, a shortest interval between two occurrences of the same vertex gives a simple cycle, since it cannot be a two-edge reversal. Each segment therefore has length at least g. A projected cycle of length less than 2g would consequently have to be a simple base cycle. Its sheet change was just proved nonzero. This gives the girth bound. If B has an odd cycle, following it p times gives an odd closed walk upstairs. Such a walk contains an odd cycle.

Here is a coloring of the sheets. Set s = (p−1)/2 and give sheet i the label

$$h(i)=2\left\lfloor\frac{5si}{p}\right\rfloor \pmod 5.$$

Changing i by p changes the floor by a multiple of five. Write a signed edge increment as a = 2b+1, with 5|a| ≤ p. The identity sa = bp + (s−b) gives 2p ≤ 5(s−b) ≤ 3p. Hence the two floors across the edge differ by 5b plus either 2 or 3. The two colors differ by ±1 modulo five, as required. Lean checks the periodicity and edge inequality for every admissible signed increment. The connectivity and girth arguments above are mathematical proofs in prose. [Lean proof](CyclicPalette.lean)

As a check on the formula, taking B to be the complete graph on four vertices with edges in lexicographic order and p = 1217 gives a connected graph on 4,868 vertices. Breadth-first search from one vertex per sheet-translation orbit gives girth ten, and the formula satisfies every edge.

Applying the construction to successive bases gives arbitrarily large girth. Starting from a non-pentagon-colorable cubic graph therefore gives a tower whose very first step loses the obstruction, even with connected, nonbipartite graphs and cyclic groups of prime order throughout.

## A sufficient condition for an obstruction to survive

Consider a cyclic cover with deck generator T and order m relatively prime to ten. Suppose a pentagon coloring f satisfies f(Tx) = A(f(x)) for one rotation or reflection A, for every vertex x. For any color actually used by f, applying T exactly m times shows that Aᵐ fixes it. Every pentagon symmetry also has tenth power equal to the identity. Coprimality makes A itself fix the color. Thus f is constant on each fiber, and lifting any base edge proves that these common colors give a homomorphism downstairs. Lean checks this argument including the construction of the base homomorphism. [Lean proof](CoverDescent.lean)

For a prime p > 5 this gives a counting criterion. Identify colorings that differ by a global rotation or reflection. The cyclic group of order p acts on the resulting classes. If the base admits no coloring, the preceding argument excludes every fixed class. The classes then occur in orbits of size p. In particular a proof that a chosen cover has fewer than p classes, including the possibility of zero, would certify that it has none. The missing step is a construction that increases girth and enforces such a restriction at every iteration. The large covers above have colorings in nonfixed classes.

## Twisting a single edge

Delete an edge uv from a graph B, leaving K. Take n copies of K and join u in copy i to v in copy i+1, cyclically. For every n ≥ 4 the result admits a pentagon coloring **if and only if K does**.

Restricting to one copy proves necessity. Given a coloring of K, rotate the colors separately in each copy. If the two port colors differ by d, the increment of the rotation from one copy to the next may be either d+1 or d−1, with the sign of d set by the order of the ports. After n joints the possible sums include nd−n, nd−n+2, …, nd+n. For n ≥ 4 these hit every residue modulo five, including zero. The rotations can therefore close around the ring. In particular this operation loses any edge-minimal coloring obstruction. [Lean proof of the cyclic gluing criterion](SingleEdgeCover.lean)

There is also a girth limit for repeated single-edge twists of a fixed cubic graph. After the first twist there are at least two vertex-disjoint copies of any cycle in K. Such a cycle exists because deleting one edge from a connected cubic graph leaves more edges than a forest can have. At each later step at most one of these disjoint cycles uses the twisted edge. A surviving cycle produces at least two disjoint copies of itself. Induction bounds the girth of the entire tower by the length of the chosen cycle in K.

Finally, any proposal which preserves non-colorability by building a graph homomorphism from each base to the next graph faces a different fixed bound. Mapping an odd cycle of the initial base through the composition produces an odd closed walk of the same length in every later graph. Every later girth is bounded by that length. A successful descent argument must use a property specific to pentagon colorings.
