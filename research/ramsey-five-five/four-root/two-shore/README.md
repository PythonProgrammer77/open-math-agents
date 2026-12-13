# A single 112-edge neighborhood forces at least 22 edges on the opposite twelve

Suppose a clean red–blue coloring of \(K_{43}\) is 22-regular in red. Let a red triangle have all three red edge codegrees 13. Let \(E\) be the 12 vertices blue to all three roots. If one root's red neighborhood has **112 edges**, then

\[
e_B(E)\ge22.
\]

Here clean means that there is no monochromatic five-clique. This is a conditional lower bound. Its proof uses the unique 112-edge order-22 Ramsey (4,5) graph with adjacent vertices of degree 13. The preceding census archive has SHA-256 `327d408bc44b70b76608f159142f675902afac347b73df5095e39a4aae5e0ff7`. Its unique unmarked graph is included as `edges-112.g6`.

## The private-shore identity

Let \(C\) be the four common red neighbors of the triangle. For each \(i\), let \(P_i\) be the eight vertices red to the other two triangle roots and blue to root \(i\). These sets follow from the unique four-regular critical Ramsey (3,5) graph on 13 vertices. Write \(t_i\) for the red neighborhood edge count at root \(i\). Each \(P_i\) has ten red edges and 18 blue edges. The blue neighborhood of root \(i\) is \(P_i\cup E\). The regular complement triangle identity gives \(t_i+t_B(i)=201\).

Each exterior vertex has at most five blue neighbors in each \(P_i\). Its blue neighborhood there contains no blue triangle, and the shore contains no red triangle. A five-contact set is a pentagon. The eight has four such pentagons, in two pairs. Within a pair the pentagons share a blue edge and the two vertices outside their union form a red edge. Two exterior vertices choosing that pair must be red to each other, since a blue edge would extend with the blue root and the shared blue edge. Three such exterior vertices would form a red five with the pair outside the pentagons. Each pentagon pair therefore occurs at most twice on a shore.

Consequently \(e_B(E,P_i)\le52\). Put \(e=e_B(E)\) and \(\delta_i=52-e_B(E,P_i)\). The twelve exterior vertices have 240 blue incidences. Of these, 36 run to the three triangle roots, eight to \(C\), and \(2e\) stay in \(E\). The eight incidences to \(C\) follow from its four vertices each having twelve red neighbors in the 31-vertex core and ten in \(E\). Hence

\[
\delta_i=t_i+e-131,\qquad \sum_i\delta_i=2(e-20).
\]

In particular \(e\ge20\), with equality forcing all three \(t_i=111\). At a 112-edge root, the two private shores inside its neighborhood have combined deficit \(e-21\). Each has zero deficit only if exactly four exterior vertices have pentagonal contacts, twice in each family, and the other eight each have four contacts. We prove that these two shores cannot both have zero deficit.

## The simultaneous obstruction

In the supplied unique neighborhood, write \(A,B\) for its two private eights. Among the four pentagons on each side, only one designated family on \(A\) can occur simultaneously with one designated family on \(B\) in a row belonging to a vertex blue to every triangle root. There are precisely four such two-pentagon choices, each requiring the exterior vertex to be red to all of \(C\). This is verified directly by checking the potential blue fours in the physical 22-vertex graph.

Four pentagon-bearing vertices on \(A\), two from each family, and two vertices choosing the designated family on \(B\) suffice for the contradiction. When the two groups share zero or one vertex, retain all six or five distinct vertices. If they share two, the two common vertices alone suffice. The retained opposite-shore contacts have size four unless the vertex belongs to a pentagon family on that shore. The crossing incidences to \(C\), every unspecified private crossing, and all unforced exterior edges are free. Each instance already contains a monochromatic five. The three cases use 29, 28, and 25 total vertices. Host regularity is used only to force the two tight shore profiles.

Thus the two private shores have combined deficit at least one, proving \(e\ge22\). For comparison, one 112 with \(e=21\) would force exactly the neighborhood counts \((112,110,110)\).

## Verification

Run `./verify.sh` with Python 3.10 or later and a C compiler. The verifier reconstructs every five-set and exact contact-count clause directly from the graph6 word, checks the pentagon families, replays three DRAT refutations and independently performs an exhaustive Boolean search on verified subsets of the physical clauses. The two-pentagon case already contains an empty physical clause. The first two cases take 609 and 5 direct search nodes respectively on the reduced premises. The upper bound on the single root and the identification of its native donor come from the previous fully checked local census. The critical thirteen and the saturated triangle's shore geometry are also described in prior work. [McKay's Ramsey graph data](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Saturated neighbourhoods and matching crossings, Section 2](https://rstation.ai/problems/ramsey_5_5/papers/26)
