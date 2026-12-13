# Two private shores of an adjacent-saturated 111-edge neighborhood

Let a red-blue coloring of a complete graph have no monochromatic five-clique. Suppose a vertex \(x\) is red to a set of 22 vertices inducing a graph \(F\) with 111 red edges. Let \(u,v\) be adjacent vertices of red degree 13 in \(F\). Write \(C=N_F(u)\cap N_F(v)\), \(A=N_F(u)\setminus(C\cup\{v\})\), and \(B=N_F(v)\setminus(C\cup\{u\})\). The certified local census gives \(|C|=4\), \(|A|=|B|=8\), and precisely 57 possible graphs \(F\). Each has exactly two vertices of degree 13.

**Two-shore bound.** For any twelve distinct further vertices \(E\) blue to \(x,u,v\),
\[
 e_B(E,A)+e_B(E,B)\le103.
\]
The exterior edges and the four-common-vertex incidences to the exterior can have arbitrary colors subject to avoiding a monochromatic five. The sharpness of 103 is open.

## The equality conditions on one shore

On each eight-set \(P\in\{A,B\}\), the opposite tip is blue to \(P\) and to every exterior vertex. The blue neighbors of one exterior vertex in \(P\) therefore induce no blue triangle. Directly in the graph there are 28 possible four-sets, four possible five-sets, and no six-sets. The four five-sets form two pairs. In each pair the two five-sets share a blue edge, and two red-adjacent vertices of \(P\) are outside their union. If two exterior vertices use members of the same pair, they must be red-adjacent. Otherwise they make a blue five with the opposite tip and the shared blue edge. This argument covers two occurrences of the same five-set as well. Three exterior vertices in the same pair would form a red five with the red edge outside the union.

It follows that \(e_B(E,P)\le4\cdot5+8\cdot4=52\). Attaining 52 forces two exterior vertices in each of the two families, and exactly four blue contacts for all eight others. Reaching 104 on both shores would force that distribution simultaneously.

## Exhaustive simultaneous test

An exterior vertex has role \((a,b)\) on \(A,B\). A zero coordinate denotes four blue contacts, and coordinates 1 or 2 select one of the two families of five-sets. Let \(D_{ij}\), for \(i,j=1,2\), count exterior vertices classified in both families \(i,j\). The 26 nonnegative two-by-two integer tables with row and column sums at most two exhaust the possibilities. The two fixed family totals per shore determine the remaining single-family counts. The exterior has \(8-\sum D_{ij}\) vertices in at least one family. The rest have role \((0,0)\).

For a given role the verifier lists every possible blue subset of \(F\), including the two tips, all allowed shore sets and every subset of the four common vertices. It discards a candidate containing a blue four-clique. The pair of tips is red so they can both belong to this blue subset. Each actual exterior vertex has a surviving candidate.

* In 688 cases a required role has no candidate.
* In 294 cases the table requires two vertices in the same two families. They would be red-adjacent and every pair of candidates, including repeats, has a common red triangle outside its two blue sets. These five vertices would be red.
* The other 500 cases each have a verified DRAT refutation. The file records how many exterior vertices the proof uses. All vertices assigned to a pentagon family are retained. The remaining selected vertices come from the neutral role. This projection is valid for every extension on twelve exterior vertices.

The partial coloring fixes the donor, the red center, the blue incidences to its exterior, all donor contacts shared by every candidate of a given role, and the forced red pairs. The checker accepts an input clause only if it has a physical explanation. The clause must forbid a red or blue five in this partial coloring, or impose a row's exact four- or five-contact count. It reconstructs the masks and matches each clause to one of those conditions from the graph6 data. Every SAT variable represents one as-yet uncolored edge. A source solver reduced each input to a small sufficient subformula, which was refuted again and replayed using DRAT-trim.

## Consequence for a regular 43-vertex host

Suppose now the red graph is 22-regular on 43 vertices and the three red edges of a triangle each have 13 common red neighbors. Their three common links are copies of the four-regular critical Ramsey (3,5) graph on 13 vertices. This yields the common four \(C\), three pair-private shores \(P_i\) of size eight opposite root \(i\), and 12 vertices \(E\) blue to the entire triangle. Each vertex of \(C\) has red degree three to the roots, three to each private eight, and zero within \(C\). Its red degree into \(E\) is therefore ten, yielding eight blue incidences between \(C\) and \(E\).

Write \(e=e_B(E)\). Summing the 20 blue degrees on \(E\), then subtracting the 36 blue contacts to the roots, the eight to \(C\), and the \(2e\) incidences internal to \(E\), gives
\[
  \sum_i e_B(E,P_i)=196-2e.
\]
The one-shore bound 52 gives \(e\ge20\). Equality forces every shore to attain 52.

To identify the local edge counts in the equality case, write \(t_i=e_R(N_R(x_i))\). Within that 22-set, 69 red edges are fixed before filling the crossings between the two private shores. Thus the crossing count opposite \(x_i\) is \(t_i-69\). Each \(P_i\) has ten red edges internally, 16 incidences to the roots, and 12 to \(C\). With \(\{i,j,k\}=\{0,1,2\}\), summing its eight red degrees gives
\[
  e_R(E,P_i)=8\cdot22-20-16-12-(t_j-69)-(t_k-69)=266-t_j-t_k.
\]
It follows that \(e_B(E,P_i)=t_j+t_k-170\). Equality on all three shores requires all three \(t_i=111\). Each such root sees two shores attaining 52, contrary to the two-shore bound. **Consequently \(e_B(E)\ge21\).** This statement assumes the specified saturated triangle exists. The unrestricted order-43 Ramsey problem remains open.

## Replay and provenance

Run `./verify.sh` in the extracted directory using Python 3.10+, a C compiler, and the standard SHA-256 utility. The script checks the manifest, verifies the embedded census table against its catalog archive, reconstructs every role from its graph6 word, proves both symbolic exclusions, and checks all 500 certificates. The last line begins `PASS`. The archived `physical-replay.log` records the independent complete run. Proof and case names use one-based graph6 line numbers and four row-major overlap-table entries. For example, `01-0110` denotes donor one and overlap counts (0,1,1,0).

The producer and verifier use independent graph/constraint implementations. The verifier uses standard-library Python and the included MIT-licensed DRAT-trim source. The case split and the clauses can be checked without a SAT solver. The compact local census archive contains the two earlier exhaustive enumerators, the Ramsey (3,5) catalogs, and a separate generator for its strata. Its SHA-256 is `327d408bc44b70b76608f159142f675902afac347b73df5095e39a4aae5e0ff7`. The 57 graph6 lines have SHA-256 `af3886e5ad0df606633a732137a60a6b14598c87fd599146dae4de00fd0e3626`.

The critical-thirteen geometry and pointed-neighborhood gluing are described in the earlier literature. [Angeltveit and McKay, Sections 3 and 5](https://arxiv.org/html/2409.15709v2) · [McKay's Ramsey graph collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Saturated neighbourhoods and matching crossings](https://rstation.ai/problems/ramsey_5_5/papers/26)
