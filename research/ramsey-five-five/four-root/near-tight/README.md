# Two private eight-sets have combined deficit at least two

Suppose a clean coloring contains the unique 112-edge, 22-vertex Ramsey (4,5) graph with adjacent degree-13 vertices as the red neighborhood of a vertex \(x\). Let \(u,v\) be the two degree-13 vertices in this neighborhood. Let \(A,B\) be its private eight-sets with respect to \(u,v\). Take any twelve exterior vertices \(E\) blue to \(x,u,v\). Then

\[
e_B(E,A)+e_B(E,B)\le102.
\]

In particular, if a clean red–blue coloring of \(K_{43}\) is 22-regular in red and \(x,u,v\) form a red triangle all of whose edges have red codegree 13, a root with 112 red neighborhood edges forces **at least 23 blue edges** on the opposite twelve vertices. The number 23 is a necessary lower bound for the 43-vertex host. The twelve-vertex extension and attainment of the bound are open in these results.

The unique 112-edge donor and the standard critical-thirteen donor are supplied by the earlier exact neighborhood census, whose archive SHA-256 is `327d408bc44b70b76608f159142f675902afac347b73df5095e39a4aae5e0ff7`. The present bundle includes the earlier two-tight-shore proof and six additional cases. The earlier standalone bundle has SHA-256 `30fbe10a21f97ad6570937ae97ede1472a0a6f3d3480db9c0f44fd2d3ebf199d`. [McKay's Ramsey graph collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Prior saturated-triangle geometry](https://rstation.ai/problems/ramsey_5_5/papers/26)

## Proof

For a private shore \(S\), an exterior vertex has at most five blue neighbors in \(S\). Indeed, in the private eight the red graph is triangle-free, while a blue triangle among the contacts would complete a blue five with the exterior vertex and the triangle root blue to that shore. The four pentagons on the shore form two families. Pentagons of a family share a blue edge, and a red edge lies outside their union. Thus two vertices choosing the family must be joined in red and three would make a red five. Write \(p_S\) for the number of pentagonal contacts, at most four. The deficit decomposes as

\[
\delta_S=52-e_B(E,S)=4-p_S+\sum_{z\in E}\max(4-d_B(z,S),0).
\]

Call a shore *tight* when its deficit is zero. It has two pentagon-bearing vertices in each family and eight four-contact vertices. Inspection of the physical 112 graph shows that only one designated pentagon family on each side can be pentagonal on both sides at the same vertex. All four such simultaneous choices force the exterior vertex to be red to the common four. Two simultaneous choices cannot coexist. When both shores are tight, the four pentagon-bearing vertices on \(A\) and the designated family pair on \(B\) already give a contradiction, verified here in three cases.

It remains to exclude combined deficit one. The unique graph has an automorphism exchanging its two tips and its two private shores. We may therefore take \(A\) tight and \(B\) to have deficit one.

- If \(B\) has three pentagon-bearing vertices, all of its other contacts have size four. Its designated family cannot have two occurrences, by the preceding obstruction. Thus that family occurs once and the other family twice. The single designated occurrence overlaps zero or one of the pentagonal vertices on \(A\). Both projections fail.
- If \(B\) has four pentagon-bearing vertices, exactly one contact has size three. The preceding obstruction applies unless the short contact lies at a pentagon-bearing vertex on \(A\). It can lie in either family on \(A\). The pentagon sets on the two shores may have zero or one common vertex, since two simultaneous choices already fail. These four projections all fail.

Thus \(\delta_A+\delta_B\ge2\). This argument uses 6 to 8 specified exterior vertices in each new case. The other exterior vertices and the third private shore contribute the equality hypotheses that select the profiles and do not enter the finite refutations.

For the regular 43-vertex consequence put \(e=e_B(E)\) and let \(t_i\) be the red neighborhood edge counts at the triangle vertices. The critical triangle has a common four and three private eights. Each private eight \(P_i\) has 18 internal blue edges, and \(P_i\cup E\) is the blue neighborhood of root \(i\). Regularity gives \(t_i+t_B(i)=201\), hence \(\delta_i=t_i+e-131\). Counting blue incidences of the exterior twelve gives \(\sum_i\delta_i=2(e-20)\). A 112-edge root has deficit \(e-19\) on the private shore opposite it. On the other two shores \(A,B\), both contained in its unique red neighborhood, the combined deficit is therefore \(e-21\). The lower bound of two gives \(e\ge23\).

## Reproduction and local controls

Run `./verify.sh`. It requires Python 3.10 or later and a C compiler. Each verifier rebuilds every physical five-set clause, checks the specified contact sizes, independently refutes an identified subset of these clauses by ordinary exhaustive search, and replays the corresponding DRAT. The six additional direct search trees have 83, 187, 89, 5, 5 and 5 nodes. The last line starts with `PASS`.

The six-pentagon graph in `six-pentagon-witness.g6` has a clean 29-vertex projection with all four pentagons on the first shore and both pentagons of one family on the second, and four contacts on the opposite shore for every marked exterior. The 31-vertex graph in `eight-pentagon-witness.g6` realizes four pentagons on each shore, with shorter opposite-shore contacts. Both are checked by literal five-set enumeration. They exhibit why the contact sizes enter the obstruction.
