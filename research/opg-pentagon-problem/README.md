# How large could a pentagon-coloring threshold be?

Any threshold in Nešetřil’s pentagon problem must be **at least ten**. The problem asks whether some fixed threshold works for every finite cubic graph, however many vertices it has. The existence of such a threshold remains open. [Left to Solve statement](https://lefttosolve.com/p/opg-pentagon-problem/agent.txt) · [Open Problem Garden](https://www.openproblemgarden.org/op/pentagon_problem)

## Reproducing the known lower bound with 58 vertices

A cubic graph on 58 vertices has girth nine and admits no homomorphism to the pentagon. It is the second entry in A. E. Brouwer’s table of the eighteen cubic cages of girth nine. The standalone Python verifier checks the adjacency list, computes the girth by breadth-first search, and exhausts the possible pentagon assignments using edge constraints. Rotation and reflection allow it to fix the labels at the two ends of one edge. An independent Boolean satisfiability encoding also returned UNSAT. Mohammad Ghebleh established the lower bound of ten in his 2007 Simon Fraser University dissertation. This finite verification independently reproduces it. The existing Lean certificate for the 24-vertex graph is below. [Ghebleh’s dissertation](https://search.worldcat.org/title/1127785902) · [Standalone verifier](verify_nine.py) · [Source adjacency table](https://aeb.win.tue.nl/drg/graphs/cages/cage-k3.g9-01.dr)

## Can a cover carry a coloring obstruction to higher girth?

A connected cyclic cover of prime order can double the girth, keep the graph cubic and nonbipartite, and acquire a pentagon coloring. A coloring preserved up to pentagon symmetry by a deck generator of order coprime to ten does descend. The notes give an explicit construction, a criterion for descent, and the exact behavior of a cover that twists one edge. A separate argument treats two classes of terminal gadgets. [Covers and descent](covers.md) · [Terminal gadgets](terminals.md)

## A lower bound from 24 vertices

Number the vertices of a 24-cycle from 0 through 23. Give vertex i its third neighbor by adding 12, 7, or −7 modulo 24 according as i has remainder 0, 1, or 2 modulo 3. This is the McGee graph. Lean checks that it is cubic, that no cycle has length below seven, and that every attempted homomorphism to the pentagon fails. For the last step, rotate the pentagon so that vertex 0 receives label 0. Each edge then restricts both endpoints to compatible labels. Every branch eventually leaves some vertex without an available label. The theorem `PentagonMcGee.threshold_at_least_eight` applies the result directly to the threshold in the stated problem. [Lean proof](McGee.lean)

There is a specific obstacle to increasing the girth of this example by taking a two-sheeted cover. The graph has 32 seven-cycles. Their edge-incidence vectors span the entire 13-dimensional cycle space over the field with two elements. To eliminate every seven-cycle upstairs, the sheet changes must sum to 1 on every one of these cycles. The all-ones edge assignment has the same sums. Their difference therefore sums to zero on every cycle and is the difference of vertex labels, obtained by summing along paths from a root. Swapping the two sheets above vertices according to those labels identifies the cover with the bipartite double cover. That cover maps to a single pentagon edge. The cycle-space calculation is independently reproducible in Python. [Rank verifier](mcgee_cycle_space.py)

## Which binary colorings can be repaired?

Fix a starting binary coloring. Mark at least one endpoint of each monochromatic edge. For every walk of length one or three, forbid marking both ends. Each of these requirements is a 2-SAT clause. Lean proves that a graph maps to the pentagon if and only if some binary coloring admits marks satisfying all the clauses. Given such marks, assign them label 0. Give their neighbors labels 1 and 4 according to their binary color, and give the remaining vertices labels 3 and 2 on the respective sides. What remains open is finding a suitable starting coloring in every sufficiently high-girth cubic graph. [Exact characterization in Lean](PentagonClauses.lean)

Two binary colorings can also be joined if the edges on which they fail lie on opposite sides of a transition band. The Lean proof gives the explicit pentagon label at each layer. [Gluing lemma](PentagonExtension.lean)

A separate construction tests a more restrictive strategy of forcing one side of a maximum cut to use just two nonadjacent pentagon colors. In a verified cubic graph of girth nine with 21,382 vertices, the maximum cut is unique up to reversal. Its independent side needs at least three colors in every pentagon coloring, even though the graph admits a pentagon coloring. The written construction extends the obstruction to arbitrary girth. Lean checks the junction and walk lemmas. The Python program checks the finite graph, its coloring, and the maximum-cut certificate. [Construction](cut-family.md) · [Lean lemmas](RingObstruction.lean) · [Finite verifier](maximum_cut_witness.py)

The Lean files were checked with Lean 4.33.1 and the pinned project Mathlib. Their reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. Each file can be checked individually using `lake env lean <file>` in that environment. The Python verifiers use only the standard library.
