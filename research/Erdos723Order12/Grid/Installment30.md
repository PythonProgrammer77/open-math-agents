# Exhaustive internal systems and exterior obstructions at support thirty

Use the zero-based input numbering in Inputs/support30.json. No assumption H is used. The user-supplied archive, containing the proposed approach and five example block systems, is included with its original files. Audit30.py independently checks its projective weight assignments, orbits, sign balancing, labels and possible nonempty block patterns. Its input uses the earlier proved weight restrictions, including the structure of weight 18. On each of the five surviving inputs the internal design must have 27 pairs, 64 triples and 36 quadruples on thirty points, with thirteen blocks through each point. Exactly thirty plane lines miss the support.

There are 5,661 unordered disjoint pairs of internal blocks. Their meeting points give exterior pencils, each a partition of the thirty points into at most thirteen blocks. Each disjoint pair must occur in exactly one selected pencil. For any collection of marked blocks, project this exact-cover problem to the disjoint pairs hitting the collection. Retain one candidate per possible exterior pencil that hits it. Any real plane supplies an exact cover. A certificate specifies the marked blocks and one uncovered branching column per search node in preorder. The independent verifier regenerates all possible pencils through the marked blocks, chooses a different point recursion, validates the internal design and replays every possible branch. A tree reaching a full cover or omitting a branch is rejected. All five example realizations are excluded this way in 10,285 independently replayed nodes.

## Enumeration by signed input

For each point label x, compute the possible multisets of block types through it by partitioning the other twenty-nine labels. If a label occurs repeatedly, exhaust the sorted multisets of point pencils for its fiber having exactly the required block-type multiplicity. This ordering only labels the points within equal-label fibers. Actual block instances must realize the chosen point incidences and use all pairs precisely once.

* Inputs 3 and 4. All the remaining fiber incidence assignments are enumerated by FiberLift30.py. The pattern-multiplicity equations have a unique solution on input 3, and two nonnegative integral solutions on input 4. There are respectively 100 and 32 generated systems, comprising 16 and 5 ordinary isomorphism types by canonical labeling of their bipartite incidence graphs. All 132 systems have independently replayed obstructions (73,471 and 35,214 nodes).
* Input 2. Each of four labels occurs three times; all others are singletons. There are 109 singleton block types and two complete bipartite graphs between two fibers. For each repeated label there are 38 ways to assign its sorted point signatures. The six pair tests between fibers leave 12,512 tuples. The label stabilizer in GL(3,3) has order 144 and 148 orbits, also distinguished by uncolored canonical incidence graphs. The projected search excludes 147 systems with 324,517 independently replayed nodes. Representative 147 is not excluded by that test. It admits 35,093 pencils and a feasible integer aggregation with 631 pencil orbits and 91 disjoint-pair orbits. This imposes no symmetry on a hypothetical completion.
* Input 1. Each nonsingleton fiber has size three. Label its points by the elements of F₃. Every permutation of such a fiber is affine. A multiplicity-three family joining fibers is a graph of signed affine bijections; when three such matchings cover a fiber pair their slopes agree and their three intercepts are distinct. A multiplicity-nine family is a transversal design on three or four fibers. Every order-three Latin square is affine: after relabeling the first row and column the unique reduced square is addition, and all original relabelings are affine. Two affine outputs on four fibers must have independent slope vectors. FiberAffine.py solves the binary slope equations modulo sign changes at the fibers, then fixes the translation gauge over F₃, requiring each designated intercept difference to be nonzero. Simultaneous inversion identifies opposite solutions. This gives 21,888 systems; their uncolored point-block incidence graphs give exactly 2,008 classes. **All 2,008 are excluded**, with 572,507 independently replayed proof nodes. The ordered representative list and its trees are archived together.
* Input 0. There are ten three-point fibers, each an internal triple, and thirteen complete transversal families of size nine on the specified subsets of fibers. This input is under investigation.

The signed-subspace basis does not have to be intrinsically distinguished to use plain incidence-graph isomorphism: an ordinary exterior completion of one internal block system is carried to any isomorphic internal block system. The census uses canonical graph labeling only for isomorphism reduction. All certificate searches impose no plane automorphism.

## Reproduction

Unpack each certificate archive in an empty directory. SupportCover.cpp imports the archived ../Overlap/ClassCover.cpp. The independent verifier has no such dependency. The input generators use python-flint. For the canonical-label step, compile CanonicalSupport.cpp, pipe its graph6 output to nauty-labelg -tq, and keep the first input line for each distinct output graph in file order. Degrees distinguish all thirty point vertices from the 127 block vertices.

    c++ -std=c++20 -O2 VerifySupport.cpp -o /tmp/verify-support30
    /tmp/verify-support30 sample-masks.txt sample-cert 0 5
    /tmp/verify-support30 systems3.txt support3-cert 0 100
    /tmp/verify-support30 systems4.txt support4-cert 0 32
    /tmp/verify-support30 rep30-2.txt support2-cert 0 147
    /tmp/verify-support30 systems1.iso support1-cert 0 2008

The geometric implication uses the axioms of the full plane; the exhaustive classification and replay are separate computational results outside Lean. Excluding these inputs alone leaves d₃≥30 as the established unconditional lower bound.

## Ten concurrent lines in input 0

Treat exterior points according to the multiset of signed block types in their pencil. The sums of their multiplicities, their incidences with each block type, and the incidences of each unordered pair of types are fixed. For the last count subtract the meetings already accounted for on the thirty internal points. After this subtraction, 100 different exterior type profiles remain as candidate columns. ZeroPencils.py verifies an integer linear combination of the equality rows with right side zero. It has nonnegative coefficients everywhere and strictly positive coefficients on 64 columns. Thus only 36 pencil types occur; the restricted equality matrix has rank 26.

The ten distinguished lines containing entire three-point fibers are pairwise disjoint on the thirty points. Among the 36 profiles only one contains two of these ten blocks, and this profile consists of all ten. Two such lines meet outside the support, forcing a common point O of all ten. The other profiles have 9, 10 or 12 blocks. The first two moments give exactly 27, 91 and 9 exterior points of those sizes.

Four block types have multiplicity nine on quadruples of fibers. The nine four-secants of any such type together with its four fiber lines form a projective plane of order three on the twelve fiber points and O. The axioms follow from the transversal design and concurrence. Any two of these four subplanes share one complete four-point line through O. For each subplane the eighteen support points outside it lie on none of its lines: the four fiber axes only contain their corresponding fibers and the nine remaining lines already have four support points. Bruck's equality for orders 3 and 12 supplies a maximal four-arc K consisting of that subplane and its twenty-seven free points. Each of the other three subplanes lies in K. Any such subplane determines the same K since its lines are already saturated on their four points. No line is common to three of these four subplanes, so the known two-subplane bound does not alone exclude this incidence pattern. [Tomar, subplanes and maximal arcs in order twelve](https://www.mefyi.com/papers/projective-plane-12-subplanes/)

## Closing the final representative of input 2

For representative 147 we certified 26,659 individual pencil deletions. To delete a pencil p through a root block b, require p and ask for the exterior points on b to cover all the other disjoint partners of b exactly once. An exhausted search eliminates p in every full plane. The deletion records give 188 successive batches; all deletions within a batch are tested against its pre-deletion candidate set. VerifyDeletions.cpp independently rebuilds the 35,093 pencils and replays **3,828,314** branching nodes. The 8,434 survivors still admit integer totals on the 91 pair orbits.

Now 638 disjoint block pairs have just one possible intersection pencil each. Forcing these fixes ten exterior points, eight with pencil size twelve and two with size eleven. Each internal block of size b contains precisely 4−b of the forced points. Let K be these ten points together with the original thirty. The 127 internal lines thus meet K in four points each. For a forced point of pencil size twelve its one line disjoint from the thirty must contain every forced point whose pencil shares no internal block with it. This reconstructs three additional four-point lines. The lists in FortyCompletion.py are computed from the forced points; independently check that these 130 four-sets cover every pair of K exactly once. Each point therefore lies on thirteen such secants, accounting for every plane line through it. It follows that K is a maximal four-arc.

Close every noncollinear triple under the joining four-point lines. Exactly 40 distinct thirteen-point subplanes occur in K. **Each of its 130 lines is in four such subplanes.** Fix one of those subplanes π. Its lines already have all four of their K-points, so the other 27 points of K are free from π. Counting the thirteen ambient subplane lines (their exterior portions are disjoint) gives precisely 27 free points in the entire plane. K is thus exactly π together with its free points. Tomar's Theorem A bounds the number of subplanes in this K through one four-point line by two. This contradicts four and eliminates representative 147. In particular **signed input 2 is excluded in its entirety**. The computational part and the use of Tomar's theorem are separate from the Lean equivalence. [Tomar, Theorem A](https://www.mefyi.com/papers/projective-plane-12-subplanes/)

    c++ -std=c++20 -O3 VerifyDeletions.cpp -o /tmp/verify-order12-deletions
    /tmp/verify-order12-deletions rep30-2.txt 147 support2-cert/147.prune.deletions support2-cert/147.prune.alive
    python3 ForcedExterior.py .
    python3 FortyCompletion.py .

The alternative rank computation in the last command gives ternary incidence rank 30 for K. It is unnecessary for the contradiction. For input 0 the complete algebraic enumeration gives 1,492,528 fiber representatives, 1,476 slope orbits under the group of order 24, then 70,641 candidates before residual sign stabilizers and 63,739 uncolored isomorphism classes.

## Exclusion of the first signed input and the bound d₃ ≥ 31

For the 63,739 ordinary isomorphism classes in input 0, the 36 proved exterior profiles permit a direct projected exact-cover search. FastZero.cpp discovers branching certificates and VerifySupport.cpp independently reconstructs the rows, including the signed-profile filter. For every class except zero-based representative 63,426 this supplies a refutation. Independent replay of these **63,738** certificates visited **125,671,816** nodes.

Representative 63,426 has 33,868 candidate pencils, of which 27,433 meet the signed-profile test. In 63 batches, conditional single-block resolutions eliminate 18,999 further pencils, independently verified in **3,450,805** nodes. The surviving 8,434 force ten exterior points, namely the common fiber point with pencil size ten and nine points with pencil size twelve. Each of the 127 internal blocks again has nine exterior positions left. The forced ten and S give the same decisive incidence counts as in input 2: there are 130 four-point lines, 40 thirteen-point subplanes and four such subplanes through each line. This violates Tomar's Theorem A. The two reconstructions were computed from their respective pencils independently.

Every one of the five signed profiles for support thirty has now been excluded without H. Combining this with the earlier lower bound and the four-axis upper bound gives **31 ≤ d₃ ≤ 46**. The ambient existence question remains open. The enumeration and the geometric application of the external theorem are not Lean formalizations.

    python3 AffineZero.py systems0.txt
    python3 ZeroPencils.py profile0.txt
    python3 InitialZero.py .
    /tmp/verify-order12-deletions exception0.txt 0 zero-prune.deletions zero-prune.alive zero-initial.bin
    python3 ForcedExterior.py . --first
    python3 FortyCompletion.py . --first

The canonical representative uses the same graph6 conversion and nauty-labelg -tq rule as the other profiles. With the full tree archive the independent replay is

    /tmp/verify-support30 systems0.iso support0-cert 0 63426 profile0.txt
    /tmp/verify-support30 systems0.iso support0-cert 63427 63739 profile0.txt

For each archive stored as ordered .part files in Certificates, concatenate all parts with its prefix in lexicographic order and extract the resulting tar.xz. The full search trees and the compact root lists carry the same individual representative numbers.

The compact zero-input archive contains the ordered block masks, the permitted profiles, the certificate roots and exact node counts, and the individual deletion proof for the exceptional system. RestoreZero.cpp reconstructs the same full branching trees from those short records; VerifySupport.cpp independently replays them. The following two commands restore an arbitrary half-open interval (shown for the first fifty systems).

    c++ -std=c++20 -O3 RestoreZero.cpp -o /tmp/restore-order12-trees
    /tmp/restore-order12-trees systems0.iso profile0.txt zero-root-certificates.txt trees 0 50
    /tmp/verify-support30 systems0.iso trees 0 50 profile0.txt

A second enumeration audit sums the orbit sizes of all 63,739 input-zero graphs. The ten named three-point fibers have 12 choices for each of six Latin squares of order three and 72 choices for each of four ordered pairs of orthogonal squares. This gives 80,244,904,034,304 labeled systems. Fiber and label symmetries have order 24·6¹⁰. For each distinct uncolored incidence graph, its orbit of labeled systems has size at least 24·6¹⁰ divided by its graph automorphism order. Summing these lower bounds gives exactly 80,244,904,034,304. Distinct graphs have disjoint orbits, so the mass exhausts the possibilities even without assuming all graph automorphisms preserve the labels. OrbitMass.py also verifies the block-type counts and all 435 point pairs on every representative. support30-orbit-sizes.txt records the independent nauty-countg --a computation.

ArcFortyWitness.lean verifies directly for both exceptional arc tables that three distinct embedded thirteen-point designs share the displayed four-point line. It checks their point pairs, line intersections and embeddings. Both proofs were replayed by leanchecker and use no axioms. This small formal certificate treats the finite configurations after reconstruction. The preceding reductions, search coverage and Tomar's theorem are separate parts of the argument.
