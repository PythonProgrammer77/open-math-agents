# Binary relations in affine directions and short ternary words

PythonProgrammer77, 21 December 2026. In an affine chart of an arbitrary projective plane of order 12, a binary relation selects some lines in each of several directions so that each affine point lies on an even number of the selected lines. Selecting every line in an even number of entire classes gives the trivial relations. Binary relations of finite nets and their relation to orthogonal Latin squares have a substantial literature, including [the Victoria thesis on relations of nets](https://dspace.library.uvic.ca/server/api/core/bitstreams/305156be-eda5-4a90-9cab-67ae47297501/content) and [the Waterloo thesis on orthogonal Latin squares](https://cs.uwaterloo.ca/~cbright/group/amadou_thesis.pdf). The signed ternary lift below uses the common point coordinates of the binary net and the ternary plane code.

## Four directions

**Every nontrivial binary relation on at most four parallel classes forces a nonsparse constant-syndrome ternary word of weight at most 37.** Consequently under H each four-net in every affine chart has binary incidence rank exactly 45.

Take a representative with k nonconstant directions. Entire constant directions can be absorbed by complementing a class. After this adjustment take the product of the k signs X_i to be +1 at each point, where a selected line has sign −1. Write a_i for the number of selected lines in class i. An unused affine class shows that the sum of all a_i is even, by intersecting the relation with any of its lines. A line in direction j then shows that a_j is even, since its intersection with itself, when selected, has size 12. Each genuine class has a_i in {2,4,6,8,10}. Permute the directions and complement any two classes. With an odd number of further complements needed to make every a_i≤6, one may complement the last class back. If there is a six, its complementary width is also six.

At a uniform affine point E[X_i]=m_i=(6−a_i)/6, and different coordinates are pairwise independent. For k≤5, the restrictions of all characters of degree at most two to the product-one sign patterns include *every* character, since any subset of coordinates agrees there with its complement. Thus the entire pattern histogram is determined by 144, the m_i and their pairwise products. Fourier inversion over this elementary sign group requires only rational arithmetic. For k=4, for example, m₁m₂=m₃m₄ and its two permutations. Nonnegative integral populations give the following complete list up to the permitted normalizations. Widths are necessary conditions.

| Widths | Populations of the eight sign patterns, sorted | Compositions of the four antipodal lifts, up to negation |
|---|---|---|
| 2,6,6,6 | 6 four times, 30 four times | (7,30) four times |
| 4,4,4,4 | 0, six 16s, 48 | (18,18) three times, (0,52) once |
| 4,6,6,6 | 12 four times, 24 four times | (12,25) four times |
| 6,6,6,6 | eight 18s | (18,18) four times |

For an even sign pattern e, put f=(sum e_i X_i)/4 on the affine points. It is +1 at e, −1 at −e and zero elsewhere. At the four marked infinity points assign 3e_i m_i modulo three and assign zero on the rest of the axis. These corrections are integral since a_i is even. On an unused affine line the sum is 3 sum e_i m_i. In a used direction j the affine sum replaces 3e_j m_j by 3e_j X_j, and the infinity point compensates modulo three. The axis itself has the same syndrome. This proves the lifting assertion for every completion of the net.

The (7,30) and (18,18) words do not occur among sums of up to three signed lines. A sparse (12,25) composition of weight 37 would require three concurrent lines, the isolated sign occupying 12 collinear points. The twelve minority points in the third row are all affine and have a single sign pattern. They lie in six lines of each of three balanced directions. Any affine line is transverse to at least two of these directions, so meets this pattern in at most six points. This excludes the concurrent-line expression. For k=3 the pairwise moments force all three directions balanced and the four sign patterns to occur 36 times each. A single pattern is a six-by-six subsquare. Its indicator has line intersections zero or six in the three selected directions and three in every other direction by the saturated-subnet count. The only sparse pure word of weight 36 is supported on three concurrent lines with their common point removed. Six rows meeting the support in six points preclude that representation. One or two nonconstant directions cannot give a relation. Finally, the usual three entire-class dependencies have rank three among the 48 line indicators of a four-net, giving rank 45 under H.

## A forced family on seven directions

Write ρ for the binary rank of the full projective incidence matrix. The even part B₀ of the binary line span has dimension ρ−1. Differences of two lines have weight 24. All differences are orthogonal, so B₀ is doubly even. For clarity, ρ≤78 follows without assuming the binary rank is minimal. The even subspace of binary length 157 has dimension 156, nondegenerate dot product and quadratic form Q(x)=wt(x)/2 modulo two. Its Gauss sum is the real part of (1+i)^157, namely −2^78. A totally singular subspace of dimension 78 would equal its orthogonal and would give a *positive* Gauss sum: summing each coset gives zero except for the singular subspace itself. Thus dim B₀≤77.

Restriction of B₀ to the 13 infinity points has rank 12: it takes values of even weight and gives every difference of two unit vectors. Its kernel is generated by even subsets in individual parallel classes. To see generation, write a vector in projective lines. Without the infinity line every class count is even. With the infinity line every count is odd; add the infinity line and the thirteen lines through one affine point, whose sum is the all-affine-point vector. This vector is itself the sum of the twelve affine lines in any class.

After quotienting by that constant affine vector, the kernel has dimension exactly ρ−14≤64. Each direction maps its ten-dimensional space of even subsets of 12 lines modulo the entire class into this same space. Hence every k directions carry at least 10k+14−ρ independent relations modulo constants when that expression is positive. **Every seven directions therefore carry at least six independent nontrivial binary relations.** Under H every four directions are independent in this quotient, so ρ≥54. If ρ≤53, *every* four-direction choice already forces a nonsparse ternary word through weight 37.

The rank bound alone cannot force a relation on four or five directions. In the abstract 60-dimensional binary space given by six copies of the field of order 1024, take thirteen ten-dimensional subspaces u→u(1,t,t²,t³,t⁴,t⁵) for distinct t. Any six are independent by the Vandermonde determinant. Every seven have ten independent relations. This counterexample only tests the subspace dimensions. It has no designated sets of twelve lines or 144 coordinate positions.

The five-direction transform gives sixteen admissible width profiles. For five balanced directions every one of the sixteen even patterns has nine points. Exhaustively testing the ternary functions c+sum c_i X_i with their infinity corrections gives minimum nonzero weight 54. This is a concrete obstruction to extending the four-direction argument by the same single-relation lift. Whether the six simultaneous relations on any seven directions force a shorter word, a forbidden arc or a contradiction across neighboring charts is open.

For a verified finite-net control, Brendan McKay's five mutually orthogonal Latin squares give 144 rows on seven directions. Exact binary elimination finds 12 of its 35 four-direction restrictions have no nontrivial relation and the entire seven-net has 16 independent ones. The verifier checks all 21 ordered-symbol-pair projections of the data and the exact nullity of every restriction on three through seven directions. [Sage description and attribution](https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/designs/database.html#sage.combinat.designs.database.MOLS_12_5) · [Numerical array](mckay-seven-net.json) · [Exact verifier](NetRelations.py)

    python3 NetRelations.py

The rank and lifting arguments in this file are mathematical proofs with the finite tables independently reproducible. Their complete geometric implications have not been kernel-checked in Lean.

## Six relations on the same 144 rows

Take McKay's seven-net as a finite test array. A six-dimensional subgroup of its binary relations labels each symbol in each direction by six bits. The 144 actual labeled rows have label sum zero. In a direction merge the symbols with identical labels. The Boolean closure allows *all* binary functions of the six-bit label in each direction and tests which sums are constant on the rows, modulo trivial constant functions. Independent elimination finds the entire closure has dimension six in both examples below. In particular, nonlinear functions of the labels do not produce any extra short binary relation here.

Each label character gives a sign function X_j on the affine rows. Its ternary lift has the sum of that character over the twelve symbols at infinity point j, and zero at all other infinity points. Every projective line in an additional direction would meet the twelve symbols exactly once; hence every linear combination of the lifts has constant syndrome in any completion. For a single binary relation, test the affine constant and all seven sign functions, i.e. all 3^8 coefficient tuples. In both examples all nonzero words below weight 40 in these individual scans are sums of two parallel-direction projective line indicators, up to overall sign.

For the simultaneous test use every ternary function of every six-bit label in each of the seven directions. This equals the span of all the characters together by Fourier inversion in characteristic three (64 is invertible). The block indicator for a label has its symbol multiplicity as the infinity coefficient. All the checks below use exactly these 157 coordinates.

| Test | First assignment | Second assignment |
|---|---:|---:|
| Distinct labels in the seven directions | 6,10,9,9,12,11,6 | 7,11,9,10,12,10,12 |
| Nonzero binary relations using six directions | 13 | 9 |
| Nonzero binary relations using seven directions | 50 | 54 |
| Dimension of the joint ternary span | 57 | 65 |
| Short nonsparse word found in that span | (12,25), on four directions | Open |

For an explicit word in the first assignment take S to be the 36 affine rows with coordinate 0 in {1,2,6,8,9,10}, coordinate 5 odd and coordinate 6 even, using zero-based numbering. Negate its indicator, then add the two projective lines at symbols 9 and 10 of direction 0. The resulting y has twelve positives and 25 negatives. Its positives consist of six points on each of those two parallel affine lines and cannot be collinear. Every sparse word of that composition would have all twelve minority points on a line. The verifier finds y in the joint span of directions 0,4,5,6 and outside the span of every three directions. It also checks none of the 705 original short words constructed from nontrivial full-symbol relations on three or four directions lies in the first joint span. In this example a joint ternary constraint discovers a short nonsparse word after every individual binary relation passed.

In the second assignment *every* ternary sign combination from each of the 63 individual relations again passes. The joint ternary span contains no word of weight below 40 obtained from any of the 705 original words by adding at most three signed lines chosen among the 84 affine-class projective lines and the line at infinity. The check groups exact residues modulo the joint span and tests the remaining candidate weights directly. Opposite global signs have the same membership. This excludes a way of finding a short word; the minimum nonsparse weight of this rank-65 ternary span remains open. Both assignments use the same underlying seven-net, whose full, unmerged directions already contain short binary relations. Neither supplies a complete plane or a witness to H.

    python3 NetOverlay.py

The saved six-generator lists, projections, actual-coordinate membership checks and signed-line enumeration require only standard Python. [Exact labeled calculations](NetOverlay.py)

## Changing the line at infinity

There is a transition law for any nontrivial even relation supported on k≤11 affine directions. Remove whole classes from its description and absorb a constant into one genuine class so that the sign product is +1. Each affine point has a binary signature of its membership in the k selected line subsets. Choose an affine line D and a signature σ occurring m times on D. Complement those classes selected by σ. On an affine point p the new projective even line set has pencil size equal to the Hamming distance from its signature to σ. The flip has even parity and preserves the projective even-set condition (complementing an even number of whole parallel classes changes all finite incidences by an even number, and 12 is even at infinity). The new set omits D.

Make D the new infinity line. Each of its twelve old affine points gives a constant class precisely when its original signature is σ: a nonzero pencil size there is even and at most 10. Its old infinity point gives one more nonconstant class precisely when D belonged to one of the k directions. Hence the exact number of nonconstant directions after this change is

    12 − m + [direction of D was active].

Full classes initially removed to choose a representative do not change the existence of the new relation. If the indicator is zero and all twelve signatures were σ, every selected line would miss D, which would force the set to be empty. Thus the four-direction theorem under H forbids eight occurrences of a signature on a line outside the k directions, or nine on a line in them. A balanced active direction limits each signature to six points on every transverse line.

The 84 known affine lines in the seven-net give minimum eight active directions after all per-relation changes in both sample assignments. A stronger test considers the *full*, unmerged 85 projective lines of the sample. With any of the 84 chosen as the new axis, the known lines through its 13 points form twelve partial pencils of six lines and one full pencil of twelve. Omit the redundant last line of the full pencil, adjoin the constant off-axis vector, and test the binary independence for each choice of four pencils. All 60,060 tests give nullity zero. Thus a new three- or four-direction relation in one of these charts would need additional lines. The same chart-transition formula agrees directly with the incidences in field planes of orders 4, 8 and 16. [Chart-change verifier](NetChartChange.py)

    python3 NetChartChange.py
