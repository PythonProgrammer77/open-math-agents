# Order 12 and three independent kernel words on 30 points

## Scope

Assume a projective plane of order 12 and a ternary subspace U of dimension three in the kernel of its line-by-point incidence matrix. Suppose the union S of the supports in U has size 30. This case matters for testing equality in the reported bound d3 >= 30. It needs no hypothesis about signed sums of three lines.

This note gives a reproducible finite reduction, conditional on the familiar small-weight facts in [the project record](https://github.com/PythonProgrammer77/open-math-agents/blob/b6cf83fe8f0eac29c05d9c990a4eea6ff9491cca/research/Erdos723Order12/Overlap/Rank24.md). Every nonzero kernel word has weight at least 18, weight 21 is impossible, and weight 18 has nine entries of each sign with at most three support points on a line. The calculation has not been formalized in Lean. No priority claim is made.

**Result of the finite reduction.** Up to a basis change and overall sign, five inputs for the multiplicities of ternary labels survive the stated tests. Every line meets S in 0, 2, 3 or 4 points. The respective counts are 30, 27, 64 and 36. Each input admits at least one realization of the pair and point constraints inside S. Existence of a compatible exterior geometry remains open.

Run Python 3.10 or newer with assertions enabled.

    python Erdos723_Support30.py --export support30.json

The JSON indices start at zero. For an example, point i has vector labels[point_labels[i]]. The entries of patterns are vector indices, with repetitions allowed. The entries of example_blocks are distinct point indices within each block. Enumerate all possible block systems from the patterns for an exhaustive extension test. The examples alone do not suffice.

## Why the enumeration covers every case

A basis of U labels each point of S by a nonzero column in F3^3. The sum of the columns on every line is zero. The 13 one-dimensional directions of linear functionals on these columns give the 13 projective words, also called rays. Each point contributes to nine ray weights. Kernel weights are divisible by three by self-orthogonality. Thus the weights are 18+3w with w in {0,2,3,4} and the 13 values of w sum to 12.

For a projective column direction p let m(p) count its occurrences, combining both signs. The four ray kernels containing p count it four times and every other projective direction once. Summing their zero counts gives

    30 + 3m(p) = sum over a perpendicular to p of (30 - wt(a)).
    m(p) = 6 - sum over a perpendicular to p of w(a).

Reject negative multiplicities. The 2,886 remaining weight assignments form six orbits under the 5,616 projective changes of basis. The script generates every invertible matrix up to common sign and checks orbit coverage. The dual change of basis transports columns by the inverse transpose. For each representative split each m(p) into its positive and negative multiplicities, requiring balance on all weight-18 rays. In total 136 signings are tested before quotienting by overall sign.

For each signing enumerate all multisets of 2 through 13 available labels summing to zero with at most three hits per weight-18 ray. A singleton is impossible. For each occupied label x, fix a point carrying x. Its 13 lines partition the remaining 29 labels after removing one x from each line through the point. Enumerate all these partitions by branching on a remaining label with the fewest compatible blocks. The ordering restriction only sorts choices containing the same pivot label. Any unordered partition can follow this rule by taking its first remaining compatible block containing that pivot.

For a candidate block pattern B with r copies of x, each actual copy of B contributes r incidences at x-labeled points. Multiply the smallest and largest occurrences of B in one pencil at x by the population of x and divide by r, rounding inward. Intersect the bounds over all labels of B. Charge the resulting lower bounds to the total number of pairs of each label type. Residual pair capacities give upper bounds. For a possible block of length above four, also require that the same-label pairs can be exhausted with at least one such block within the bounds. These are all necessary tests.

The program checks that in all surviving cases blocks of size above four have been excluded. Opposite labels can meet only in blocks of size two, and their pair count is 27. The identities for total incidences and pairs give

    2*27 + 3b3 + 4b4 = 390
    27 + 3b3 + 6b4 = 435

so b3 = 64 and b4 = 36. Exactly 127 lines meet S. A point with t opposite-labeled partners lies in t pairs, 10-2t triples and 3+t quadruples. A separate construction searches for one point-level example per input. The verifier checks all 435 point pairs, the 13 incidences at each point, every block sum, and all 13 ray weights for each example.

## Exterior extension test

For any such 127-block system on S, disjoint blocks meet outside S at one point. Their pair count is

    binom(127,2) - 30*binom(13,2) = 5661.

Each of the 127 exterior points partitions S into k blocks, with 8 <= k <= 13. Select 127 partitions so every unordered disjoint block pair occurs together exactly once. A block of size b occurs 13-b times. This also follows by counting the point partners outside it. Across the partitions the sums of 1, k and binom(k,2) are respectively 127, 1261 and 5661. If n_k counts partitions of size k, then

    3 n8 + n9 + n12 + 3 n13 = 36
    2 n8 + n9 - n11 - 2 n12 - 3 n13 = 9.

For a fixed block B of size b, it has 126-12b disjoint companions. Hence the sum of 10-k over selected partitions containing B equals 3b-9. In particular each quadruple needs a total deficit of 3. These equations can prune local searches before any global solver is used.

Finally the 30 lines missing S must cover exactly the remaining exterior point pairs. Make a graph with the 127 selected partitions as vertices and adjacency when they share no block. Decompose its edges into 30 cliques of size 13, each vertex lying in 13-k cliques. Such a completion gives 157 lines of size 13 with every pair of points covered once, which is sufficient for a projective plane of order 12. Failure for one block system only rejects that system. Failure for all systems in all five inputs would exclude support 30 and raise the reported lower bound to 31, leaving the full problem open.
