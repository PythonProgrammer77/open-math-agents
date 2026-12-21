# Signed incidences on a common point set

Research by PythonProgrammer77 on the order-twelve problem, 21 December 2026. Let N have rows indexed by lines. Over the ternary field its kernel C has dimension 78, is totally isotropic, and its orthogonal D is the 79-dimensional space of constant-line-sum words. A word of syndrome one evaluates to one on every line. The conclusions in the next section allow arbitrary ternary spectra.

## Two identities free of the sparsity hypothesis

Call a word sparse when it is a sum of at most three signed line indicators. Let F contain all nonsparse syndrome-one words through weight 40, and let E contain one representative from each pair ±g of nonsparse kernel words through 39. For a word of weight 3k or 3k+1 write

    h(k) = binom(51-k,38),    b(k) = binom(51-k,39).

A binomial coefficient is zero when the top index is smaller than the lower one. At distinct points u,v write t for the number of the two points in the support of the word being summed. Then

    sum_F [b(k) + h(k) [t=2]] + sum_E [b(k-1) - 2 h(k) [t=0]]
        = 109690952800.                                           (1)

There is a separate signed identity for every ordered pair u,v. Here f(u) is the integer 0, 1 or −1, and the color at u is retained.

    sum_F h(k) f(u) (52 [v in supp(f)] - k) = 0.                 (2)

In particular, summing (1) over v distinct from u shows that

    sum_F k h(k) [u in supp(f)] + 2 sum_E (52-k) h(k) [u in supp(g)]

has the same value at each of the 157 points. Both summands are nonnegative. If a point has nonzero signed total sum_F k h(k) f(u), then it shares at least one support from F with every other point, by (2). Whether that total is nonzero at every point remains open.

For (1), shorten C at u and v and use the degree-38 dual identity for the length-155 shortening of dimension 76. Its coefficient at j=3k,3k+1,3k+2 is b(k). A word meeting the pair t times punctures to weight w-t. On the primal side a kernel word avoiding both points contributes h(k). Pascal's identity gives b(k-1)=b(k)+h(k), so the punctured-dual contribution minus the shortened-primal contribution is the bracket in (1). A sparse signed-line census gives −219381905600 before combining opposite syndromes. Negation pairs all the nonsparse contributions. All larger weights contribute zero.

For (2), use the four choices (e,h) of signs at the two points in the dimension-77 length-156 code from the signed two-point construction. Its words are obtained by retaining the unmarked coordinates of a word f satisfying e f(u)=h f(v)=s and appending its syndrome s. Its dual uses every word, appending e f(u)+h f(v)-s. The degree-39 identity equates three times the weighted primal counts to the weighted dual counts. At degree 3k the dual coefficient is U(k)=binom(52-k,39); at 3k+1 and 3k+2 it is 4U(k+1). Take the residual primal-minus-dual for (++), subtract (--), add (+−), and subtract (−+). Every kernel word cancels. For a syndrome-one word, multiplication by 13 gives exactly twice the summand of (2), by direct checking of the nine ordered coordinate states. Opposite nonzero syndromes contribute equally. The sparse signed words contribute zero for each ordered pair. The checker independently verifies both transformations at all permitted ternary weights and marks, including the boundaries at weights 39 and 40. [Coordinate coefficient verifier](WeightedPair.py) · [Underlying dual codes and sparse counts](PairDesign.md)

## Gram obstructions, including exact tests on the packing spectrum

For any family of syndrome-one words, put their signed integer values in the rows of F and put Y=F−1, subtracting one in every entry. Every row of Y lies in C after reduction modulo three. Thus for any two such families their centered point Gram matrices multiply to zero over the ternary field. In particular K=YᵀY satisfies K²=0. Moreover N K Nᵀ vanishes modulo nine since all entries of NYᵀ are divisible by three. For any subfamily of m words with a specified composition, its vector of positive counts minus negative counts minus m in each coordinate belongs to C modulo three. The matrix product theorem follows from the order-12 projective plane axioms in Lean. [CommonPairGram.lean](CommonPairGram.lean)

Under H, apply these statements to the M=1722147958960 syndrome-one words of weight forty. Their supports have replication r=4λ, pair multiplicity λ=109690952800, and obey the signed quarter rule. Let p_i count positives at i and A count positive-positive incidences, with diagonal p_i. Then

    K_ii = M + 3r - 4p_i,
    K_ij = 4A_ij - 5(p_i+p_j)/2 + M + 2r + λ             (i≠j).

Indeed, writing S for the support indicator matrix and P for the positive indicators gives F=2P−S, and (SᵀP)_ij=p_j/4 away from the diagonal. Modulo three, K_ij=A_ij−p_i−p_j+M at every pair including the diagonal. Also Np=M1 because the sum of the signed rows has incidence M1, that sum is 2p−r1, and r≡M modulo three. Consequently each column of A lies in D and rank A≤79.

The previous packing-spectrum assignment has rank(A)=157, rank(K)=156 and rank(K²)=156 modulo three. Entry (1,0) of K² is 2. Independently, five composition vectors from that assignment are constant and nonzero at 156 points and zero at the exceptional point modulo three. Such a vector in C would place a singleton in D, which is forbidden by the minimum weight 13. This also excludes the same composition-by-point assignment with *any* choice of pair counts.

There is a different integer assignment for the same packing spectrum. At each coordinate all eight signed composition totals minus their population vanish modulo three. Its A is the all-ones matrix modulo three. Take v to be an integer difference of two intersecting lines with twelve private points on each, and w to be the difference of one private point of the first line and one exterior point. Label the points as in the verifier. The new table satisfies, entry by entry,

    K ≡ 6(vwᵀ+wvᵀ) (mod 9).

Thus N K Nᵀ vanishes modulo nine for *every* hypothetical plane consistent with these two chosen lines, since Nv≡0 modulo three. The checker replays all 12,246 integer pair tables, all composition-by-point totals, and all four signed neighboring-code projections, which use 40 distinct complete ordinary spectra. This gives a surviving assignment for these conditions; it supplies neither the words nor their lines. [Explicit integer assignment](incidence-pair-mod9.json) · [Construction and replay](IncidencePairGram.py)

    python3 WeightedPair.py
    python3 IncidencePairGram.py
    python3 IncidencePairGram.py --build

The Gram verifier uses python-flint. The weighted verifier uses the Python standard library. The plane existence question and the universal forcing argument for the 13-point configuration are open here.

## Coverage at an arbitrary point

The common value of the nonnegative point total after (2) has an unconditional lower bound. Let c_k be the positive coefficients of the global forcing identity sum_F c_k−2 sum_E c_k=1722147958960 from the earlier moment certificate. Since k≥8 for F, the minimum of (3k+1)k h(k)/c_k over k=8,...,13 is 15600/187. Averaging over all 157 points gives a lower bound of 15556171488000/17 for the point total. A single term contributes at most 4174925040 (the kernel range starts at k=6). Thus each point is on at least 220 distinct projective nonsparse words from F or E. A point O missed by F would make the entire signed vector sum_F k h(k) f zero, by putting v=O in (2). This also makes the scalar sum_F k h(k)(a−b) zero.

A rational solution survives with O missed by all of F. It satisfies the full complete Fourier transform, the 2053 signed transfer and capacity inequalities, the global forcing and point equations and the scalar signed sum above. In each marked composition it satisfies both the ordinary and the pointed incidence moments. Flags (O on or off the line, i positives, j negatives) have common counts throughout the order-three translation and sign-reversal orbit. There are 15 positive marked-word populations and 116 positive flag orbits. The shared denominator is 3626959030140843382758544744. A floating-point run had reported infeasibility before an exact rational solver produced this witness. The populations are fractional and do not assign the remaining 156 point labels. The rational witness and the separate integer pair witness above solve different systems.

    PYTHONPATH=/path/to/python-flint python3 UncoveredPoint.py

The verifier reconstructs all flag orbits and equations directly from the saved counts. The independent pruning script tests exact pencil reachability and checks integer separating inequalities found numerically. [Rational witness](uncovered-point-rational.json) · [Exact verifier](UncoveredPoint.py) · [Pencil pruning](CenterFlagPruning.py)
