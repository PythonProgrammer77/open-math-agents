# Signed two-point designs under H

Assume H: all constant-line-sum ternary words of weight less than forty are sums of at most three signed lines. Write F for the syndrome-one words of weight 40. For each point i let pᵢ and nᵢ count the words positive and negative there. Then the supports of F form a 2-(157,40,109690952800) design. In particular |F|=1722147958960 and every point is in 438763811200 supports. Moreover for each point i, among the words positive at i, **exactly pᵢ/4 contain each other point**. The analogous statement holds for nᵢ. Both pᵢ and nᵢ must be divisible by four at every point. No assertion here requires that H holds in general.

## The unsigned pair calculation

Shorten the kernel at two distinct points. This gives a 76-dimensional ternary code on 155 points whose weights are multiples of three. The two evaluations on the kernel are independent: a dependence would give a word of weight one or two in its dual, the line span. The dual of the shortening is the punctured 79-dimensional line span. Its projection is injective by the small-weight classification. For each pair, all shortened kernel weights below 40 and all punctured dual weights through 37 are sparse and hence fixed by the incidence axioms. A word of punctured weight 38 comes exactly from a weight-40 word marked at both chosen points.

Write Kⱼⁿ(i) for the coefficient of tʲ in (1−t)ⁱ(1+2t)ⁿ⁻ⁱ. Expand the degree-38 polynomial which on weights i=3r is 3⁷⁶·C(51−r,38) in the Kⱼ¹⁵⁵ basis. Its leading multiplier is one. Summing it over the shortening and using MacWilliams expresses the dual coefficient of weight 38 by the sparse lower-weight counts. The polynomial vanishes for r≥14. The exact result is 219381905600. Negation halves it for the syndrome-one coset. [Coefficient certificate and verifier](PairDesign.py)

For the sparse counts, a line is on neither of two points, on the first only, the second only, or both. These classes have sizes 132,12,12,1. To count concurrent triples, classify the common point as one of the two chosen points, another point on their joining line, or a point off it. The four classes have sizes 1,1,11,144. The corresponding pencils have tag multiplicities (0,12,0,1), (0,0,12,1), (12,0,0,1), (11,1,1,0). Counting ordered choices and dividing by the number of orders counts each signed combination once. A sum of up to six distinct nonradial or radial lines has private points, so distinct reduced signed triples cannot give the same word. [Sparse counts](MarkedPairSparse.py)

## Marking each sign separately

Fix points i,j and signs e,h in {+1,−1}. Impose f(i)=es, f(j)=hs where s is the syndrome. On the 155 other positions retain f, and append s as coordinate 156. This is a self-orthogonal code U of dimension 77. The evaluations f(i)−es and f(j)−hs are independent: on the full line space a relation is witnessed in the extended code by a word of weight at most three, or directly by testing lines on neither point and on exactly one. Its dual is obtained from every f in D by appending ef(i)+hf(j)−s instead. The dot product with U vanishes; the map is injective by the minimum weight of D, giving dimension 79. In the four discriminant classes up to negation the squared norm is 2(ef(i)−s)(hf(j)−s). Consequently the isotropic part of U's dual has enumerator Wᵢ+Wⱼ−U, where the two W are the respective sign-constrained self-dual single-point punctures.

Let Dⱼ now denote the ordinary dual coefficient. Take the degree-39 polynomial which on 3r equals 3⁷⁸·C(52−r,39). Its Krawtchouk coefficients c₃₉ and c₃₈ are 1 and 4. The other 38 coefficients are supplied explicitly. The annihilator vanishes at all allowed weights above 39. MacWilliams gives

    4(D₃₈−U₃₉) + Wᵢ,₃₉ + Wⱼ,₃₉
      = 3 ∑ᵣ₌₀¹² C(52−r,39) U₃ᵣ − ∑ⱼ₌₀³⁷ cⱼ Dⱼ.

All coefficients on the right come from sparse words. The four sign choices each give 877528250720. The sparse part of D₃₈ is 157080. Its other words come from weight forty with the signs opposite to (e,h) at the marked points. U₃₉ comes from the words having exactly (e,h) there. If Cₑₕ counts the words of F with those signs and Pᵢᵉ is the corresponding one-point count, then, writing λ=109690952800, every pair satisfies

    C₋ₑ,₋ₕ − Cₑₕ = λ − (Pᵢᵉ + Pⱼʰ)/4.

Combine the (++), (+−) equations, the unsigned pair total λ, and the one-point replication 4λ. This yields C₊₊+C₊₋=pᵢ/4 and its other sign and point variants. It also gives the linear identity 4 ∑_{f containing i} a(f)=3pᵢ+∑ⱼpⱼ, with a(f) the number of positives of f. The independent 52-multiplier certificate checks the full set of variables for the (++) moment. PairMoment.lean kernel-checks the numerical degree-39 identity at every allowed weight, its constant for (++), and the conditional parity deduction. The geometric and coding derivation of the signed design remains a written proof. Classical background on harmonic weight enumerators is in [Bachoc's paper](https://www.math.u-bordeaux.fr/~cbachocb/articles/johnson.pdf).

## Excluded and surviving spectra

The archived coupled complete spectrum has 36952646465722 incidences at positive points, congruent to two modulo four. Thus **that complete spectrum is excluded for every placement on the points**. Even the weaker (++) congruence alone excludes 11946 of 12246 pairs in its archived point-population choice.

Allowing the complete spectrum to change, the archived packing spectrum has 36952646465752 positive incidences, divisible by four. The new explicit integer witness uses this spectrum. All signed-composition point totals agree; at every pair all nine sign cells are nonnegative integers. All 12246 pairs have the required incidence totals. All row sums of the four marked sign combinations, including the two mixed signs, agree with the point-by-composition counts. Twelve distinct ordinary spectra suffice for the four sign choices across all pairs; the checker verifies every MacWilliams coefficient against the common dual, exact sparse lower layers, nonnegativity, parity, and cardinalities. This witness realizes these projected constraints. A common family of words on 157 points, its three-point marginals, and the previously archived higher-genus data for another spectrum are additional requirements. [Full integer witness and replay](RepairPairPopulations.py)

    python3 PairDesign.py
    python3 SignedPairDesign.py
    python3 SharedPencilCertificate.py
    python3 MarkedPairSparse.py
    python3 SharedPencilWitness.py
    python3 RepairPairPopulations.py

The last command uses python-flint for exact rational linear algebra. A three-design with these parameters is impossible because its triple multiplicity would be 833651241280/31. The unsigned three-point shortening identity alone cancels that triple term, so further labeled relations would be needed to force such a design.

## Why the three-point equations do not force a three-design

For every fixed pair, the 155 triple multiplicities sum to 38λ. Their mean is 26,891,975,525 + 5/31. Thus every pair must have at least two different multiplicities among its possible third points. To test whether this is impossible, retain all signs at three distinguished positions, retain the syndrome, and retain ordinary weight on the other 154. Extend the line span by its syndrome coordinate with the negative dot product there. This gives a self-dual space of dimension 79 on 158 positions. The Fourier equation on the four distinguished symbols uses the phase −st+∑xⱼyⱼ and the ternary Krawtchouk transform on the 154 unmarked positions.

Look for changes which preserve **every** two-coordinate projection and all word populations below weight 40. At fixed full weight the per-symbol contrasts (−2,1,1) and (0,1,−1) each sum to zero. Symmetric tensors of these three times give four coordinates indexed by the number of odd factors. Negation leaves two in syndrome zero and four in the two conjugate nonzero syndromes together. The ordinary Fourier equations and the finite length give 2,488 homogeneous rows on 238 unknowns. Independent modular elimination and four integer solutions prove rank exactly 234. The four degree-three components at weight 40 can each change by one while keeping the other three fixed. In particular one direction changes the unsigned triple multiplicity by eight.

These moves can preserve pair sums throughout the same labeled point set: fix three disjoint pairs of points, take their eight transversals, and apply one symmetric tensor solution with alternating sign according to the chosen endpoints. Above any two fixed endpoints the two nonzero changes cancel. Choosing the six points on the same line also preserves the distinction between collinear and noncollinear triples in these pair sums. This is an integer direction of the equalities. Whether nonnegative full tables can move that way depends on their starting coefficients and further geometric data. The forced third-point counts would be determined by their sums on every actual line because the plane incidence matrix is invertible over the rationals. Joint constraints on those line sums are missing. [Four explicit directions and independent verifier](TripleHarmonic.py)

    python3 TripleHarmonic.py

PairMoment.lean additionally kernel-checks the degree-38 arithmetic at all 52 allowed weights, its unsigned pair count, the other two signed constants up to point interchange, and the deduction of the one-quarter incidence rule. The full translation from arbitrary projective-plane axioms to the coding hypotheses is recorded here as mathematics.
