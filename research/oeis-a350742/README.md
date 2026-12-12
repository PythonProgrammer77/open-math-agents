# Low values in the Sisyphus sequence with square increments

The original question asks whether the sequence tends to infinity. The following unconditional result concerns the prescribed initial state (1,0). For every positive bound B and natural q, every sufficiently long prefix of length N has at most N/q terms at or below B. This leaves open whether each bound is visited only finitely often. The official_density_zero theorem is in OfficialDensity.lean. All ten research modules passed pinned Lean with standard axioms.

## Proof

After consuming the first square, write u(k) for the odd value immediately before adding (2k)², for k starting at 1. The next two additions consume (2k)² and (2k+1)², followed by the maximal run of halvings. Put c(k) = 8k²+4k+1. Then 2^s(k) u(k+1) = u(k)+c(k), with s(k) the full 2-adic valuation. Orbit.lean reconstructs the original sequence at the exact physical times. Reverse.lean proves that each odd endpoint has at most one predecessor between 0 and c(k).

Compare two runs at different starting indices, with identical halving depths during a nonempty block. If their initial values agree, strict increase of c makes their endpoint values distinct. Thus the starting value, ending value, block length and halving depths identify the starting index. When k≤2^L, the depth is at most 2L+5.

Partition the first N indices into blocks of length D. Count the last bounded value in each block separately. Pair each other bounded value with a later one in the same block. For fixed B and D the number of such pairs is bounded by a polynomial in log N, by the preceding uniqueness. The upper density is at most 1/D for every D. Finally every small original term occurs at a marker, one step after it, or within B halvings before a small marker. The resulting finite multiplicity gives the assertion for the original sequence.

## What prevents a full proof

Envelope.lean proves u(k)+28k ≤ 8k²+41. For k=q·2^m with k≥2 the next odd value cannot be q². In that case 2^s(k)q² would lie strictly between 8k² and 16k², which are consecutive powers of two times q².

Template.lean and Late.lean prove a limitation of local applications of that bound. For every d and bound N there exists k≥N and a d-step backward suffix that respects the strict envelope and goes to 1 at pair k+1. The initial state of this suffix is free. To construct it, take k=5t with t an arbitrarily large power of two. The normalized leading coefficients of its backward quadratic polynomials run through a ten-element doubling orbit modulo 25. The lower-order coefficients stay finite for each fixed d. A full proof must use additional information from the long history of the prescribed seed to exclude sparse returns.

reverse.py matches all 10,000 published terms and independently checks 999,999 inverse steps. returns.cpp searches periodic visits from free seeds. Among others, a seed of 1 at pair 299 returns to 1 at pair 475. verify-scale.py checks the explicit suffix construction at lengths up to 250. These computations illustrate the theorems and do not decide the full question.

The original square-increment sequence is [OEIS A350742](https://oeis.org/A350742). The two-addition compression adapts [Ben Chaffin’s method for the linear-increment sibling](https://benchaffin.com/sisyphus/sisyphus.html). [Upstream reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/158406) provided the official context and the two deep-halving subcases. The OEIS history, upstream proof paths and PRs, sibling sequences, public Lean search, Palomar and preprint search revealed no proof of divergence.
