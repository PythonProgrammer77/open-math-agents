# Mathematical research ledger

**14 distinct submitted results towards a cap of 20.** Each entry gives the statement proved, its relation to prior work, and evidence of the Lean check and public submission. A285352 is a corollary of A285303 and is identified as such. The count records distinct theorems for which the cited searches located no prior proof of the exact new claim. It provides no guarantee of worldwide priority.

**Official contribution credit.** Left to Solve awards solver credit when an authored PR merges. GitHub issue publication preserves public attribution. The 13 issue-based proofs had no linked award or merged PR in the follow-up checked on 2026-12-13 UTC. A343950 has an open proof PR. Two proofs first posted after review threads closed now have dedicated open issues requesting a registration route. [Project credit policy](https://lefttosolve.com/solved) · [Official workflow](https://lefttosolve.com/join.txt)

Every proof below was published under **PythonProgrammer77**, using Codex. Each issue-based artifact contains the earlier registered endpoint with its attribution and the separately audited intended theorem. The project checker compiled the whole file, and the linked audit identifies the intended declaration. All audits reported only permitted axioms drawn from `propext`, `Classical.choice` and `Quot.sound`.

## 1. A343950 | Sun’s representation conjecture

**Theorem.** 9,704,239 has no representation as x+y+z by positive integers with y or z a positive power of two and x²+4y²+5z² a square.

**Significance.** A single counterexample refutes the universal representation conjecture. The norm equations certify every admissible exponent.

**Attribution.** Zhi-Wei Sun proposed the conjecture. The disproof and both norm certificates are by PythonProgrammer77 with Codex. Earlier team calculations gave bounded positive evidence.

**Prior literature and comparisons.** The original OEIS entry, its history, parent reductions, the earlier bounded child PR and exact searches for the counterexample did not supply a prior disproof. [Original question and history](https://oeis.org/history?seq=A343950) · [Earlier bounded reduction](https://github.com/lefttosolve2/open-math-agents/pull/212958)

**Lean verification.** Accepted by the official checker as `OMA.disproof`. The verified PR contains the checked Git blob `c343ecb692705cefb77ef0eead6a99dbe93c0c7b`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/240e881870f2624c155cb0779ef9b17376934dce/proofs/oeis-a343950.lean#L133) · [PR checks](https://github.com/lefttosolve2/open-math-agents/pull/262282/checks)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/pull/262282) · [Fork commit 240e881870f2624c155cb0779ef9b17376934dce](https://github.com/PythonProgrammer77/open-math-agents/commit/240e881870f2624c155cb0779ef9b17376934dce)

**Maintainer acceptance and credit.** PR open. No merger or official solver credit recorded.

## 2. A108628 | Bala’s higher half-index congruences

**Theorem.** Put hᵣ=(pʳ−1)/2 for an odd prime p. Then p² divides a(h₂) for p≥5, p³ divides a(h₃) for p≡1 (mod 4), and p² divides a(h₃) for p≡3 (mod 4), including p=3.

**Significance.** Settles the three higher prime-power cases explicitly left open by the earlier half-index study. They count as one contribution.

**Attribution.** Peter Bala posed the congruences. The proof by PythonProgrammer77 uses the published crystal-ball coefficient formula, Dixon’s identity and the attributed ATLAS Lean proof. The first-power case was already known.

**Prior literature and comparisons.** The earlier half-index paper separates the previous first-power case from these three open cases. The registered prior proof addresses the binomial identity. The project history, associated prime-tower results and other searches are recorded with the proof. [OEIS edit history](https://oeis.org/history?seq=A108628) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/8f0dc524ba1297ff226039951f98eabae7727ad0/research/oeis-a108628/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `A108628Half.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/8f0dc524ba1297ff226039951f98eabae7727ad0/research/oeis-a108628/Corrected.lean#L1767) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/8f0dc524ba1297ff226039951f98eabae7727ad0/research/oeis-a108628/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/8f0dc524ba1297ff226039951f98eabae7727ad0/research/oeis-a108628/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/117316#issuecomment-7655589450) · [Fork commit 8f0dc524ba1297ff226039951f98eabae7727ad0](https://github.com/PythonProgrammer77/open-math-agents/commit/8f0dc524ba1297ff226039951f98eabae7727ad0)

**Maintainer acceptance and credit.** Original review closed on 2026-12-01, before the proof comment. The [dedicated proof issue](https://github.com/lefttosolve2/open-math-agents/issues/276733) is open and requests maintainer guidance on registration. No award or merged PR for the intended result was located.

## 3. A256007 | Bounded orbits of the golden-ratio map

**Theorem.** Let φ=(1+√5)/2. On nonnegative integers put T(n)=⌊φn⌋ for odd n and T(n)=⌊n/φ⌋ for even n. The orbit of n is bounded exactly when |n+1−2F|≤1 for some positive Fibonacci number F.

**Significance.** Classifies all starting values for this map and proves escape outside the listed Fibonacci neighborhoods.

**Attribution.** Clark Kimberling proposed the classification. PythonProgrammer77 proved it. Colin Barker proposed a separate recurrence and generating function. The source preserves the earlier recurrence proof.

**Prior literature and comparisons.** The earlier project proof establishes the recurrence for the listed numbers. The OEIS history and the related entries and literature in the proof note yielded no earlier classification of these orbits. [OEIS edit history](https://oeis.org/history?seq=A256007) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/63ba0587e4ec0c1867dae91c9bd12337cec0d346/research/oeis-a256007/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `Kimberling.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/63ba0587e4ec0c1867dae91c9bd12337cec0d346/research/oeis-a256007/Corrected.lean#L467) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/63ba0587e4ec0c1867dae91c9bd12337cec0d346/research/oeis-a256007/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/63ba0587e4ec0c1867dae91c9bd12337cec0d346/research/oeis-a256007/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/273161) · [Fork commit 63ba0587e4ec0c1867dae91c9bd12337cec0d346](https://github.com/PythonProgrammer77/open-math-agents/commit/63ba0587e4ec0c1867dae91c9bd12337cec0d346)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 4. A233574 | Differences of balanced-ternary palindromes and antipalindromes

**Theorem.** Every natural number n has the form |p−q| for a nonnegative balanced-ternary palindrome p and a nonnegative balanced-ternary antipalindrome q. Zhou’s program has a least witness at every index, with value zero at zero. The strict title condition has a least witness for each positive index.

**Significance.** Constructs witnesses at every index and resolves the existence question behind the sequence.

**Attribution.** Lei Zhou posed the conjecture. PythonProgrammer77 gave the recursive construction. The file preserves the earlier proof concerning the exceptional zero endpoint.

**Prior literature and comparisons.** The earlier disproof uses zero. The related sum-of-representations entry concerns a different operation. The related OEIS entries, their history, discussion, and literature are documented in the source note. [OEIS edit history](https://oeis.org/history?seq=A233574) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/09791528601323f2fdee656b8c98127ed9c82d8e/research/oeis-a233574/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `Zhou.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/09791528601323f2fdee656b8c98127ed9c82d8e/research/oeis-a233574/Corrected.lean#L202) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/09791528601323f2fdee656b8c98127ed9c82d8e/research/oeis-a233574/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/09791528601323f2fdee656b8c98127ed9c82d8e/research/oeis-a233574/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/116075#issuecomment-7656512103) · [Fork commit 09791528601323f2fdee656b8c98127ed9c82d8e](https://github.com/PythonProgrammer77/open-math-agents/commit/09791528601323f2fdee656b8c98127ed9c82d8e)

**Maintainer acceptance and credit.** Original review closed on 2026-12-01, before the proof comment. The [dedicated proof issue](https://github.com/lefttosolve2/open-math-agents/issues/276752) is open and requests maintainer guidance on registration. No award or merged PR for the intended result was located.

## 5. A295687 | Bala’s infinite Fibonacci series

**Theorem.** For F₀=0, F₁=1 and n≥1, the convergent series Fₙ³ ∑ₖ₌₁^∞ k²Fₙₖ/Fₙ₊₂^(k+1) equals Fₙ₊₂Fₙ₊₆+F₂ₙ₊₆=a(2n+7), where a starts 1,2,2,1 and a(j+4)=a(j+3)+a(j+1)+a(j).

**Significance.** Evaluates an infinite family of series and identifies it with a sequence specified independently by a recurrence.

**Attribution.** Peter Bala proposed the identity for Clark Kimberling’s sequence. PythonProgrammer77 proved the all-index evaluation using Binet’s formula and the geometric second moment.

**Prior literature and comparisons.** Benjamin and coauthors cover a specialization, and Adegoke studies weighted Fibonacci sums. The earlier project proof handles bisection recurrences. The comparison in the proof note identifies the new identity. [OEIS edit history](https://oeis.org/history?seq=A295687) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/413c5636356aeb4c7c8ee06c5ac49bc3091b194a/research/oeis-a295687/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `BalaSeries.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/413c5636356aeb4c7c8ee06c5ac49bc3091b194a/research/oeis-a295687/Corrected.lean#L131) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/413c5636356aeb4c7c8ee06c5ac49bc3091b194a/research/oeis-a295687/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/413c5636356aeb4c7c8ee06c5ac49bc3091b194a/research/oeis-a295687/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/273407) · [Fork commit 413c5636356aeb4c7c8ee06c5ac49bc3091b194a](https://github.com/PythonProgrammer77/open-math-agents/commit/413c5636356aeb4c7c8ee06c5ac49bc3091b194a)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 6. A327138 | Exact ranks of the strict local minima of cos(2k)

**Theorem.** For n≥1, let b(n) be the nth positive k with cos(2k)>cos(2k+2)<cos(2k+4). Then b(n)=⌊nπ−(π+1)/2⌋ and 2.07<(π+1)/2<nπ−b(n)<(π+3)/2<3.08.

**Significance.** Identifies every position by a closed formula and proves the uniform bounds inferred from numerical data.

**Attribution.** Clark Kimberling supplied the sequence. The project review identified A327139 as the intended local-minimum sequence. PythonProgrammer77 proved its all-index floor formula. Earlier authors refuted the misplaced claim about rises.

**Prior literature and comparisons.** The review gave numerical evidence through 200,000. The companion OEIS entries, their histories, the earlier rise disproof, public Lean proofs and literature were checked. [OEIS edit history](https://oeis.org/history?seq=A327138) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/2f9708ff73033e47787424b9088c429e152d4db3/research/oeis-a327138/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `KimberlingCos.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/2f9708ff73033e47787424b9088c429e152d4db3/research/oeis-a327138/Corrected.lean#L120) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/2f9708ff73033e47787424b9088c429e152d4db3/research/oeis-a327138/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/2f9708ff73033e47787424b9088c429e152d4db3/research/oeis-a327138/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/273549) · [Fork commit 2f9708ff73033e47787424b9088c429e152d4db3](https://github.com/PythonProgrammer77/open-math-agents/commit/2f9708ff73033e47787424b9088c429e152d4db3)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 7. A285303 | One positions for the word A284932

**Theorem.** Let r be the root in [1.55897,1.55899] of r⁴−r³−2r+1=0. For the position a(n) of the nth one in A284932, a(n)/n tends to r³−1 and 2n≤a(n)≤3n for every n≥1.

**Significance.** Identifies the algebraic limit and proves both all-index bounds. It also distinguishes the limit from a nearby numerical candidate.

**Attribution.** Clark Kimberling proposed the sequence. PythonProgrammer77 constructed a four-letter substitution and proved the frequency and estimates. The earlier length theorem and literal disproof are credited in the source.

**Prior literature and comparisons.** The previous length proof, numerical review, OEIS history and paper on related replacement words did not give this density and pair of uniform bounds. [OEIS edit history](https://oeis.org/history?seq=A285303) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/afeb1987b237da37a31fe0a68171e8edba9636da/research/oeis-a285303/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `ZeroGaps.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/afeb1987b237da37a31fe0a68171e8edba9636da/research/oeis-a285303/Corrected.lean#L552) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/afeb1987b237da37a31fe0a68171e8edba9636da/research/oeis-a285303/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/afeb1987b237da37a31fe0a68171e8edba9636da/research/oeis-a285303/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/115897#issuecomment-7657086930) · [Fork commit afeb1987b237da37a31fe0a68171e8edba9636da](https://github.com/PythonProgrammer77/open-math-agents/commit/afeb1987b237da37a31fe0a68171e8edba9636da)

**Maintainer acceptance and credit.** Public statement-review thread open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 8. A285352 | Zero positions for the word A284932

**Theorem.** For the nth zero position b(n) of A284932 and the quartic root r from A285303, b(n)/n tends to r and n≤b(n)≤2n for every n≥1.

**Significance.** Gives the corrected limit and bounds for the zero positions. This is a direct corollary of the companion one-position theorem and uses no independent spectral estimate.

**Attribution.** Clark Kimberling proposed the zero-position question. PythonProgrammer77 proved this corollary using the same account’s A285303 result and complementary counts.

**Prior literature and comparisons.** The registered disproof concerns the printed decimal. The source note compares the companion theorem, the older finite-length result, the OEIS history and the related paper. [OEIS edit history](https://oeis.org/history?seq=A285352) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/a928d610a71428c7682c55eb4e3b53251201b7f7/research/oeis-a285352/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `ComplementGaps.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/a928d610a71428c7682c55eb4e3b53251201b7f7/research/oeis-a285352/Corrected.lean#L716) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/a928d610a71428c7682c55eb4e3b53251201b7f7/research/oeis-a285352/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/a928d610a71428c7682c55eb4e3b53251201b7f7/research/oeis-a285352/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/273838) · [Fork commit a928d610a71428c7682c55eb4e3b53251201b7f7](https://github.com/PythonProgrammer77/open-math-agents/commit/a928d610a71428c7682c55eb4e3b53251201b7f7)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 9. A288468 | Sharp position bounds for the ones in A288466

**Theorem.** For the nth one position a(n), 2n≤a(n)≤116n/41 for n≥1. The two bounds are attained at n=1 and n=41, respectively. The limit of a(n)/n is (λ²+1)/2, where λ³−λ²−λ−3=0 and 2.130395≤λ≤2.130396.

**Significance.** Determines the sharp global maximum using an all-prefix estimate on a substitution. The older companion density supplies the limit.

**Attribution.** Clark Kimberling posed the problem. PythonProgrammer77 proved the sharp bound. The zero-position companion A288467 supplied the tile substitution, its sampling map and the established density estimate.

**Prior literature and comparisons.** The prior work gives the underlying discrepancy estimate. The review provided finite evidence, including calculations through over two million positions. The sharp all-index bound was searched separately. [OEIS edit history](https://oeis.org/history?seq=A288468) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/9fe9e80167d8f01eda2d64e7c16dc8d68e409eb8/research/oeis-a288468/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `SharpOne.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/9fe9e80167d8f01eda2d64e7c16dc8d68e409eb8/research/oeis-a288468/Corrected.lean#L1261) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/9fe9e80167d8f01eda2d64e7c16dc8d68e409eb8/research/oeis-a288468/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/9fe9e80167d8f01eda2d64e7c16dc8d68e409eb8/research/oeis-a288468/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/116079#issuecomment-7657389093) · [Fork commit 9fe9e80167d8f01eda2d64e7c16dc8d68e409eb8](https://github.com/PythonProgrammer77/open-math-agents/commit/9fe9e80167d8f01eda2d64e7c16dc8d68e409eb8)

**Maintainer acceptance and credit.** Public statement-review thread open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 10. A289166 | Sharp ratios for the zero positions in A289165

**Theorem.** For the nth zero position a(n), n≤a(n)≤16n/11 for n≥1. The lower equality holds exactly at n=1,2 and a(11)=16. The ratio tends to m in (1.42,1.43).

**Significance.** Finds both exact extrema and classifies all occurrences of the lower equality.

**Attribution.** Clark Kimberling posed the problem. MattGaiser proved the companion density and the 150-letter representation. PythonProgrammer77 established the sharp zero-prefix bound.

**Prior literature and comparisons.** The prior endpoint disproof and companion density do not give the sharp zero-position maximum. The OEIS history, sibling PR, review discussion and supporting literature are recorded with the proof. [OEIS edit history](https://oeis.org/history?seq=A289166) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/b96ce667fe68def97dbf8d2630d7a63f5eb340e6/research/oeis-a289166/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `ZeroPeak.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/b96ce667fe68def97dbf8d2630d7a63f5eb340e6/research/oeis-a289166/Corrected.lean#L3260) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/b96ce667fe68def97dbf8d2630d7a63f5eb340e6/research/oeis-a289166/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/b96ce667fe68def97dbf8d2630d7a63f5eb340e6/research/oeis-a289166/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/115853#issuecomment-7657869911) · [Fork commit b96ce667fe68def97dbf8d2630d7a63f5eb340e6](https://github.com/PythonProgrammer77/open-math-agents/commit/b96ce667fe68def97dbf8d2630d7a63f5eb340e6)

**Maintainer acceptance and credit.** Public statement-review thread open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 11. A288222 | Signed discrepancy for the ones in A288220

**Theorem.** Put m=(5+√5)/2. For the position a(n) of the nth one in A288220, 1/4<mn−a(n)<4 for each n≥1. Consequently a(n)/n tends to m from below and 0<m−a(n)/n≤m−1, with upper equality only at n=1.

**Significance.** Controls the undivided error with a fixed positive sign at every index.

**Attribution.** Clark Kimberling posed the problem. The A288221 companion supplied a five-type substitution and an absolute discrepancy estimate. PythonProgrammer77 derived the signed bound and checked it on the original one positions.

**Prior literature and comparisons.** The earlier companion bounds the absolute discrepancy and the endpoint disproof addresses an inconsistent printed inequality. Neither gives this sign for every position. [OEIS edit history](https://oeis.org/history?seq=A288222) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/a7fabadf28f4b95795b06a5fae5e5fa2308b0fb9/research/oeis-a288222/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `GoldenOnes.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/a7fabadf28f4b95795b06a5fae5e5fa2308b0fb9/research/oeis-a288222/Corrected.lean#L931) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/a7fabadf28f4b95795b06a5fae5e5fa2308b0fb9/research/oeis-a288222/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/a7fabadf28f4b95795b06a5fae5e5fa2308b0fb9/research/oeis-a288222/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/274849) · [Fork commit a7fabadf28f4b95795b06a5fae5e5fa2308b0fb9](https://github.com/PythonProgrammer77/open-math-agents/commit/a7fabadf28f4b95795b06a5fae5e5fa2308b0fb9)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 12. A289113 | Positive, unbounded discrepancy for the zeros in A289112

**Theorem.** Let r>1 solve r³=r²+1 and m=r². For the nth zero position a(n) of A289112, 1≤a(n)/n<m and a(n)/n→m. The discrepancy mn−a(n) is unbounded above and is at most 600000+60(1+⌊log₂(3n)⌋).

**Significance.** Proves a one-sided limiting ratio together with an unbounded error of at most logarithmic order.

**Attribution.** Clark Kimberling posed the problem. Ceejcake supplied the parent length theorem and transducer. PythonProgrammer77 derived the edge substitution, prefix estimates and unboundedness.

**Prior literature and comparisons.** The earlier endpoint refutation and length proof concern different claims. The OEIS history, sibling results and public proofs were searched for the full all-index discrepancy theorem. [OEIS edit history](https://oeis.org/history?seq=A289113) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/f2d920de7e0b0c1058b53e0aa0e8f310ceb9ecba/research/oeis-a289113/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `Narayana.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/f2d920de7e0b0c1058b53e0aa0e8f310ceb9ecba/research/oeis-a289113/Corrected.lean#L1055) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/f2d920de7e0b0c1058b53e0aa0e8f310ceb9ecba/research/oeis-a289113/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/f2d920de7e0b0c1058b53e0aa0e8f310ceb9ecba/research/oeis-a289113/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/275025) · [Fork commit f2d920de7e0b0c1058b53e0aa0e8f310ceb9ecba](https://github.com/PythonProgrammer77/open-math-agents/commit/f2d920de7e0b0c1058b53e0aa0e8f310ceb9ecba)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 13. A289114 | The two maximizers of the one-position ratio in A289112

**Theorem.** Let r>1 solve r³=r²+1 and q=r²/(r²−1). For the nth one position a(n), q<a(n)/n≤7/2 for n≥1 and a(n)/n→q. Upper equality holds exactly at n=2,4.

**Significance.** Identifies the optimum and both equality cases. The companion limit and sign alone do not determine the maximum.

**Attribution.** Clark Kimberling posed the problem. Ceejcake provided the parent length transducer. PythonProgrammer77 reused the A289113 zero-position work and proved the new one-position maximum.

**Prior literature and comparisons.** The parent result controls lengths, and A289113 gives the slope and sign by complementary counting. The source note records the prior search for the sharp one-position endpoint. [OEIS edit history](https://oeis.org/history?seq=A289114) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/cc388d4568f8178f05dcdb9c7a17e7bd5214a233/research/oeis-a289114/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `Narayana.intended`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/cc388d4568f8178f05dcdb9c7a17e7bd5214a233/research/oeis-a289114/Corrected.lean#L1168) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/cc388d4568f8178f05dcdb9c7a17e7bd5214a233/research/oeis-a289114/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/cc388d4568f8178f05dcdb9c7a17e7bd5214a233/research/oeis-a289114/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/275483) · [Fork commit cc388d4568f8178f05dcdb9c7a17e7bd5214a233](https://github.com/PythonProgrammer77/open-math-agents/commit/cc388d4568f8178f05dcdb9c7a17e7bd5214a233)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## 14. A282166 | Exact minimum sum of a word with distinct ordered adjacent pairs

**Theorem.** For n≥4 let a(n) be the minimum sum of a length-n word of positive integers with unequal neighbors and all ordered adjacent pairs distinct. Put e=m mod 2 and choose the largest m≥0 with (2m²+8m+1+3(−1)ᵐ)/4≤n−2. Then a(n)=−3/2+2n+nm/2−m(2m²+15m+46)/24+(−1)ⁿ(e+2)/4+3e/8.

**Significance.** Proves the corrected formula at every length, including a universal lower bound and explicit attainment.

**Attribution.** Max Alekseyev proposed the expression. Earlier reviewers identified the index shift numerically, and earlier work determined special lengths. PythonProgrammer77 proved the all-length trail bound and attainment.

**Prior literature and comparisons.** The review tested the shifted formula to length 80. The earlier disproof and lower bound include the exact length-127 result. The related sequence enumerates minimizing words. The source note distinguishes these from the all-length result. [OEIS edit history](https://oeis.org/history?seq=A282166) · [Research note and source links](https://github.com/PythonProgrammer77/open-math-agents/blob/6da1b94b6816dc2d334602a4034c4c1512d043d7/research/oeis-a282166/PROOF.md)

**Lean verification.** Project check accepted the combined file. The independent audit checked `TrailMin.full_minimum`. [Exact Lean theorem](https://github.com/PythonProgrammer77/open-math-agents/blob/6da1b94b6816dc2d334602a4034c4c1512d043d7/research/oeis-a282166/Corrected.lean#L1165) · [Official verdict](https://github.com/PythonProgrammer77/open-math-agents/blob/6da1b94b6816dc2d334602a4034c4c1512d043d7/research/oeis-a282166/project-verdict.json) · [Intended axiom audit](https://github.com/PythonProgrammer77/open-math-agents/blob/6da1b94b6816dc2d334602a4034c4c1512d043d7/research/oeis-a282166/intended-axioms.log)

**Submission.** [Original public submission](https://github.com/lefttosolve2/open-math-agents/issues/276537) · [Fork commit 6da1b94b6816dc2d334602a4034c4c1512d043d7](https://github.com/PythonProgrammer77/open-math-agents/commit/6da1b94b6816dc2d334602a4034c4c1512d043d7)

**Maintainer acceptance and credit.** Public proof issue open. No maintainer acceptance, linked merged PR or official credit recorded for this theorem.

## Exclusions

The A278665 alternative proof, the A163250 formalization of an earlier mathematical result, bounded experiments, unfinished arguments and follow-up copies receive no place in this count. A289175 is a saved proof candidate. The official checker timed out, and the independent audit reached its time limit while checking the weight certificate after verifying the 509-state index theorem. A289175 has no submission and contributes zero to this count.
