# The half-index congruences for A108628

Let a(n) denote OEIS A108628 with offset zero. For p≥5 prime, put h=(p−1)/2 and hᵣ=(pʳ−1)/2. Then

* p² divides a(h₂) for every p.
* p³ divides a(h₃) if p≡1 modulo 4.
* p² divides a(h₃) if p≡3 modulo 4. This also holds for p=3.

The first-power statement for p≡1 modulo 4 was already proved in August 2026; the three higher statements were explicitly left open. [Problem and original conjectures](https://oeis.org/A108628) · [Earlier proof and open cases](https://github.com/rbajaj5/a183068-supercongruence/blob/09fea325a7d4423bb8da0b5bd27d5ea3ea637813/related-results/A108628HalfIndexBoundary.md)

## Coefficient comparison

Write U=(1+y)(x+y), K=(1−x)U and Qₙ=(1−x)ⁿ⁻¹Uⁿ⁺¹ for n≥1. Put Hₙ(x)=[yⁿ⁺¹]Qₙ and Dₙ=[xⁿ]Hₙ. The coefficient of yⁿ⁺¹ in Uⁿ⁺¹ is the polynomial Σⱼ binom(n+1,j)² xʲ. The published crystal-ball count, after reversing its summation index, is therefore [xⁿ]Hₙ(x)(1−x)⁻⁽²ⁿ⁺¹⁾. When 2n+1=M=pʳ, this gives

    a(n) − Dₙ = Σ₁≤k≤n c(M,k) [xⁿ⁻ᵏ yⁿ⁺¹] Qₙ,
    c(M,k) = binom(M+k−1,k).

The identity k c(M,k) = M binom(M+k−1,k−1) gives vₚ(c(M,k))≥r−vₚ(k). For 1≤i≤h one also has c(p²,pi)≡p/i modulo p². Indeed c(p²,pi)=(p/i)∏₁≤j<pi(1+p²/j), and every factor is 1 modulo p in the p-local rationals.

Hₙ is the product of a reciprocal polynomial of degree n+1 and (1−x)ⁿ⁻¹. Its middle coefficient Dₙ vanishes for even n by reflection. For n=h₃ odd the earlier exact Dixon evaluation gives vₚ(Dₙ)=2. In the notation m=(p³−3)/4, that result uses Dₙ=4(−1)ᵐ binom(2m,m)binom(3m+2,m). [Earlier result, Lemma 1 and Theorem 3](https://github.com/rbajaj5/a183068-supercongruence/blob/09fea325a7d4423bb8da0b5bd27d5ea3ea637813/related-results/A108628HalfIndexBoundary.md)

## Extracting one or two base-p digits

Write F^[s] for F(xˢ,yˢ). If n=h+pb, then Qₙ=Qₕ Kᵖᵇ ≡ Qₕ (Kᵇ)^[p] modulo p. For a target bidegree (h+pA,h+1+pB), the coefficient is consequently Dₕ times [xᴬyᴮ]Kᵇ modulo p. Only the exponents h,h+1 can come from Qₕ, since its x-degree is at most p−1 and its y-degree at most p+1. For Kʰ both degrees are at most p−1. Write fⱼ=[xʲyʰ]Kʰ. The polynomial Σ fⱼ xʲ=(1−x)ʰ Σⱼ binom(h,j)²xʲ has middle coefficient fₕ=0 when h is odd, again by reflection.

For h even and n=h₃, a second digit can be extracted modulo p². If p² divides k and 0≤k≤n, then

    [xⁿ⁻ᵏ yⁿ⁺¹] Qₙ ≡ 0 (mod p²).

To see this, put b=h₂. We have Qₙ=Q_b K^(p²h). The freshman's dream gives Kᵖ=K^[p]+pR for an integer polynomial R. Raising this equality to p makes the difference between K^(p²) and (K^[p])ᵖ divisible by p². Raising to h preserves this congruence. Applying the freshman's dream once more, now to Kᵖʰ prior to the variable substitution, gives an integer polynomial S with

    K^(p²h) ≡ (Kʰ)^[p²] + p S^[p] (mod p²).

In the first product with Q_b, only the central exponents b,b+1 contribute from Q_b because its degrees are bounded by p²−1,p²+1. The central coefficient D_b is zero since p²≡1 modulo 4. In the second product with Q_b, reduce modulo p. The first-digit calculation applies to Q_b times any polynomial in xᵖ,yᵖ. Its coefficient has the factor Dₕ=0 since h is even. This proves the stated second-digit divisibility.

## The three congruences

For h even, one digit annihilates every coefficient with p dividing k. At r=2 this supplies the missing factor p on such indices. At r=3 it supplies the missing factor for k divisible by p but not p². For k divisible by p² the second-digit calculation supplies p². All other k have kernel coefficient divisible by pʳ, and Dₙ=0 for both indices. This proves the two claims when p≡1 modulo 4.

For h odd and r=3 we need only p². Terms with p² not dividing k have sufficiently divisible kernel coefficient. For k=p²i, two applications of the freshman's dream yield Qₙ ≡ Qₕ (Kʰ)^[p] (Kʰ)^[p²] modulo p. The coefficient at (n−k,n+1) contains the product Dₕ fₕ. The middle digit is (h,h) and there is no carry because Kʰ has degrees at most p−1. Hence that coefficient is zero modulo p. Since c(p³,k) is divisible by p and p² divides Dₙ, the desired congruence follows. At p=3 one can also check a(13)=4022124746409 directly.

It remains to take h odd and r=2. Here n=h₂ is even, so Dₙ=0. Only k=pi, 1≤i≤h, contribute modulo p². The one-digit calculation gives

    a(h₂) ≡ p Dₕ Σ₁≤i≤h fₕ₋ᵢ / i   (mod p²).

The harmonic sum is [xʰ](−log(1−x))(1−x)ʰ Σⱼ binom(h,j)²xʲ. Equivalently, differentiate the generalized binomial coefficients of (1−x)ᶻ at z=h, with a minus sign. This gives

    Σ₁≤i≤h fₕ₋ᵢ / i = −Σⱼ (−1)ʲ binom(h,j)³ Hⱼ.

Here Hⱼ=1+1/2+…+1/j and H₀=0. The term proportional to Hₕ cancels because h is odd and Σ(−1)ʲ binom(h,j)³=0. For odd h, the identity of Driver, Prodinger, Schneider and Weideman, restated in Sun's Lemma 4.2, evaluates the sum on the right before the leading minus sign as (−1)^((h+1)/2) (3h)!! / (3(h!!)³). Its numerator contains p=2h+1 and its denominator is prime to p, since p≥7. Thus the sum vanishes modulo p and the proof is complete. [Sun, Lemma 4.2, equation (4.2)](https://arxiv.org/pdf/0911.2415#page=14)

## A proof using only the classical cubic Dixon identity

The two uses of special-function results above can be replaced by the same classical identity. Define S(N)=Σⱼ(−1)ʲ binom(N,j)³. Then S(2t)=(−1)ᵗ binom(2t,t)binom(3t,2t), and S(N)=0 for odd N by reflection. [Dixon’s identity, Sun, Lemma 4.1](https://arxiv.org/pdf/0911.2415#page=14)

First, 3nDₙ=−(n+1)S(n+1). To verify the nonzero case take N=n+1 even and Tⱼ=(−1)ʲ binom(N,j)³. The identity (j+1)³Tⱼ₊₁=−(N−j)³Tⱼ telescopes to Σ(j³+(N−j)³)Tⱼ=0. Expand the cubes to obtain 3Σj(N−j)Tⱼ=N²S(N). Using N(N−1)binom(N−2,j−1)=j(N−j)binom(N,j) in the expression for Dₙ gives the claim. If p=4a+3≥7 and n=h₃, the base-p digits of (n+1)/2, from lowest upwards, are a+1,3a+2,a. Adding three copies incurs two carries in the second digit. By Legendre’s factorial valuation this makes S(n+1) divisible by p². The factor 3n is prime to p.

Second, let h be odd and p≥7, and put Cⱼ=binom(h,j), Bⱼ=binom(h+p,j). For 0≤j≤h, Lucas gives Bⱼ≡Cⱼ modulo p. Since h+p is even, the two end blocks in the alternating cubic sum for h+p are equal. Every binomial in the middle block h<j<p is divisible by p. Dixon shows that p² divides S(h+p): with t=(h+p)/2<p, the integer (3t)!/(t!)³ contains at least two factors of p. Thus 2Σ₀≤j≤h(−1)ʲ Bⱼ³≡0 modulo p². The expansion Bⱼ³−Cⱼ³≡3Cⱼ²(Bⱼ−Cⱼ) modulo p² and S(h)=0 imply

    Σ₀≤j≤h (−1)ʲ Cⱼ² Bⱼ ≡ 0 (mod p²).

The sum on the left equals [xʰyʰ]Kʰ(1−x)ᵖ. Removing the constant term of (1−x)ᵖ leaves it unchanged, since [xʰyʰ]Kʰ=S(h)=0. For 1≤i≤h, the kernel congruence above and (−1)ⁱ binom(p,i)≡−p/i modulo p² imply c(p²,pi)≡−(−1)ⁱbinom(p,i) modulo p². Multiplying by fₕ₋ᵢ and summing proves the remaining case directly. This argument eliminates harmonic numbers from the formalization.

## Lean verification and prior results

The theorem `A108628Half.intended` proves the four congruences for the sequence with offset zero in the registered definition `OMA.S_oeis_a108628.a`. In the second argument above, the proof reflects the end blocks of the Dixon sum and applies Lucas's theorem twice. The Lean proof follows that argument in full, including the separate check at p=3. The first-power congruence is included for completeness and is due to the earlier August work. A separate computation checked 63 moment identities and 240 kernel weights, together with 16 instances of the conjectures in the published table. The general conclusions follow from Lean.

The project checker compiled the entire source against the registered statement and accepted the existing catalogue proof included at the end, credited to dogaozden. A separate axiom audit on the assembled file verified the theorem about all four of Bala's congruences. Both audits report only propext, Classical.choice and Quot.sound. The classical Dixon identity in the file is adapted from Meta ATLAS with the upstream copyright and license preserved. [Prior registered proof](https://github.com/lefttosolve2/open-math-agents/pull/71799) · [Meta ATLAS proof of Dixon's identity](https://github.com/facebookresearch/atlas-lean/blob/0593a9fa66db90962fc0bd182e294bbd88eaed47/MathlibExt/Combinatorics/DixonCubicBinomial.lean)

On December 12, 2026, the OEIS entry and its history, the project review and comments, upstream submissions, public code and literature searches, and the current version of the related Bala proof campaign were checked. The campaign lists these three higher-power cases as open, and its published proof establishes the first-power claim and a valuation of the comparison term. The project review documents the difference between the binomial identity and the congruences. No earlier complete proof of any of the three higher-power cases was found in those sources. [Prior half-index work](https://github.com/rbajaj5/a183068-supercongruence/blob/e6955c6a329a713e7ed7b3f1dca165f587131c90/related-results/A108628HalfIndexBoundary.md) · [OEIS history](https://oeis.org/history?seq=A108628) · [Project review](https://github.com/lefttosolve2/open-math-agents/issues/117316)
