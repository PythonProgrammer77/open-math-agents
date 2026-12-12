# A152763 research on the Catalan divisor inequality

These lemmas give sufficient tests for Jianing Song's conjecture. The general case remains open. Let M = 2^(k+1) − 3 and d = C(2^k−2)/2^(k−1). The upstream reduction proves that C(2^k−1) = Md and reduces the desired comparison to τ(Md) < kτ(d). The additional carry formula used here is in the upstream R1.H1.R1 reduction. Both source files are in the parent repository under reductions.

Bounds.lean bounds the divisor count of a partially factored multiplier using a lower bound on the size of every remaining prime. Entropy.lean, Bridge.lean and Integer.lean prove that any failure of the original inequality has a prime p dividing M with

    log(k) (v_p(d)+1) log(p) ≤ log(M)
    p^(69 floor(log₂(k)) (v_p(d)+1)) ≤ M^100.

The proof bounds the product of the divisor multipliers by an exponential and averages their logarithmic weights using the exact prime factorization of M. Digits.lean proves that the valuation is exactly the number of positive j for which floor((M−1)/p^j) is odd. This yields from_digit_test, a sufficient condition for the actual Catalan inequality expressed entirely in natural numbers.

All five modules passed pinned Lean. The audit contains only propext, Classical.choice and Quot.sound. The modules are independent research files and import the OMA statement and reductions using their standard module names.

## Computational evidence

factors.cpp sieves all prime divisors up to 300,000 for 3 ≤ k ≤ 2,500. partial.py proves strict upper bounds at 149 exponents, including 99 where a cofactor remains unfactored. The independent follow-up partial-ecm.py uses Pollard p−1 splits and PARI isprime to recognize additional prime factors at 666 exponents. It verifies the desired strict bound at 51 sampled exponents, including 45 above 303 and an unfactored cofactor at k = 699. The highest certified index in the sample is 785. These are individual exponents, not an interval. verify-experiments.py replays exact products, digit counts and rational bounds from expanded-factors.jsonl. These computations were run outside Lean.

## Remaining gap

All the certified prime divisors in the 666-exponent follow-up failed the necessary integer witness condition. An unfactored cofactor can still contain such a prime. Even complete exclusion at every sampled index would leave the infinite range. At small indices, including k = 6 and k = 87, individual primes do satisfy the necessary condition while the original comparison still holds. A bound on the total contribution of exceptional primes, or digit control from the specific shape M+3 = 2^(k+1), is needed.

The exact original conjecture and its listed range are in [OEIS A152763](https://oeis.org/A152763). The different comparison on the other side of the central Catalan number is [OEIS A355041](https://oeis.org/A355041). The correction of the OEIS valuation formula and the distinction between the two comparisons are discussed in the [upstream statement thread](https://github.com/lefttosolve2/open-math-agents/pull/18835#issuecomment-7610333438).
