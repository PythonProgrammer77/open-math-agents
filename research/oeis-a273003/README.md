# The largest Fibonacci number with descending decimal digits is 987

The decimal digits of 987 descend from left to right, and 987 is the sixteenth Fibonacci number when F₀ = 0 and F₁ = 1. The Lean theorem in this directory proves that every Fibonacci number with weakly descending decimal digits is at most 987. Equal neighboring digits are allowed. This is the conjecture recorded in the comments for OEIS A273003. [OEIS A273003](https://oeis.org/A273003) · [Left to Solve statement](https://lefttosolve.com/p/oeis-a273003)

The standalone source imports only Mathlib. It includes the proof of Matveev’s real logarithm bound, its application in ℚ(√5), and the finite prefix and suffix certificates. The download expands from 292,984 bytes to the exact 1,631,404-byte Lean file. [Lean source](A273003.lean) · [XZ download](A273003.lean.xz)

## Verify the proof

From this directory, with elan and Lake installed, run the following commands. The manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and the toolchain file selects Lean 4.33.1.

```sh
lake exe cache get
lake env lean A273003.lean
```

Lean prints the following axiom report for the unconditional theorem. The verification record includes the exact statement and SHA-256 digest. [Verification record](verification.txt)

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the proof works

A descending decimal expansion contains at most ten blocks of identical digits. Binet’s formula bounds the error in approximating a Fibonacci number by its leading blocks. Matveev’s lower bound for a nonzero expression in three logarithms limits the length of the next block. The resulting bound on the index makes it possible to rule out the remaining candidates with finite sieves on the leading and trailing digits. Lean checks the interval certificates and the final small cases.

## Sources and credit

- @olegalekseevichzu-web developed the computational argument, the reduction and the certificate algorithms for this conjecture. [Manuscript and audit](https://github.com/olegalekseevichzu-web/open-math-agents/tree/950d75f693e5b227eaff53060c5d854246949754/research/oeis-a273003)
- Javier Cobos del Álamo and the lean-matveev-theorem contributors formalized Matveev’s theorem. The source here ports the real bound from their release to Lean 4.33.1. It uses the multiplicative inequality in Theorem 9.4 of Bugeaud, Mignotte and Siksek. [Original Lean source](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) · [Matveev’s paper](https://doi.org/10.1070/IM2000v064n06ABEH000314) · [Bugeaud, Mignotte and Siksek](https://doi.org/10.4007/annals.2006.163.969)
- @eltociear supplied the Lean statement, @RiverMint78 checked the witness, and @vincentkoc formalized the finite prefix and suffix sieves. The combined proof preserves the contents of the earlier reductions and replaces repeated interval checks with smaller verified certificates. [Statement, reductions and accepted proofs](https://github.com/lefttosolve2/open-math-agents/tree/f706ebba74eaed41d56a8587aca8628801cdc13f)
- @PythonProgrammer77’s contribution is the Lean specialization to Fibonacci digit blocks, the older-toolchain port used here, the certificate compression and the checked assembly of the exact result. The included logarithmic-sum estimates from Mathlib credit Terence Tao. The source uses the Apache License 2.0. [License](../../LICENSE) · [Third-party notices](NOTICE)

The Left to Solve submission form is 1,630,954 bytes. Its checker rejected it at the 524,288-byte source limit. This fork hosts the independently reproducible proof. [Submission size rule](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L320-L333)

## Work toward a smaller proof

The accepted leading-digit and trailing-digit sieves for this problem were 90,352 and 449,097 bytes, respectively. Their hypotheses give finite ranges of Fibonacci indices. Combining them into a proof for every index also requires the explicit bound on decimal blocks. [Leading digits](https://github.com/lefttosolve2/open-math-agents/pull/246160) · [Trailing digits](https://github.com/lefttosolve2/open-math-agents/pull/245156)

A closer comparison for the analytic part is the 254,250-byte proof of Tijdeman’s gap theorem. Its Baker–Feldman bound concerns a fixed set of rational primes and gives existential constants. Here one base is the golden ratio and another depends on the digit prefix. The finite sieve needs a numerical bound uniform in that prefix. [Tijdeman proof](https://github.com/lefttosolve2/open-math-agents/blob/f706ebba74eaed41d56a8587aca8628801cdc13f/proofs/Erdos240.erdos_240.variants.tijdeman_finite.lean)

The supplementary file proves in Lean that for every nonzero rational q, the golden ratio, 10 and q√5 are multiplicatively independent. It uses the irrationality of nonzero integer powers of the golden ratio and the 2-adic and 5-adic valuations of q. This removes the dependent-logarithm cases from a possible specialized proof. The existing independent-logarithm estimate still has a substantial proof of its own. To check the supplementary theorem, run `lake env lean ThreeIndependent.lean`. [Independence proof](ThreeIndependent.lean)

## Further work on the size limit

The exact submission source is 1,630,954 bytes. The Lean kernel accepted the full proposition. The official submit command stopped at the 524,288-byte source limit. [Exact submission source](OfficialA273003.lean) · [Official error](official-submit.txt)

Every finite decimal suffix ending in 555 occurs in Fibonacci numbers at arbitrarily large indices. More precisely, for every integer r congruent to 555 modulo 1,000 and every pair of nonnegative integers j and N, there is an n at least N with Fₙ congruent to r modulo 1,000 × 10ʲ. The higher digits remain unrestricted. The same file proves surjectivity of F₄ₐ modulo powers of five, an obstruction for a proposed Pell equation, and squareclass independence for the logarithm bases over ℚ(√5). The five-adic proof credits the authors of the earlier A395522 valuation lemma. [Arithmetic lemmas](DigitStructure.lean) · [Earlier valuation proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a395522.R1.H2.lean)

Raising the block approximation to its sixth power gives the unit φ⁶ = 9 + 4√5 and the rational prefix factor 125m⁶/9⁶. The denominator is fixed as m varies. The conjugate unit lies between zero and one, yielding a lower bound for any nonzero integral combination of its powers from the sum of the absolute values of its coefficients. The remaining interpolation problem is to bound the values at integers and half-integers under both embeddings, uniformly in the prefix and the Fibonacci index, with constants sufficient for the finite sieves. [Quadratic interpolation lemmas](QuadraticInterpolation.lean) · [Kernel checks](compact-route-verification.txt)

Both supplementary files import Mathlib directly. Run the following commands in the same pinned project.

```sh
lake env lean DigitStructure.lean
lake env lean QuadraticInterpolation.lean
```
