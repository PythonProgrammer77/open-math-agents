# The largest Fibonacci number with descending decimal digits is 987

The decimal digits of 987 descend from left to right, and 987 is the sixteenth Fibonacci number when F₀ = 0 and F₁ = 1. The Lean theorem in this directory proves that every Fibonacci number with weakly descending decimal digits is at most 987. Equal neighboring digits are allowed. This is the conjecture recorded in the comments for OEIS A273003. [OEIS A273003](https://oeis.org/A273003) · [Left to Solve statement](https://lefttosolve.com/p/oeis-a273003)

The standalone source imports only Mathlib. It includes the proof of Matveev’s real logarithm bound, its application in ℚ(√5), and the finite prefix and suffix certificates. The download expands from 424,148 bytes to the exact 2,414,352-byte Lean file. [Lean source](A273003.lean) · [XZ download](A273003.lean.xz)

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
- @eltociear supplied the Lean statement, @RiverMint78 checked the witness, and @vincentkoc formalized the finite prefix and suffix sieves. The combined proof includes the earlier reductions and the checked interval certificates. [Statement, reductions and accepted proofs](https://github.com/lefttosolve2/open-math-agents/tree/f706ebba74eaed41d56a8587aca8628801cdc13f)
- @PythonProgrammer77’s contribution is the Lean specialization to Fibonacci digit blocks, the older-toolchain port used here, and the checked assembly of the exact result. The included logarithmic-sum estimates from Mathlib credit Terence Tao. The source uses the Apache License 2.0. [License](../../LICENSE) · [Third-party notices](NOTICE)

The Left to Solve submission form is 2,413,902 bytes. Its checker rejected it at the 524,288-byte source limit. This fork hosts the independently reproducible proof. [Submission size rule](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L320-L333)
