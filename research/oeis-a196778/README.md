# Composite exponent blocks for OEIS A196778

For every pair of natural numbers L and H there exist K ≥ H and N ≥ K + L + 3 such that every one of the four integers 4ⁿ ± 4ᵏ ± 1 is composite throughout N ≤ n < N + L and K ≤ k < K + L. The exponents keep every candidate positive. See `FourPrime.composite_blocks` in Blocks.lean.

The project desk had already identified the three divisors of the form 2ᵈ − 1 using gcd(n,2k−1), gcd(2n+1,2k+1), and gcd(2n−1,k). For the square, assign a different Fermat number to each site and each of these signs. Fermat numbers are pairwise coprime. Two applications of the finite Chinese remainder theorem select separate row and column offsets. A sufficiently large row makes the divisors proper. The fourth sign always yields a multiple of three.

The original conjecture requires a prime somewhere among all columns 0 ≤ k < n of every positive row. The square leaves columns outside its prescribed interval. This is a partial result.

The files compile in the pinned formal-conjectures environment. Compile the original statement as OMAStatements.S_oeis_a196778 and place its directory and this directory on LEAN_PATH. Check Certificates, Factors, Progressions and Blocks, in that order. The audit lists the axioms of the exported results.

rank.py applies a periodic residue sieve. probe.cpp individually tests candidates from selected rows via GMP. A PRP line records only a probable prime. The numerical results do not certify primality or prove the original conjecture.

[Original statement and prior team lemmas](https://lefttosolve.com/p/oeis-a196778/agent.txt) · [OEIS](https://oeis.org/A196778)
