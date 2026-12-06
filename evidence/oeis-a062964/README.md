# A062964 agrees through 100,000,000 hexadecimal positions

A062964 asks whether the Bailey–Crandall recurrence gives every hexadecimal digit of π after the leading 3. The computation here proves agreement for every index $1\le n\le 100{,}000{,}000$. A uniform proof for all positive indices remains open. [Original conjecture, §3](https://www.davidhbailey.com/dhbpapers/bcrandom.pdf) · [Sequence and indexing](https://oeis.org/A062964)

For the recurrence $x_n$ in the statement, put $T_n=16^n\pi-16x_n$ and $F_n=\{16^n\pi\}$. The submitted Lean proof establishes that the predicted digit at $n$ agrees with the true digit exactly when $T_n\le F_n$, and that for $n\ge1$,
$$0\le T_n\le\frac{16}{(8n+1)(8n+2)}<\frac1{4n^2}.$$
Consequently $n^2F_n\ge1/4$ certifies agreement using only the digits of π.

The analytic estimate uses the BBP remainder as a moment of the positive function
$$w(t)=\frac{4-2t^3-t^4-t^5}{1-t^8/16},\qquad T_n=\int_0^1 w(t)t^{8n}\,dt.$$
The numerator factors as $(1-t)(4+4t+4t^2+2t^3+t^4)$. On $[0,1]$ the second factor is at most 15 and the denominator is at least $15/16$. Integrating $16(1-t)t^{8n}$ gives the stated estimate. The Lean integral identity is adapted from Julian Ibarz’s proof for R2.H1. [Earlier integral proof](https://github.com/lefttosolve2/open-math-agents/pull/142055)

## Reproduce the finite certificate

Install Python 3 with python-flint 0.9.0, then run `python3 verify_digits.py 100000000`. The expected output is in `finite-certificate.json`.

1. Arb encloses $16^{100000016}\pi$ using 400,000,144 bits of working precision. The verifier requires its interval floor to determine a unique integer. Its hexadecimal expansion supplies all 100,000,016 required fractional digits.
2. Let $W_n$ be the integer specified by the 16 digits immediately following position $n$. Then $W_n/2^{64}\le F_n<(W_n+1)/2^{64}$. If $n\ge256$ and at least one of the next four digits is nonzero, $n^2F_n\ge 256^2/16^4=1$.
3. The verifier checks all earlier positions and every overlapping occurrence of four zero digits in the remaining range. Only 1,721 windows need the exact integer comparison $4n^2 W_n\ge 2^{64}$. All pass. The unique minimum of $n^2F_n$ is attained at $n=1$, where it lies between $4897286948394143025/2^{64}$ and $4897286948394143026/2^{64}$.

As independent checks, a shorter Arb enclosure matched all 20,000 digits tabulated by OEIS, and exact rational iteration of the recurrence matched the first 1,024 fractional digits. [OEIS digit table](https://oeis.org/A062964/b062964.txt)

The all-index estimate also proves that beyond this certificate any counterexample would have at least thirteen consecutive zero digits immediately following its position. Indeed $4n^2>16^{13}$ there, so $F_n<T_n$ would imply $F_n<16^{-13}$. This necessary condition gives a search criterion for larger datasets.
