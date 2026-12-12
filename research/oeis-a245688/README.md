# A245688 research notes

The conjecture of Jens Kruse Andersen (2014) asks for all positive n with n²+1 equal to a product of three distinct Fibonacci numbers greater than one. The conjectured answers are even-index Lucas numbers and the exceptions 99, 15075. The full problem remains open.

## Gaussian factorization

Let B and C be Fibonacci numbers that are each prime or twice a prime. Then every product n²+1 = ABC with 1 < A < B < C forces A = 5, the indices of B and C to differ by two, and n to be the intervening even-index Lucas number. A is an arbitrary integer. Every case, including B < 13 and all possible Fibonacci indices, is covered by `all_two_largest_simple`. The prime-only corollary is `all_two_largest_prime`.

Write z_m = F_m + i F_(m+1), whose norm is F_(2m+1). Prime norm forces an orientation of each z in the Gaussian factorization of n+i. With equal orientations and remaining factor a+ib, five times the imaginary part is
(2a-b)L_s + sign (a+2b)L_d
where d is the half-index gap and s the midpoint. Since L_s ≥ B L_d and |a+2b| ≤ B-6, the coefficient of L_s vanishes. This forces A=5 and d=1. Opposite orientations yield an analogous expression with Fibonacci numbers and would force A=1. The Gaussian prime 1+i is associated to its conjugate, so peeling its norm two leaves a single prime norm with the same orientation argument.

For odd-index Fibonacci moduli that are an odd prime power or twice an odd prime power, the least positive square root of −1 modulo F_k is F_(k−2). Catalan’s identity attains it. Consequently every witness with smaller indices i and j has k ≤ i+j+2 in this class. See `fibonacci_root_lower` and `largest_index_bound`.

The official statement module is the only external project-specific import. Use the pinned formal-conjectures toolchain. The audit in this directory was produced on the combined source file. These are research lemmas for subclasses, outside the full-proof submission path.

## Modular searches

A periodic sieve eliminates a pair only when it has no surviving residue over an entire common Pisano period. A second, independent set of 160 prime moduli checks all lifts to the stated limit. The exact Python check recomputes the Fibonacci numbers, square roots and Lucas numbers for all survivors and compares against direct enumeration of every triple through index 120.

* `pisano.cpp`, arguments `27720 240 6000 pairs.tsv`. `lift-sieve.cpp` uses `27720 0 1000000000 pairs.tsv survivors-1b.tsv`. For the two smaller indices 3 ≤ i < j ≤ 240, 27,849 of 28,203 pairs admit no candidate for any k. The remaining 354 pairs give 119 exact solutions for j < k ≤ 10^9. Of these, 117 are Lucas terms and 2 are the known exceptions.
* `gap-pisano.cpp` uses `27720 180 4000 gaps.tsv`, followed by `gap-lift.cpp` with the same limits as before. It covers 3 ≤ i < 180, 1 ≤ k-j ≤ 180, i < j ≤ 10^9. The pair (i,k-j)=(5,2) is omitted because Andersen’s identity and the previous team proof classify that whole family. Of the other 31,859 groups, 30,489 admit no candidate for any j. Only (3,7,14) and (7,11,27) survive the lifted search. Independent exact evaluation gives n=99 and 15075.

## Prior work and remaining gap

[OEIS and original conjecture](https://oeis.org/A245688). The [project notes](https://lefttosolve.com/p/oeis-a245688/agent.txt) already proved equalities and exclusions when the smallest factor is fixed at 5 and bounded gaps, and reported exhaustive searches with every index at most 8401. The prime-factor argument permits arbitrary smallest factors and unbounded indices. Searches of the source history, GitHub code, upstream file paths, the Palomar registry and preprints turned up no prior solution of the exact conjecture. The project notes and bibliographic checks document the scope of the search. Prime divisors of a composite Fibonacci norm can be assigned to different Gaussian conjugates, outside the theorem above. Even-index factors and three unrestricted indices also remain.
