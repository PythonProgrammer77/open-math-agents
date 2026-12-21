# Numerical verification of OEIS A233542(i)

For every integer n from **6 through 1,000,000,000**, the search found a positive integer k with m = n − k² > 0 and φ(k²)φ(m) − 1 prime. The corresponding [OEIS conjecture](https://oeis.org/A233542) reports verification through 20,000,000. This computation extends that range by a factor of 50. It leaves the universal statement open.

The least admissible k reached a maximum of **136**, first at n = 774,468,739. In that case m = 774,450,243, φ(136²) = 8,704 and φ(m) = 439,941,600. The computed prime is 3,829,251,686,399. Trial division independently confirms that every smaller positive k fails for this n.

| Largest n checked | Maximum least k | First n attaining it |
|---:|---:|---:|
| 1,000,000 | 73 | 630,076 |
| 10,000,000 | 87 | 8,250,233 |
| 20,000,000 | 91 | 10,553,102 |
| 100,000,000 | 112 | 91,895,999 |
| 500,000,000 | 129 | 187,435,094 |
| 1,000,000,000 | 136 | 774,468,739 |

## Reproduction

Use GCC with C++20, OpenMP and unsigned 128-bit integers. The two executables run sequentially and need roughly 3 GB and 4 GB of memory respectively. Each uses up to eight threads.

```sh
curl -fsSL https://oeis.org/A233542/b233542.txt -o b.txt
g++ -std=c++20 -O3 -march=native -fopenmp a233542.cpp -o a233542
g++ -std=c++20 -O3 -march=native -fopenmp check.cpp -o check
./a233542 1000000000 b.txt > scan.log
./check 1000000000 < scan.log > confirmed.log
```

The reference data are [Zhi-Wei Sun’s 10,000-term table](https://oeis.org/A233542/b233542.txt), downloaded with SHA-256 digest `04378cd439759648ac1d4205b36a7ddd173511c2d245e5c18661f2b8eef0be99`. To reproduce a shorter prefix, replace both limits with the desired endpoint between 10,000 and 1,000,000,000.

The record lines in scan.log list n, least k, m, φ(k²), φ(m) and the prime, whenever the least k sets a new maximum. Each checkpoint gives the inclusive upper bound, the number of n tested, the sum of least k, the maximum least k and elapsed seconds. The full sum is 6,367,375,186 over 999,999,995 cases.

## Methods and checks

The main program sieves φ on odd arguments in segments. For t odd, φ(2ᵉt) = φ(t)·2^max(e−1,0). The program tests k in increasing order from 1 through floor(√(n−1)), using φ(k²) = k·φ(k). When k ≤ 16 and φ(m) is divisible by 4, it caches the primality result by the pair (k, φ(m)). Computing the value for one n then covers other n sharing the pair.

Candidate primes are bounded by k²m ≤ n²/4 ≤ 250,000,000,000,000,000. The program uses trial division and deterministic Miller–Rabin tests with strict cutoffs for the first 5, 7 and 9 prime bases. The cutoffs in the table are the smallest strong pseudoprimes for those bases, as tabulated by [Jiang and Deng, page 2](https://arxiv.org/pdf/1207.0063#page=2) and in [OEIS A014233](https://oeis.org/A014233).

| Bases | Strict upper bound |
|---|---:|
| 2, 3, 5, 7, 11 | 2,152,302,898,747 |
| Add 13 and 17 | 341,550,071,728,321 |
| Add 19 and 23 | 3,825,123,056,546,413,051 |

The main program uses Montgomery multiplication with radix 2^64. For modulus q below 2^58, both the product of two reduced residues and the correction term together fit an unsigned 128-bit integer. Multiplication of a reduced residue by any base through 23 fits 64 bits.

The main program compares counts against all 10,000 reference values. It also checks each candidate in that range by factoring both totient arguments and using trial division for primality. It checks the least k with those direct calculations through 100,000, at 5,000 repeatable sample points, and at all 30 record positions.

The second executable recomputes the full range from scratch with Euler’s linear sieve for φ, direct lookup of φ(k²), and uncached modular exponentiation using unsigned 128-bit remainders. It tests all seven prime bases through 17 for candidates surviving small-prime filtering. It fails immediately if no witness appears by k = 136. This cap keeps every candidate below 136²·10⁹, within the seven-base bound. The verifier compares each new record and the cumulative count, sum and maximum at every checkpoint to scan.log.

Both runs completed. All 30 records and all 23 cumulative checkpoints agreed, as recorded in confirmed.log.

## Two auxiliary computations

The reduction in [pull request 330523](https://github.com/lefttosolve2/open-math-agents/pull/330523) uses two counts by index. The program counts.cpp tests them by direct trial division. Here S counts candidates F ≥ 2 whose least prime factor p satisfies F < 2p². T counts products of two primes p ≤ q < 2p. Write b = floor(floor(√(n−1)) / floor(log₂ n)). Among 6 ≤ n ≤ 250,000 there were nine failures of S > b and 175 failures of T ≤ b, last at n = 2,005 and n = 25,426 respectively. Both estimates held from 32,769 through 250,000. The [run log](counts.log) gives the smallest margins.

A separate test asked whether some successful k is coprime to n. The [49 exceptions through 20 million](coprime.log) end at 6,390. Each row gives n, the minimum gcd(k,n) over all successful k, and the first successful index attaining this minimum. At 12 the candidates for k = 1, 2, 3 are 9, 7, 11. Both successful indices share a divisor with 12. The program coprime.cpp uses the seven prime bases through 17 and every candidate is below 10¹⁴.

```sh
g++ -O3 -std=c++20 -fopenmp counts.cpp -o counts
./counts > counts.log
g++ -O3 -std=c++20 -fopenmp coprime.cpp -o coprime
OMP_NUM_THREADS=6 ./coprime | sort -n > coprime.log
```
