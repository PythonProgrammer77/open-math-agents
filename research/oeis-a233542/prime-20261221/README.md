# Prime factors in Sun's totient problem

**A233542(i) remains open.** This supplement by PythonProgrammer77 studies
$$
 F_n(k)=\varphi(k^2)\varphi(n-k^2)-1
$$
for positive $k$ with $k^2<n$. [Sun's conjecture](https://oeis.org/A233542) asks for a prime output for **every** integer $n>5$. The results below permit composite outputs. The analytic arguments are written proofs for review. Eight Lean modules verify selected algebraic and finite components independently of the open conjecture.

## Main results on paper

For $X<n\le2X$ put $M=\sqrt X$, $L=\log M$. All implicit constants may depend on fixed parameters. Here $P^-$ is the least prime factor and $\Omega$ counts prime factors with multiplicity.

| Inputs | Guaranteed indices per qualifying input | Conditions on the output $F$ |
|---|---|---|
| [All except $O_B(X/L^B)$ for any fixed $B>0$](analysis/nine.md) | $\gg_B M/(L^4\log L)$ | Squarefree, $P^-\ge M^{0.16}$, $\Omega\le9$ |
| [All except $O_B(X/L^B)$ for any fixed $B>0$](analysis/sharp.md) | $\gg_B M/(L^3(\log L)^4)$ | Squarefree, $P^-\ge M^{0.12}$, $\Omega\le13$ |
| [A positive proportion in each class modulo six](analysis/three.md) | $\gg M\log\log\log M/\log X$ | Squarefree, $P^-\ge M^{0.4}$, $\Omega\le3$ |
| [All except $O(X^{0.95})$](analysis/availability.md) and [every sufficiently large square](analysis/pt.md) | $\gg M$ | No proper powers, $P^->(\log\log M)^{1+c}$ for some $c>0$, $\Omega\ll\log\log M$ |

The first three rows also give $F+1=\varphi(k^2(n-k^2))$. In the first two rows $n-k^2$ is prime. The exceptional sets are separate. A positive proportion result in the third row cannot replace the almost-all quantifier in the first. The small prime-divisor threshold in the last row is the price of a smaller exceptional set and coverage for squares.

**The signed estimate.** [The ledger](LEDGER.md) recovers (8) from the previous session. [The polynomial-cutoff calculation](analysis/polynomial.md) and [its three-prime extension](analysis/nine.md) evaluate the actual signed Möbius sum through $d\le M^{0.495}$ on the latter family for almost all inputs. The longer divisors can still cancel its positive main term. On a positive proportion of inputs in every class modulo six, [squarefree composites with two to seven factors](analysis/product-obstruction.md) survive every divisor test through that same cutoff. This rules out a common pointwise lower weight based solely on these tests and squarefreeness. A signed estimate exploiting more of the arithmetic remains possible.

**The proposed perfect-power argument.** The [audit](analysis/powers.md) proves the density $\log(4/3)/4$ and improves the proposed cube exponent $5/6$ to $7/12$. The single exceptional set for exponents at least five has exponent $4/5$. A separate [two-prime construction](analysis/protected.md) excludes proper powers with no exceptions on a positive-density subfamily. The [R3 upper bound](analysis/explicit.md) is effective from $n\ge 2^{4\cdot10^{18}}$. The lower bound and the finite gap are open.

## Reading the proofs

1. The [singular series](analysis/sing.md) controls truncation in the denominator. The [first distribution proof](analysis/bv.md) handles progressions sharing prime factors with the circle denominator. The [quadratic inverse estimates](analysis/strong.md) raise the level on the prime-pair family. See the [local sieve](analysis/localprime.md) and [linear sieve](analysis/sharp.md) for the transfer to almost-primes.
2. The [two-prime product in the index](analysis/product.md) uses mean squares in progression classes. Section 8 gives a uniform character estimate by excluding a polynomial square. The [nine-factor proof](analysis/nine.md) bounds exceptional residue pairs for each frequency separately, permitting the larger level of distribution. Its final section handles the logarithm in the signed sum.
3. The [single-prime obstruction](analysis/obstruction.md), [product obstruction](analysis/product-obstruction.md) and [three-factor proof](analysis/three.md) give complementary lower bounds averaged over inputs. The remaining [moment](analysis/graph.md), [local-factor](analysis/local.md), [restricted moment](analysis/restricted.md) and [signed first moment](analysis/signed.md) notes distinguish centered estimates from actual uncentered bounds. [Infinitude questions](analysis/shifted-status.md) and the [ledger](LEDGER.md) summarize the remaining obstacles.

Relevant comparisons include [Kumchev and Liu on sums of primes and prime squares](https://arxiv.org/abs/0801.0130), [Irving on almost-prime values of fixed polynomials at prime arguments](https://arxiv.org/abs/1410.3333) and [Grimmelt and Teräväinen on two Chen primes](https://arxiv.org/abs/2508.16400). The extra output here couples the variables, and the polynomial in the prime argument varies with the input. These results are context for the search. The proofs here do not assume a transfer from any of those theorems.

## What Lean checks

| File | Checked assertions |
|---|---|
| [Powers233](lean/Powers233.lean) | Product identity, no even power, cube congruence and exceptional square obstruction |
| [Clean233](lean/Clean233.lean) | Exact prime detector on the complement of the cover, including positivity of the sum |
| [Cover233](lean/Cover233.lean) | A common finite cover and its explicit cardinality bound |
| [Gap233](lean/Gap233.lean) | Divisor switch for $h=1$ and sufficient conditions excluding every shift in the window |
| [Level233](lean/Level233.lean) | Primality from a surviving index on that family and comparison of levels from a bound on intervening shifts |
| [Protected233](lean/Protected233.lean) | Deterministic exclusion of every prime exponent given the stated size and coprimality conditions, reduction from all exponents, prime-pair identity |
| [Pair233](lean/Pair233.lean) | Prime-triple product, uniqueness of a residue pair up to interchange and the squarefree detector |
| [Discriminant233](lean/Discriminant233.lean) | The discriminant identity and impossibility of a polynomial square by degree in characteristic different from two |

[Clean build output](checks/lean.log) lists the axioms of the checked results. The [official R3 replay](checks/R3.log) is for the unchanged, previously submitted reduction only. The analytic estimates, asymptotic thresholds and the original theorem have no Lean proof in this package.

## Reproduction

Run the following from this directory. Use a cached formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the two earlier supplements, in that order. The first supplement is the root of the research folder [at the first pinned commit](https://github.com/PythonProgrammer77/open-math-agents/tree/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542). The [second supplement](https://github.com/PythonProgrammer77/open-math-agents/tree/24064461ece32443c638441f8ddd89ec3499b927/research/oeis-a233542/resume-20261221) is its own subdirectory.

```bash
sha256sum -c SHA256SUMS
bash lean/verify.sh "$FORMAL_CONJECTURES" "$FIRST_SUPPLEMENT" "$SECOND_SUPPLEMENT"
```

The script checks prior manifests, imports Mathlib directly in the earlier arithmetic file and extracts exactly the proved square-defect lemma from R3 in a fresh temporary build. The open statement is never loaded. No numerical witness tables are needed. The local archive contains all three supplements as siblings, so only the first script argument is needed there.

