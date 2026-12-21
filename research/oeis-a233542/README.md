# OEIS A233542, part (i)

**The universal conjecture remains open.** [Pull request 330523](https://github.com/lefttosolve2/open-math-agents/pull/330523) submits a Lean reduction and a proof of its finite step. Two uniform estimates remain to be proved.

[Zhi-Wei Sun’s conjecture](https://oeis.org/A233542) asks whether, for every integer $n>5$, some positive integer $k$ with $k^2<n$ makes

$$
F_n(k)=\varphi(k^2)\varphi(n-k^2)-1
$$

prime. The [formal statement](lean/OMAStatements/S_oeis_a233542.lean) sets $m=n-k^2>0$ explicitly. Both totients are positive, so natural subtraction agrees with integer subtraction. At $n=5$ both choices give 1. At $n=6$, taking $k=1$ and $m=5$ gives the prime 3. Parts (ii) and (iii) of the entry ask different questions.

## Evidence and theorems

| Result | Verification |
|---|---|
| Every $6\le n\le32{,}768$ | [Single-file proof of H1](proofs/oeis-a233542.R2.H1.lean), [local project verdict](checks/finite-step.log) |
| Every $6\le n\le100{,}000$ | [Lean theorem Sun.verified](lean/Verified.lean), [audit log](checks/lean.log) |
| Every $6\le n\le10^9$ | [Two independent computations](compute/README.md), [first search](compute/scan.log), [second search](compute/confirmed.log) |
| 2,212 distinct inputs above $2^{2211}$ | [Lean proof using the Lucas–Lehmer test at exponent 4423](lean/MersenneFamily.lean), [audit](checks/mersenne.log) |
| 11,463,996,416 distinct inputs above $2^{262}$ | [Explicit finite construction](analysis/mersenne.md) using [40 published Mersenne primes](https://www.mersenne.org/primes/) |

The consecutive search extends the cutoff of $2\cdot10^7$ reported in the OEIS entry by a factor of 50. The maximum least successful $k$ was 136, first at $n=774{,}468{,}739$. The witness has $m=774{,}450{,}243$ and gives $8704\cdot439941600-1=3829251686399$. The two searches agreed on all 30 records and all 23 cumulative checkpoints. They establish a finite range by computation. The independently kernel-checked consecutive range ends at 100,000.

## The remaining estimates

For each $n$, write $M=\lfloor\sqrt{n-1}\rfloor$ and $b=\lfloor M/\lfloor\log_2 n\rfloor\rfloor$. Count indices $1\le k\le M$, including each occurrence of a repeated value.

* $S$ counts values $F=F_n(k)\ge2$ with $F<2P^-(F)^2$, where $P^-$ denotes the least prime factor.
* $T$ counts values $F=pq$ with primes $p\le q<2p$.

Every prime contributes to $S$. If a composite contributes, write $p=P^-(F)$ and $q=F/p$. Then $p\le q<2p$. A composite $q$ would have two prime factors at least $p$, giving $q\ge p^2\ge2p$. Hence $q$ is prime. Conversely, every product counted by $T$ satisfies the condition for $S$. Thus the exact number of successful indices is $S-T$.

The [Lean reduction](reductions/oeis-a233542.R2.lean) proves sufficiency of the following two estimates for **every** $n>32768$, together with the finite proof.

| Open hypothesis | Estimate |
|---|---|
| H2 | $S>b$ |
| H3 | $T\le b$ |

These are sufficient estimates. Neither is claimed to follow from the conjecture. The cut at $2^{15}$ accommodates exceptions to these estimates and permits a compact finite proof. At $n=2005$ one has $S=b=4$. At $n=25426$ one has $T=12>b=11$. [Direct factorization](compute/counts.log) confirms both estimates for $32769\le n\le250000$. The [combined theorem](lean/Conclusion.lean) supplies the initial range and leaves exactly H2 and H3 as assumptions.

## Additional results

* [Avoiding fixed prime divisors](lean/Local.lean) uses $\varphi(k^2)=k\varphi(k)$. Thus $F_n(k)\equiv-1\bmod k$. For any $z\ge3$, every admissible multiple of the primorial $z\#$ yields $F>1$ without a prime divisor up to $z$. At least $\lfloor M/(z\#)\rfloor$ indices have this property.
* [How often small witnesses succeed](analysis/density.md) bounds the number of successful pairs with $n\le X$ and $k\le K$ by $O(XK\log\log\log X/\log X)$. In particular, any fixed finite set of indices fails for almost every input.
* [Typical congruences](analysis/primorial.md) estimates the smallest prime missing from the product of totients. It explains why many candidates pass tests using only small primes.
* [A necessary consequence](lean/Consequence.lean) proves in Lean that A233542 would imply infinitely many primes $q$ for which $q+1$ is a totient. The [quantitative version](analysis/shifted.md) bounds how often different inputs can give the same output. These implications use the conjecture as a hypothesis.
* [The cube-root cutoff](analysis/parity.md) explains an obstacle to obtaining a lower bound with a conventional sieve. The calculation separates facts about the arithmetic sequence from comparisons with a model.

The written analytic arguments have been reviewed for consistency. They have no Lean certificates here. This work makes no priority claim.

## Reproduction

Use a checkout of [formal-conjectures at the pinned commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib dependencies and cache. The verification script builds the supplied modules in a fresh temporary directory. It uses Lean 4.33.1 and may run up to five Lean processes concurrently.

~~~sh
sha256sum -c SHA256SUMS
python3 lean/rebuild.py
bash lean/verify.sh /path/to/formal-conjectures
~~~

The [Python check](lean/rebuild.py) reproduces the packed tables by a totient sieve and trial division. The Lean proofs check the totient recurrences and the primality and witness tests themselves, independently of the generator. For the large range, the greatest prime needed by the table is 39,968,639. Above 6,400 a single gcd with $6400!$ excludes every possible composite up to that maximum. For smaller values the factorial is truncated below the candidate to avoid dividing a prime by itself.

The original statement file has its upstream placeholder and attribution. The proof modules refer to the statement's type. The printed axiom lists contain only the three allowed foundations of Lean. A warning about the exponent 2,211 in the sparse family concerns expression evaluation. The kernel checked that theorem. The local project checks are recorded for [the reduction](checks/reduction.log) and [the finite proof](checks/finite-step.log). The [numerical instructions](compute/README.md) cover both complete searches and the two auxiliary tests.

Prepared for [Left to Solve](https://lefttosolve.com/p/oeis-a233542) by **PythonProgrammer77** with Codex (GPT-6). The upstream statement credits **keiichisince1986-bot**. The [earlier reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a233542.R1.lean) by **prathameshnium** split off the range through 1,005.
