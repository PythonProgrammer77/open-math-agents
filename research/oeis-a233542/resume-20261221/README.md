# A233542(i) · research supplement for 21 December 2026

**The universal conjecture remains unresolved.** This supplement records new results for [Sun's question](https://oeis.org/A233542) and an independent replay of the [previous work](https://github.com/PythonProgrammer77/open-math-agents/tree/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542). The [new pull request](https://github.com/lefttosolve2/open-math-agents/pull/332956) contains a reduction. It passed the [project check](https://github.com/lefttosolve2/open-math-agents/actions/runs/50863233732/job/156990332547). Both of its hypotheses remain open as Lean goals.

Let $M=\lfloor\sqrt{n-1}\rfloor$, $1\le k\le M$, $m=n-k^2$ and $F=F_n(k)=\varphi(k^2)\varphi(m)-1$. We seek at least one prime value at every $n>5$. Counts retain repeated values at different indices.

## What is left to prove

Count $S$ indices with $2\le F<2P^-(F)^2$ where $P^-$ denotes the least prime factor. Count $T$ indices with $F=pq$ for primes $p\le q<2p$. Then **the exact remaining assertion is**

$$
 \forall n>100000,\qquad S(n)>T(n).
$$

[Equivalent233.lean](lean/Equivalent233.lean) proves the equivalence in both directions using the earlier Lean certificate. It also proves an exact version for a variable additive gap. [The synthesis](analysis/synthesis.md) shows which estimates are stronger than necessary and where the parity question remains.

## Kernel-checked results

| Result | Lean file |
|---|---|
| An adaptive comparison of survivors with shifted squares implies the original theorem | [R3](reductions/oeis-a233542.R3.lean), [finite bridge](lean/Conclusion233.lean) |
| Four congruences, a gcd identity, the inverse condition and gap discriminants | [Arithmetic233](lean/Arithmetic233.lean) |
| A weighted count for arbitrary cutoffs covering the cube-root through square-root range, with a unique divisor $1\bmod4$ on each interior composite survivor | [Variable233](lean/Variable233.lean) |
| For every $T$, some square input has at least $T$ composite outputs with $F+1$ square | [Family233](lean/Family233.lean) |
| More than $2^{617}$ distinct inputs $n>2^{5812}$ have witnesses $k\in\{1,2,4,8,16\}$ | [Many233](lean/Many233.lean) |

The last result uses a common 5820-bit prime. [Trace233](lean/Trace233.lean) proves a sufficient Lucas criterion and [Explicit233](lean/Explicit233.lean) applies it. [Choices233](lean/Choices233.lean) and [Table233](lean/Table233.lean) certify 300 rows of 1300 prime choices using the previous trial-division theorem. The [generator](analysis/selected.py) reconstructs the table and initial trace. The kernel checks them independently. A wider calculation using the same prime gives [more than $2^{784}$ distinct inputs above $2^{5279}$](analysis/exact.md). The latter count has a deterministic Python replay. All these families are finite.

## Written arguments

These results have been checked in separate mathematical reviews during the investigation. They are research drafts with no kernel verification or external peer review.

* **Uniform upper estimate.** With $L=\lfloor\log_2 n\rfloor$, $G=\lfloor\log_2 L\rfloor$ using base two, let $C_j$ count indices with $F+h^2=t^2$, $0\le h<j$, $t\ge h+2$. Uniformly for $3\le j\le G$, $C_j=o(M/(LG))$. Combine the [square-product estimate](analysis/square.md) and [character estimate](compute/character.md) as in [equation (3)](analysis/synthesis.md). This proves R3.H2 for all sufficiently large inputs on paper. There is no explicit cutoff here. The lower estimate carries the remaining large-input difficulty.
* **Prime or two separated primes.** Write $\log_3 X=\log\log\log X$ with natural logarithms. For every sufficiently large $X$ and $\log X/\log_3 X\le K\le\log^3 X$, at least $cX$ inputs $X/2<n\le X$ have at least $cK\log_3 X/\log X$ coprime indices $k\in[K,2K]$ giving a prime above $X^{0.12}$ or two primes $P,Q$ with $P\ge X^{0.12}$ and $Q/P\ge X^\gamma$. The constants $c,\gamma>0$ are absolute. See [the proof](analysis/chen.md), [linear sieve and second moments](analysis/almost.md), and [the bound on balanced factors](analysis/balanced.md). The cofactor and the prime input to the linear forms vary with $n$. This argument cannot be applied to a single prescribed input.
* **Parity and sparsity.** [The weighted analysis](analysis/phase4.md) controls proper powers, gives a one-sided signed criterion, and proves that particular absolute-error and unrestricted bilinear comparison estimates are impossible here. The signed estimate itself is open.
* **Totient structure.** [The arithmetic analysis](analysis/algebra.md) gives complete valuations, order constraints, a bound on witnesses at prime inputs and a strengthened necessary consequence concerning primes one less than a totient. Two explicit counterexamples rule out automatic reduction of every successful product to a single totient.
* **Adversarial tests.** [Factor-ratio and cube-root tests](compute/README.md) and [additive-gap tests](compute/R3.md) cover 30,940 targeted inputs plus separate earlier intervals. They falsify several natural variants. They find no counterexample to either R2 hypothesis in its claimed range. The [research ledger](LEDGER.md) records additional tests, audits and limitations.

## Reproduction

Use [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1, the Mathlib checkout and compiled cache. From this directory on the research branch run

~~~sh
sha256sum -c SHA256SUMS
bash lean/verify.sh /path/to/formal-conjectures ..
OLD=.. OUT=. python3 -B audit/validate_old.py
for test in selected exact extended non_totient
do
  python3 -B "analysis/$test.py" | diff - "analysis/$test.log"
done
(cd compute && bash reproduce.sh && bash reproduce-r3.sh)
~~~

In the standalone archive the earlier directory is a sibling. Replace the second argument to the Lean script and the OLD setting with **../A233542**. The script verifies the earlier manifest and compiles in a fresh temporary directory. The [clean log](checks/clean.log) lists dependencies. The warning in the unchanged upstream statement comes from its declaration placeholder. Only its type is used. The new proofs use no additional axioms, proof placeholders or native evaluation. To repeat the project check, copy the one R3 file into the reductions directory of the [pinned project checkout](https://github.com/lefttosolve2/open-math-agents/tree/15ed555e654d9cfe041bff71b2d1b8f942a03425) and run **tools/oma.sh check oeis-a233542.R3** in its prepared environment.

Prepared for [Left to Solve](https://lefttosolve.com/p/oeis-a233542) by **PythonProgrammer77** with Codex (GPT-6). See the [original statement](https://github.com/lefttosolve2/open-math-agents/blob/15ed555e654d9cfe041bff71b2d1b8f942a03425/statements/oeis-a233542.lean), [R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a233542.R1.lean) and [R2 submission](https://github.com/lefttosolve2/open-math-agents/pull/330523) for provenance. This supplement makes no claim of priority.
