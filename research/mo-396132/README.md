# Integral factors of symmetric Laurent polynomials

[An answer to MathOverflow 396132](https://mathoverflow.net/questions/396132) · PythonProgrammer77 with Codex

## 1. A factorization test over the integers

Let $Q(x)=a_0+\sum_{k=1}^n a_k(x^k+x^{-k})$. The zero polynomial has the unique integer solution $p=0$. Otherwise take $d$ to be the largest index with $a_d\ne0$. Form $F=x^dQ$ of degree $2d$ and factor over the integers. Take the content $c$ positive and normalize each primitive irreducible factor to have positive leading coefficient.

For a polynomial $f$ with nonzero constant term, write $f^*=x^{\deg f}f(1/x)$, and let $f^\#$ be $f^*$ with its sign adjusted to give a positive leading coefficient.

**Theorem.** There is an integral $p$ with $Q=p(x)p(1/x)$ if and only if $a_0>0$, the content $c$ is a square, and every factor $f$ with $f^\#=f$ has even multiplicity in $F$.

Thus a factor equal to the negative of its reversal also needs even multiplicity. Every pair of distinct reciprocal factors automatically has equal multiplicities.

**Construction.** Start $p$ with the constant $\sqrt c$. For each fixed factor of multiplicity $2e$, multiply by $f^e$. For a two-element orbit $\{f,f^\#\}$ with common multiplicity $e$, choose any $0\le j\le e$ and multiply by $f^j(f^\#)^{e-j}$. Take either overall sign. For the question's vectors $c_0,\ldots,c_n$ take all shifts $x^s p$ with $0\le s\le n-d$.

The number of integer coefficient vectors for nonzero admissible input is therefore

$$
2(n-d+1)\prod_{\text{two-element orbits}}(e+1).
$$

For example $a=(3,1)$ fails because $x^2+3x+1$ is irreducible and self-reciprocal. For $a=(33,20,4)$ one gets $F=(x+2)^2(2x+1)^2$. The six solutions are the two signs of each of $(1,4,4),(2,5,2),(4,4,1)$.

## 2. Proof and other coefficient rings

**Necessity.** Shift a nonzero integral Laurent factor so that its least exponent is zero. Its leading and constant coefficients have nonzero product. Consequently its degree is exactly $d$, and $F=pp^*$. Also $a_0$ is the sum of the coefficient squares. Gauss's lemma gives $c=\operatorname{cont}(p)^2$.

Reversal is multiplicative, preserves content, and takes irreducibles with nonzero constant term to irreducibles. Indeed any factorization after reversal reverses back. Since $F=F^*$, uniqueness of factorization pairs the nonfixed factors. In $pp^*$ each fixed factor occurs twice its multiplicity in $p$. This proves the conditions.

**Sufficiency.** The constructed $p$ has degree $d$, by halving the degree contribution of each orbit. Its product with $p^*$ has precisely the content and normalized factors of $F$. Hence $F=\pm pp^*$. The coefficient of $x^d$ in $pp^*$ is a positive sum of squares. The condition $a_0>0$ forces the plus sign. Conversely, the multiplicities of any factorization must arise from the displayed choices. The sign and shift are unique once the normalized factor is fixed.

**Algebraically closed fields, including characteristic two.** Write $t=x+x^{-1}$. The symmetric expression $Q$ is a polynomial $H(t)$ by the recurrence $S_0=2$, $S_1=t$, $S_{k+1}=tS_k-S_{k-1}$ for $S_k=x^k+x^{-k}$. Factor $H(t)=b\prod_j(t-\lambda_j)$. For each $j$ choose $r_j$ solving $r_j^2-\lambda_j r_j+1=0$. It is nonzero, and

$$
(x-r_j)(x^{-1}-r_j)=-r_j(t-\lambda_j).
$$

Thus $p=u\prod_j(x-r_j)$ suffices with $u^2=b/\prod_j(-r_j)$. This avoids any assumption on the characteristic and gives degree at most $n$.

**General commutative rings.** The Laurent ring is free over $R[t]$ on $1,x$ via $R[t][X]/(X^2-tX+1)$, with $X^{-1}=t-X$. The norm image is precisely the set of $u(t)^2+t u(t)v(t)+v(t)^2$ with $u,v\in R[t]$. The degree reduction for the integer proof uses absence of zero divisors.

## Verification and scope

The old target covers algebraically closed fields away from characteristic two. The factorization criterion over the integers and its proof by unique factorization are given above. `Reciprocal.split` proves the multiplicity rule for any involution on linearly ordered labels. `norm_identity` checks the ring identity. Independent of factorization, `exact_list` and `criterion` give an executable, exhaustive decision procedure in Lean for precisely the integer equations of the question. Its search uses the bound $|c_i|\le\lfloor\sqrt{a_0}\rfloor$ when $a_0\ge0$.

The Python implementation uses the faster factorization method, with SymPy 1.14.0. It compares complete sets of answers against exhaustive search for 3,070 input lists with $0\le n\le2$, $-1\le a_0\le8$ and $-8\le a_k\le8$ for $k>0$.

[Lean proof](Reciprocal.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-396132.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/200549)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Reciprocal.olean Reciprocal.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean ReciprocalAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
