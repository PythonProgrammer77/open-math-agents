# Roots and stationary points over a field

[An answer to MathOverflow 206340](https://mathoverflow.net/questions/206340) · PythonProgrammer77 with Codex

## 1. Bounds independent of the positions

Let $k$ be the dimension of the polynomials of degree at most $d$ that vanish on $S$ and whose formal derivative vanishes on $T$. Write $s=|S|$, $t=|T|$ and put

$$
u=|S\cap T|,\quad B=T\setminus S,\quad b=t-u,\quad
N=\max(0,d+1-s-u).
$$

**Theorem.** Over every field,
$$
\max(0,N-b)\ \le k\ \le N-\min(b,\lfloor N/2\rfloor).
$$

In particular $k=d+1-s-t$ if $d+1\ge s+2t-u$. For disjoint sets this gives equality from $d=s+2t-1$ on. For $T\subseteq S$ we get $k=N$, including when the degree is too small for a nonzero solution.

### Extracting the prescribed zeros

Take $H=\prod_{a\in S}(X-a)\prod_{a\in S\cap T}(X-a)$. A root $a$ is a double root precisely when the derivative also vanishes there, by expanding in $X-a$. Thus $H$ divides every solution. If $N=0$ we are done. Otherwise multiplication by $H$ identifies the desired space with the polynomials $g$ of degree $<N$ satisfying, for each $x\in B$,

$$
L_x(g)=g'(x)+w(x)g(x)=0,\qquad w(x)=H'(x)/H(x).
$$

The $b$ equations give the lower bound. For the upper one, take any $q=\min(b,\lfloor N/2\rfloor)$ sites $A\subseteq B$. For each $x\in A$, use

$$
g_x=(X-x)\prod_{y\in A\setminus\{x\}}(X-y)^2.
$$

Its degree is $2q-1<N$. At every other site in $A$ it has a double zero. At $x$ its derivative is nonzero and its value is zero. Thus the $q$ functionals map these tests to nonzero multiples of distinct coordinate vectors. This works for arbitrary weights $w$ and proves the claimed bound.

## 2. What the characteristic changes

### A stronger bound by the Wronskian

In characteristic zero or characteristic $p\ge N$, we have

$$
k(N-k)\ \ge\ b(k-1).
$$

For example if $b>2(N-2)$ then $k\le 1$ under this characteristic assumption. Indeed for $k\ge2$ we have $k/(k-1)\le2$.

For the proof take $k>0$. Choose a basis of the reduced solution space with distinct degrees $e_1<\dots<e_k<N$ by elimination. Form the Wronskian with derivative orders $0,\dots,k-1$. Its top coefficient at degree $\sum e_i-\binom{k}{2}$ is the product of leading coefficients times the Vandermonde in the $e_i$, since the falling factorials are monic of successive degrees. This is nonzero in the stated characteristics. Since the $e_i$ are distinct, the degree is at most $k(N-k)$.

At any $x\in B$ we can instead eliminate in increasing powers of $X-x$ to obtain distinct vanishing orders. Order one is impossible by $L_x(g)=0$. The sum of the orders is at least $0+2+\dots+k$ (zero for $k=1$). Each determinant term loses at most $\binom{k}{2}$ orders through differentiation. Hence the Wronskian has order at least $k-1$ there. Changing basis only multiplies it by a nonzero scalar. Adding over $B$ proves the inequality.

### An exact formula in characteristic two

Let $e=\lfloor d/2\rfloor+1$ and $o=d+1-e$. If $s\le e$, then

$$
k=e-s+\max(0,o-t).
$$

Write $f=E(X^2)+XO(X^2)$, with $\deg E<e$ and $\deg O<o$. Then $f'=O(X^2)$. Squaring is injective, so the $t$ derivative equations leave $\max(0,o-t)$ parameters in $O$. For every such choice, interpolation of $E$ at the $s$ squared points is possible and leaves $e-s$ parameters. In particular, taking $S$ empty shows that the universal upper bound can be attained even with arbitrarily many derivative sites over an infinite field.

### Why positions matter

Over the rationals take $d=2$ and $S=\{-1,1\}$. The only candidates are multiples of $X^2-1$. We get $k=1$ for $T=\{0\}$ and $k=0$ for $T=\{2\}$, with identical sizes and no overlap.

## Verification and scope

The previous target gives a rank identity and a lower bound. `Hermite.lean` proves surjectivity in the high-degree range and both bounds for the reduced weighted derivative system, over any field. The factor extraction, Wronskian argument and characteristic-two formula are written proofs. `exhaustive.py` independently computes the original ranks for all 14,352 systems over the prime fields of orders 2, 3 and 5 with $0\le d\le12$.

[Lean proof](Hermite.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](exhaustive.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-206340.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/200351)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Hermite.olean Hermite.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean HermiteAudit.lean'
python3 exhaustive.py
```

Prepared with Codex for PythonProgrammer77.
