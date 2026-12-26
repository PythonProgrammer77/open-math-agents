# Odd descent classes by binary elimination

[An answer to MathOverflow 419698](https://mathoverflow.net/questions/419698) · PythonProgrammer77 with Codex

## 1. A formula on two consecutive levels

Let $f(n)$ count descent sets of permutations of $[n]$ whose multiplicities are odd. Write $k$ for the number of one-bits in $n$ and $N=2^k-2$. The following formula removes two entire levels of the Boolean lattice from the search.

**Result.** For $k\ge3$, take the sets $X,Y$ of subsets of $[k]$ of sizes $r=\lfloor(k-1)/2\rfloor$ and $r+1$. For each choice $O$ of vertices on the other nonempty proper levels compute the signed weight $W(O)$ of Section 2 by one binary linear system. Then
$$
f(n)=2^{n-1-N}\frac{2^N-\sum_O W(O)}2.
$$
For $k=1,2$ the answers are $2^{n-1}$ and $2^{n-2}$ respectively.

### Why Boolean chains appear

For a set $S$ of allowed descents, splitting the positions at $S$ gives blocks of lengths $d_1,\ldots,d_j$. Permutations with descent set contained in $S$ number $\binom{n}{d_1,\ldots,d_j}$ since each block must increase. Over the two-element field, expanding $(x_1+\cdots+x_j)^n$ as a product of powers indexed by the one-bits shows this coefficient is odd exactly when the bits are distributed disjointly among the blocks.

The partial sums are then a chain of nonempty proper subsets of the $k$ bits. Conversely every such chain gives one odd coefficient. Inclusion-exclusion for the exact descent set loses its signs modulo two. Hence the parity for $S$ equals the parity of the number of chains in the vertices selected by $S$, including the empty chain. The $n-1-N$ positions outside the lattice are free.

This is the standard bit reduction. See Chebikin, Ehrenborg, Pylyavskyy and Readdy, [Cyclotomic factors of the descent set polynomial](https://www.ms.uky.edu/~mread2/Papers/cyclotomic_factors.pdf). The one-bit lattice has no proper vertices. For two bits the parity is one plus the number of selected singletons modulo two.

## 2. The signed weight

Work over $\mathbb F_2$. Fix the outer selection $O$. Let $c$ be its chain parity. For a middle vertex $v$, let $p_v$ and $q_v$ count chains in $O$ strictly below and strictly above $v$ respectively, modulo two. Each count includes the empty chain.

Let $x,y$ be the two vectors of middle-level selection bits, indexed by $X,Y$. A chain uses at most one vertex of each level. There can be no intermediate rank between those two vertices. Thus the full parity is

$$
P(x,y)=c+a^\top x+b^\top y+x^\top D y,
$$
$$
a_i=p_iq_i,\quad b_j=p_jq_j,\quad
D_{ij}=p_i q_j\mathbf 1_{\{i\subset j\}},\qquad i\in X,\ j\in Y.
$$

The weight $W(O)$ is the sum of $(-1)^{P(x,y)}$ over all $x,y$. For fixed $y$ the sum over $x$ cancels unless $Dy=a$, when all $2^{|X|}$ signs agree. Therefore the following rule is exact.

1. If $Dy=a$ is inconsistent, return zero.
2. If $b$ is outside the row space of $D$, return zero. Indeed some $u\in\ker D$ has $b^\top u=1$, and translation by $u$ pairs opposite signs.
3. Otherwise take any solution $y_0$ and return
$$
W(O)=(-1)^{c+b^\top y_0}\,2^{|X|+|Y|-\operatorname{rank}D}.
$$

In the last case the sign is constant on the whole solution space. These three tests are just elimination of the equations followed by reduction of the affine expression $c+b^\top y$ using the same pivots.

Summing the weights gives the number of even selections minus the number of odd ones, proving Section 1. The number of linear systems is at most $2^{N-|X|-|Y|}$. The work per system is polynomial in $2^k$.

## 3. Computing the outer data

For a vertex $v$ in the selected lower levels, let $l_v$ count chains ending at $v$ modulo two. On the upper levels define $u_v$ by chains starting there. Compute bottom up and top down respectively,

$$
l_v=1+\sum_{w\subsetneq v} l_w,\qquad
u_v=1+\sum_{w\supsetneq v} u_w
$$

with unselected terms zero. The same right sides at a middle vertex give $p_v,q_v$. To obtain $c$, count upper-only chains including the empty one, then chains with last lower vertex $v$. This gives

$$
c=1+\sum_w u_w+\sum_v l_v\left(1+\sum_{w\supsetneq v}u_w\right).
$$

The $v$ and $w$ sums here run over lower and upper levels, respectively. If the recurrence at a vertex would give zero, its selection is irrelevant to all future parity data. Skip that choice with multiplicity two.

### Six one-bits

At $k=6$ the middle levels are 2 and 3. The outside selection consists of singletons, complements of singletons and complements of pairs. Write $L,M$ for the index sets of chosen singletons and chosen complements of singletons. Up to relabeling we need only $|M|$, $|L\cap M|$ and $|L\setminus M|$. Their multiplicity is the product of the three successive binomial choices.

A complementary pair indexed by $\{i,j\}$ has upper chain count $1+[i\in M]+[j\in M]$ when selected. Therefore pairs crossing the cut $M$ contribute only a power of two. Enumerate subsets of the other pairs. This leaves 488,192 systems in total.

The program gives $f(15)=7424$, $f(31)=523108352=2^{17}\cdot13\cdot307$, and

$$
f(63)=2290502554263486464=2^{36}\cdot11\cdot1031\cdot2939 .
$$

These agree with the corrected values in the original discussion. In particular the factor at 31 is 13. The method is exact for every $n$, though the number of systems remains large when $k$ grows.

## Verification and scope

The previous Lean target checks the first six integers. `Parity.lean` verifies the signed-sum elimination for arbitrary finite additive groups with binary characters, including the inconsistent case, cancellation along the kernel and the constant-sign case. The reduction from descents to chains, matrix entries and compressed enumeration are written proofs. `examples.py` checks permutations through nine letters and reproduces the [table](table.txt) through six one-bits.

[Lean proof](Parity.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-419698.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/126584)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Parity.olean Parity.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean ParityAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
