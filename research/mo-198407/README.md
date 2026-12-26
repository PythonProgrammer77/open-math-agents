# When does a binary matrix split into two parts of equal rank?

[Original question by Turbo](https://mathoverflow.net/questions/198407) · [Left to Solve](https://lefttosolve.com/p/mo-198407) · [Lean proof](Balanced.lean) · [Find a split](examples.py)

Let $M$ be an $n\times n$ binary matrix of real rank $r$. Color each 1 red or blue. Write $Q$ for the red matrix and $M-Q$ for the blue matrix. The set $\mathscr D[M]$ consists of the red matrices for which the two ranks coincide. All rank tests here can also be done exactly over the rationals.

## Answer

**The only matrices with no solution are partial permutation matrices with an odd number of ones.** A partial permutation matrix has at most one 1 in each row and each column. For every other matrix,

$$
\left\lceil\frac r2\right\rceil
\le \min_{Q\in\mathscr D[M]} \operatorname{rank} Q
\le \min\left(r,\left\lceil\frac n2\right\rceil\right).
$$

The maximum in the question is therefore bounded above by the right side for every even $r$ with $0\le r\le n$. For **every odd** $r\le n$, the padded identity $\operatorname{diag}(I_r,0)$ makes the inner minimum undefined, or $+\infty$ under that convention. This example also appears in the [review discussion](https://github.com/lefttosolve2/open-math-agents/issues/163956). Restricting the maximum to feasible matrices gives the displayed upper bound for both parities whenever that family is nonempty. The bounds agree at full rank. For example, use $I_n$ for even $n$ and $I_n+E_{12}$ for odd $n\ge3$. The single rank-one matrix of order one is infeasible.

There is a polynomial procedure to find one such split. To generate **all** of $\mathscr D[M]$, scan rows in a fixed order, starting with two zero subspaces. At each row branch over all subsets of its 1s. Adjoin the chosen indicator to the red span and the remaining indicator to the blue span. Increment a color's counter exactly when its span grows. Accept paths ending with equal counters. Inductively the counters are the dimensions of the accumulated spans, and each coloring occurs on exactly one path. One may discard a branch if the counter gap exceeds the number of remaining rows, or merge identical pairs of spans while retaining the labeled paths. This enumeration can be exponential.

## Proof of the obstruction and bounds

For a partial permutation matrix each color has rank equal to its number of ones. This proves the obstruction. Rank subadditivity gives $r\le2\operatorname{rank}Q$ for every balanced split.

Call a split **good** if the two ranks are equal and satisfy the proposed upper bound. Assume there is no good split. We will deduce the obstruction.

**A pivotal row.** Any tie obtained by coloring whole rows is good, since both ranks are at most $r$ and their sum is at most $n$. Start with all rows blue and transfer one row at a time to red. The rank difference starts at $-r$ and ends at $r$, with $r>0$ since the zero matrix admits a tie. At its sign change it must jump from $-1$ to $1$, since each rank changes by at most one. Removing the crossing row $v$ leaves two sets of rows $S,T$ with spans $A,B$ of the same dimension $d$, with $v$ outside each span. We call any such configuration a pivot. In every pivot,

$$
d+1\le r,\qquad 2d+1\le n.
$$

Thus a tie at either $d$ or $d+1$ suffices.

**Every pivotal row is a unit vector.** No coordinate vector $e_j$ can belong to both $A$ and $B$. Otherwise give one color $T$ and all entries in column $j$ of the other rows. This color still spans $B$. The other color spans the projection of $A+\mathbb Rv$ that zeros coordinate $j$. Its dimension falls from $d+1$ to $d$ since the kernel on this subspace is exactly $\mathbb Re_j$.

For any $j$ in the support of $v$, suppose $e_j\in A$. Then $e_j\notin B$ and $v-e_j\notin A$. Giving $v-e_j$ to $S$ and $e_j$ to $T$ makes both ranks $d+1$. Hence $e_j\notin A$. Now giving $e_j$ to $S$ and $v-e_j$ to $T$ forces $v-e_j\in B$ to avoid another tie. Summing over the support gives

$$
(|\operatorname{supp}v|-1)v\in B.
$$

Since $v\notin B$, its support has size one. This argument applies to every pivot.

**The two spans are coordinate subspaces.** Choose a basis $C$ from $S$. Transfer the rows in $S\setminus C$ one at a time to $T$, keeping $v$ on the side of $C$. If a transferred row were outside $B$, the first such transfer would give equal ranks $d+1$. Thus every transferred row is in $A\cap B$, and the spans left after removing $v$ are still $A,B$.

Take $w\in C$. Replacing it by $v$ gives a set of rank $d$. If $w\in B$, moving $w$ to the opposite side would give a tie at $d$. Otherwise $w$ is itself pivotal for the two sets $(C\setminus\{w\})\cup\{v\}$ and the enlarged $T$. Indeed $w$ is independent of the first set by independence of $C\cup\{v\}$, and is outside $B$. Thus $w$ is a unit vector. This proves that $A$ is a coordinate subspace. Starting again with the original pivot and interchanging sides proves the same for $B$.

The coordinate subspaces share no coordinate vector, hence $A\cap B=0$. All transferred rows on either side are zero. The two bases consist of distinct coordinate vectors, and $v$ is another coordinate vector outside both. Consequently $M$ is a partial permutation matrix with $2d+1$ ones. This proves the theorem.

## Constructing a witness and checking the proof

[examples.py](examples.py) implements the proof. After the initial sweep it tries each column transfer and each split of the pivotal row into a singleton and its complement in both orders. It then tries the basis transfers and, for each basis row on each side, the exchange and its pivot tests. A column transfer can increase the smaller rank by at most one, so every tie it returns also meets the bound. There are $O(n^2)$ candidate colorings and each rank test is polynomial. In Python, `split(M)` returns one suitable $Q$ or `None` if none exists.

[Balanced.lean](Balanced.lean) proves the obstruction equivalence and the existence bound in `RankSplit.solution`, the universal lower bound in `RankSplit.lower` and the scan criterion in `RankSplit.scan`. The Python implementation and its runtime analysis are separate from the Lean proof. The [earlier formal target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-198407.lean) restates equal rank via isomorphic ranges and treats identity matrices. It omits the general bound.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Balanced.olean Balanced.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean BalancedAudit.lean'
python3 examples.py
python3 exhaustive.py
```

The [axiom audit](audit.txt) lists only the three standard Lean axioms for the main results. The first Python test checks the constructive procedure on every binary matrix of orders one through four. The [second test](exhaustive.py) independently searches submasks for the optimum, stopping early upon attaining the lower bound. Both checks cover 66,066 matrices, including 132 infeasible cases.

[API status at checking](status.json) · Prepared with Codex for PythonProgrammer77.
