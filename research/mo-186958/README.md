# A determinant for one extra tableau box

[An answer to MathOverflow 186958](https://mathoverflow.net/questions/186958) · PythonProgrammer77 with Codex

## 1. Counting by the label in the added box

Let $\lambda=(\lambda_1,\ldots,\lambda_n)$ have $N$ boxes. Fix a row $r$ and append one box that must follow the final original box of that row. No column inequality is imposed on the new box. Write $A_m$ for the number of these tableaux with label $m+1$ in the new box.

Put $b_i=n-i$, $L_i=\lambda_i+b_i$ and $q=L_r$. Define the polynomial matrix
$$
M_{ij}(z)=\sum_{h=u_{ij}}^{L_i}
\frac{z^{h-b_j}}{(L_i-h)!\,(h-b_j)!},
\qquad
u_{ij}=\begin{cases}
\max(b_j,q)&i\le r,\\
b_j&i>r.
\end{cases}
$$

**Theorem.** For all partitions and rows the full distribution satisfies
$$
A_m=m!(N-m)!\,[z^m]\det M(z),\qquad 0\le m\le N .
$$

Summing gives the answer. For the staircase take $L_i=2(n-i)+1$. For example at $\lambda=(4,3,2,1)$ and $r=2$, labels $7,8,9,10,11$ have counts $40,154,336,552,768$. The total is $1850$.

### Cut at the extra label

The original boxes already filled when the new label is placed form a Young diagram $\mu\subseteq\lambda$ with $|\mu|=m$. The sole extra requirement is $\mu_r=\lambda_r$. The two sides of the cut can be filled independently using the labels before and after the new one. Thus, with $f$ counting standard tableaux of the indicated straight or skew shape,

$$
A_m=\sum_{\substack{\mu\subseteq\lambda,\ |\mu|=m\\\mu_r=\lambda_r}}
 f^\mu f^{\lambda/\mu}.
$$

The determinant evaluates all these sums together without listing subdiagrams.

## 2. Proof of the determinant

For a subdiagram put $h_i=\mu_i+b_i$. Use $1/j!=0$ for negative integers $j$. The skew tableau determinant gives

$$
\frac{f^\mu}{m!}=\det\left[\frac1{(h_i-b_j)!}\right],
\qquad
\frac{f^{\lambda/\mu}}{(N-m)!}=\det\left[\frac1{(L_i-h_j)!}\right].
$$

For completeness, tableaux correspond to paths incrementing a single coordinate at each step, keeping the shifted coordinates strictly decreasing. Multiply the determinant by the factorial of the path length. Expanding gives a signed sum of unrestricted multinomial path counts from permuted starting coordinates to the fixed terminal vector. At the first equality of two coordinates exchange their histories up to that time. This reverses sign and pairs all paths with a collision. Strictly decreasing terminal coordinates force any surviving path to have the original starting order. This proves both formulas.

### A restricted matrix product

Use intermediate indices $0\le h\le L_1$. The two matrices of the product have entries

$$
U_{ih}=\frac{\mathbf 1_{\{i>r\ \text{or}\ h\ge q\}}}{(L_i-h)!},
\qquad
V_{hj}=\frac{z^{h-b_j}}{(h-b_j)!}
$$

where $V_{hj}=0$ for $h<b_j$. Clearly $M=UV$. Expand by Cauchy–Binet with selected indices in decreasing order $h_1>\cdots>h_n$. Such indices satisfy $h_i\ge b_i$. A nonzero minor of $U$ requires $h_i\le L_i$, since otherwise its first $i$ columns are supported on fewer than $i$ rows. Thus the selected indices define a subdiagram.

Only the top $r$ rows can use $h\ge q$, and they can use nothing smaller. Hence a contributing choice must have exactly $r$ indices at least $q$. Equivalently $h_r=L_r$, which says $\mu_r=\lambda_r$.

## 3. Recovering the two tableau factors

For such a choice, the unrestricted minor $[1/(L_i-h_j)!]$ already has a zero block in rows $i>r$ and columns $j\le r$. Deleting its upper-right block leaves the determinant unchanged by block triangularity. This deletion implements exactly the restriction defining $U$.

Every nonzero term of the selected $V$ determinant has the common power

$$
\sum_i h_i-\sum_j b_j=|\mu|.
$$

After removing that power we recover the other factorial determinant. Multiplying the two minors and extracting the coefficient of $z^m$ proves the formula.

### Exact evaluation in polynomial time

Every nonzero product from the determinant of $M$ has degree at most $\sum_i L_i-\sum_i b_i=N$. Multiply row $i$ by $L_i!$ to make all entries integral. Indeed the scaled coefficients are

$$
\frac{L_i!}{(L_i-h)!(h-b_j)!}
=\binom{L_i}{h}\frac{h!}{(h-b_j)!}.
$$

Evaluate the scaled determinant at $0,1,\ldots,N$ and interpolate. Divide out the row factors after multiplying each coefficient by the two factorials in the theorem. This uses polynomially many arithmetic operations in $N$. The bit lengths are also polynomial by the factorial bound on the entries, the determinant expansion bound on all minors and ordinary finite-difference interpolation. The supplied program uses fraction-free elimination.

### A second expression for the total

The beta integral gives $\sum_m A_m=(N+1)!\int_0^1 (1-t)^N\det M(t/(1-t))\,dt$. The integrand extends polynomially to the endpoint. The coefficient method avoids any numerical quadrature.

For staircases of sizes $3,4,5$ the totals by row are

- $35,30,35$
- $2310,1850,1850,2310$
- $1153152,888832,833280,888832,1153152$

The symmetry follows from transposing the original staircase, which sends the distinguished box at the end of row $r$ to the end of row $n+1-r$.

## Verification and scope

The earlier formal target checks two values for an eleven-box example. `CutTableau.lean` proves the determinant expansion over injective assignments satisfying a cut for arbitrary finite index sets and commutative rings. It also checks the saturation condition. The tableau bijection, reflection argument, grouping into minors and coefficient extraction are written proofs. `examples.py` compares against independent recursion for all 537 partition and row choices through size ten. See [the computed tables](table.txt).

[Lean proof](CutTableau.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-186958.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/198787)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o CutTableau.olean CutTableau.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean CutTableauAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
