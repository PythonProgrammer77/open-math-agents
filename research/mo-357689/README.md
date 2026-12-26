# Minimum degree for scattered partial derivatives

[An answer to MathOverflow 357689](https://mathoverflow.net/questions/357689) · PythonProgrammer77 with Codex

## 1. What determines the minimum?

Write $L_iP=\partial^{\alpha_i}P(p_i)$, using ordinary derivatives and distinct pairs $(\alpha_i,p_i)$. We seek the least total degree allowing **every** vector of data.

**Answer.** The orders alone do not determine this minimum. Even over the rationals, prescribe $P(-1),P(1),P'(t)$. At $t=2$ the answer is 2. At $t=0$ it is 3. All three sites are distinct in each example.

Indeed, start with the line through the two values. Adding a multiple of $X^2-1$ changes the derivative at 2 arbitrarily. A linear polynomial cannot fit arbitrary triples. At zero every quadratic satisfies $2P'(0)=P(1)-P(-1)$, and adding a multiple of $X^3-X$ allows an arbitrary derivative there without changing the endpoint values.

### Existence over any field

In positive characteristic $p$, if some coordinate of some $\alpha_i$ is at least $p$, that entire functional vanishes. Arbitrary interpolation is then impossible. Otherwise, including in characteristic zero, every $\alpha_i!=\prod_j\alpha_{ij}!$ is a unit. At a single point the least degree is exactly $\max_i|\alpha_i|$ by using translated monomials, even if the orders have gaps. Empty data have minimum zero.

For each distinct site $a$ put $h_a=1+\max_{p_i=a}|\alpha_i|$. For nonempty data a sufficient degree is

$$
B=\sum_a h_a-1.
$$

For each $b\ne a$, choose an affine form vanishing at $b$ and equal to one at $a$, using a coordinate where they differ. Multiply their $h_b$-th powers to get $Q_a$. In coordinates centered at $a$, take $R_a$ to be the truncation below degree $h_a$ of

$$
Q_a^{-1}\sum_{p_i=a}\frac{v_i}{\alpha_i!}(X-a)^{\alpha_i}.
$$

The local inverse exists since the constant term is one. Then $Q_a R_a$ has degree at most $B$, gives the requested derivatives there and vanishes to the required orders elsewhere. Sum over $a$.

## 2. The exact degree from finite polynomials

Assume interpolation is possible. We give a formula and a terminating construction using ordinary generating functions. Define

$$
D_i(z)=\prod_j(1-p_{ij}z_j)^{\alpha_{ij}+1},\qquad
G_i(z)=\alpha_i!\,z^{\alpha_i}\prod_{\ell\ne i}D_\ell(z).
$$

For a nonzero polynomial or series let $\nu$ be its least total degree with nonzero coefficient. For nonempty data the answer is

$$
d_*=\max_{\lambda\in K^m\setminus\{0\}}
\nu\left(\sum_i\lambda_i G_i\right).
$$

Indeed the binomial expansion, valid also after reduction modulo a prime, gives

$$
\sum_\beta L_i(X^\beta)z^\beta
=\frac{\alpha_i!\, z^{\alpha_i}}{D_i(z)}.
$$

A linear combination of the $L_i$ kills all monomials up to degree $d$ exactly when its series has no terms through $d$. Multiplying by $\prod_i D_i$, a unit with constant term one, preserves this property. By Section 1 the $L_i$ are independent, so no nontrivial combination of the $G_i$ vanishes. Failure of interpolation in degree $d$ is equivalent to the existence of a nonzero functional on the data space annihilating the image. This proves the formula.

### Computing the maximum and a polynomial

Order monomials by degree, breaking ties lexicographically. Among active rows $G_i$ take the first monomial occurring anywhere, select one row containing it, and clear that coefficient from all other active rows. Set aside the selected row and repeat. The $m$ pivot monomials have strictly increasing positions. The earliest pivot used in any nonzero combination survives. Hence the **last pivot degree** is exactly $d_*$.

Record the row operations including swaps as $E$. At each pivot the corresponding transformed series has the same first term as its transformed polynomial. The matrix of the original $L_i$ on the pivot monomials therefore becomes upper triangular with nonzero diagonal after applying $E$. Back substitution with right side $Ev$ constructs an interpolant using these monomials alone.

## 3. If the degree must work for every placement

One can instead ask for the smallest degree guaranteed by the orders, the field and the number of variables, uniformly over all allowed placements. Here is a finite system of polynomial equations defining that answer without specifying points. Assume a placement exists and all the factorials are units.

For each $0\le d<U=\sum_i(1+|\alpha_i|)-1$, take the coordinates of the $p_i$ and the weights $\lambda_i$ as indeterminates. Impose

$$
[z^\beta]\sum_i\lambda_i G_i=0\qquad (|\beta|\le d).
$$

Add auxiliary variables with $\sum_i r_i\lambda_i=1$. For every pair $i<k$ with equal multi-indices require

$$
\sum_j s_{ikj}(p_{ij}-p_{kj})=1
$$

using fresh variables for that pair. These extra equations enforce exactly the nonzero weight vector and distinct-pair conditions over $K$.

A $K$-solution witnesses a placement where degree $d$ fails, by Section 2. Conversely every such failure gives a solution. Section 1 shows $U$ always works. The minimum uniform degree is therefore **one plus the largest feasible index**, with largest index $-1$ if none succeeds. The empty list has degree zero.

This is an exact finite characterization over arbitrary fields. For finite fields it gives a decision procedure by enumeration. Over algebraically closed fields with effective arithmetic one can test whether each ideal contains one by a Gröbner basis, using the weak Nullstellensatz. Over a general field the feasibility step is a rational point question. The fixed-placement construction of Section 2 needs only field operations and zero tests.

### Context

Elimination by degree for multivariate interpolation is classical. See C. de Boor, [Gauss elimination by segments and multivariate polynomial interpolation](https://ftp.cs.wisc.edu/Approx/polintelim.pdf). The ordinary generating functions above keep all coefficients meaningful in positive characteristic. In particular, no division by the factorials of the test monomials is needed.

## Verification and scope

The previous statement tests the rank at a supplied degree. `Pivots.lean` formalizes both exact rational minima and the exact-degree theorem for a family of columns with the triangular pivot and vanishing conditions from Section 2. The generating functions, existence bound and uniform interpretation are proved in writing. `examples.py` constructs rational interpolants and checks the result against an independent scan of monomials in 1,048 configurations.

[Lean proof](Pivots.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-357689.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/201231)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Pivots.olean Pivots.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean PivotsAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
