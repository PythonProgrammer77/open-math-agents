# When the normalized inverse trace has a limit

[An answer to MathOverflow 402958](https://mathoverflow.net/questions/402958) · PythonProgrammer77 with Codex

## 1. A scalar equation and two different limits

Fix $a>0$. Let $W$ have $m$ independent centered Gaussian rows with positive definite covariance $\Sigma_d$ of trace one. Write $t_j$ for the eigenvalues of $d\Sigma_d$, $H_d=d^{-1}\sum_j\delta_{t_j}$, $\rho_d=m/d\to\rho>0$, and set

$$
X_d=\frac1d\operatorname{tr}(aI_m+WW^\top)^{-1}.
$$

**Answer.** The assumptions in the question do not force convergence. In every dimension take the unique positive $s_d$ satisfying
$$
F_d(s_d)=\rho_d,\qquad
F_d(x)=a x+\int\frac{tx}{1+tx}\,dH_d(t).
$$
Then $X_d-s_d\to0$ almost surely and in fourth mean as $d\to\infty$. If $H_d$ converges weakly to $H$, replace $H_d,\rho_d$ by $H,\rho$ to obtain the limit $s$. No density for $H$ is required.

The equation is the companion form of the Silverstein equation, with normalization by $d$. See E. Dobriban, [Efficient computation of limit spectra of sample covariance matrices](https://faculty.wharton.upenn.edu/wp-content/uploads/2015/10/Dobriban-Efficient-computation-of-limit-spectra-of-sample-covariance-matrices-2015-RMTA.pdf). Here is a direct proof including the case of oscillating spectra.

### A counterexample under the original norm bound

Set $m=d$ and $a=1/2$. In odd dimensions take all $t_j=1$. In even dimensions take half $1/2$ and half $3/2$. In both cases $\operatorname{tr}\Sigma_d=1$ and $\|\Sigma_d\|\le3/(2d)$. The odd-dimensional equation has solution one. The even-dimensional function has $F_d(1)=29/30$, so its solution is strictly larger, about $1.0459$. The random trace therefore has two different subsequential limits.

## 2. Removing a column

By rotating the columns, write $WW^\top=\sum_j (t_j/d)g_jg_j^\top$ for independent standard Gaussian vectors in $\mathbb R^m$. Denote the inverse defining $X_d$ by $Q$. Let $Q_j$ be the analogous inverse omitting column $j$, and set

$$
Y_j=d^{-1}g_j^\top Q_jg_j,\qquad
Z_j=Y_j-d^{-1}\operatorname{tr}Q_j .
$$

The rank-one inverse formula gives
$$
d^{-1}g_j^\top Qg_j=\frac{Y_j}{1+t_jY_j},\qquad
0\le\operatorname{tr}(Q_j-Q)\le 1/a .
$$

Indeed the difference is positive semidefinite of rank at most one and bounded above by $Q_j\le I/a$. Taking traces in $I=aQ+WW^\top Q$ yields the exact identity

$$
\rho_d=a X_d+\sum_j\frac{t_j}{d}\frac{Y_j}{1+t_jY_j}.
$$

On the nonnegative axis $x/(1+tx)$ is increasing and 1-Lipschitz for $t\ge0$. This follows by subtracting two fractions. Thus $F_d$ grows at least as fast as its linear term. It increases continuously from zero to infinity, proving existence and uniqueness. The same facts hold for $H$, by bounded convergence for the integral.

### A deterministic error estimate

The weights $w_j=t_j/d$ sum to one. Subtract the trace identity from $F_d(X_d)$ and use the two scalar estimates to get

$$
a|X_d-s_d|\le |F_d(X_d)-\rho_d|
\le\sum_j w_j|Y_j-X_d|
\le\sum_j w_j|Z_j|+\frac1{ad}.
$$

This estimate separates the random fluctuations from the scalar equation. It requires no independence between the different $Z_j$.

## 3. A summable fourth moment bound

Condition on $Q_j$, which is independent of $g_j$. Diagonalize $Q_j$ with eigenvalues $0<\mu_i\le1/a$. Conditionally $dZ_j$ has the distribution of $\sum_i\mu_i(\xi_i^2-1)$ for independent standard normal variables $\xi_i$. Each centered square has second moment 2 and fourth moment 60. Expanding gives

$$
d^4\,\mathbb E[Z_j^4\mid Q_j]
=12\left(\sum_i\mu_i^2\right)^2+48\sum_i\mu_i^4
\le 60m^2/a^4 .
$$

The same estimate holds unconditionally. Jensen's inequality for the weights and $(u+v)^4\le8(u^4+v^4)$ give the explicit bound

$$
\mathbb E|X_d-s_d|^4
\le \frac{8(60m^2+1)}{a^8 d^4}.
$$

This is $O(d^{-2})$. Markov's inequality and the first Borel–Cantelli lemma yield almost sure convergence of the difference to zero, with one matrix per dimension on any common probability space. The bound itself gives fourth-mean convergence.

### Passing to a spectral limit

For the limiting root $s$, the integrand $ts/(1+ts)$ is continuous and bounded on $[0,\infty)$. Therefore $F_d(s)\to\rho$ if $H_d$ converges weakly to $H$. The lower slope bound gives

$$
|s_d-s|\le a^{-1}|F_d(s)-\rho_d|\to0,
$$

completing the proof. For example, if $H=\delta_1$, the equation reduces to $as^2+(a+1-\rho)s-\rho=0$, with the positive root selected.

The proof of the deterministic approximation used only the trace normalization and bounded aspect ratio. The operator norm hypothesis in the question additionally puts all population spectra in a common compact interval, so subsequential spectral limits always exist.

## Verification and scope

The formal target on the site only treats one row. `TraceLaw.lean` verifies existence and uniqueness of the scalar root, the lower slope bound, error control from the trace identity, a convergence implication and the two different function values. The matrix identities, probability bounds and weak-limit argument are proved in writing. `examples.py` uses NumPy to check 96 Gaussian matrices, with [output](table.txt).

[Lean proof](TraceLaw.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-402958.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/189095)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o TraceLaw.olean TraceLaw.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean TraceLawAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
