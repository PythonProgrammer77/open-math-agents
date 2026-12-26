# Concavity of a coupled radical system

[An answer to MathOverflow 249566](https://mathoverflow.net/questions/249566) · PythonProgrammer77 with Codex

## 1. A criterion for all dimensions

Put $B=A^\top\ge0$, so the equations are $f_i^2=x_i^2(Bf)_i$. Work on $x>0$. Every row of $B$ must be nonzero to have a strictly positive solution. Assume this throughout.

**Theorem.** For each $j$, log-concavity and quasiconcavity of $f_j$ are equivalent. The test below characterizes both. In dimension two it reduces to one scalar inequality, with a diagonal exception. With zero diagonal, all components pass through dimension three. Failure is possible from dimension four onward.

For fixed $B,j$, look for positive vectors $x,y,u,v,w$ and $0<\lambda<1$. Set $z=\lambda x+(1-\lambda)y$. Ask whether the following polynomial inequalities are feasible, using coordinatewise products and squares.

$$
u^2\le x^2 Bu,\quad v^2\le y^2 Bv,\quad
w^2\ge z^2 Bw,\quad w_j<\min(u_j,v_j).
$$

**Pass exactly when infeasible.** This is a test on the entries of $B$ alone. It uses neither an evaluation of the unknown solution function nor derivatives. It is decidable by real quantifier elimination for rational or real algebraic inputs. Section 2 gives a smaller matrix test.

**Proof.** In logarithmic coordinates the map $s\mapsto\log x+\tfrac12\log(B e^s)$ is a contraction of constant $1/2$ in the sup norm. Indeed a change of at most $t$ in each coordinate changes every positive weighted sum by factors between $e^{-t}$ and $e^t$. This proves existence and uniqueness of $f>0$. The positive square-root iteration is order preserving and converges to $f$. Iterating from the trial vectors gives $u\le f(x)$, $v\le f(y)$ and $w\ge f(z)$. Conversely any failure of quasiconcavity supplies the three trial vectors by taking the exact solutions.

Uniqueness gives $f(tx)=t^2 f(x)$ for $t>0$. Put $g=\sqrt{f_j}$. Quasiconcavity makes $\{g\ge1\}$ convex. Combining $x/g(x)$ and $y/g(y)$ with weights proportional to $g(x),g(y)$ gives $g(x+y)\ge g(x)+g(y)$. Thus $g$ is concave by homogeneity. Then $\log f_j=2\log g$ is concave. Log-concavity implies quasiconcavity directly.

## 2. A test by positive semidefinite matrices

Let $s$ vary over all positive vectors, with no equation imposed on it. Define

$$
P_{ik}=\frac{B_{ik}s_k}{(Bs)_i},\qquad
R=(I-P/2)^{-1},\qquad \mu_i=R_{ji}.
$$

Here $P$ is row-stochastic, so $R$ exists by the geometric series and $\mu_j\ge1$. For each $s$ and each vector $h$ with $h_j=0$, put $m=Ph$. The exact condition is

$$
Q_j(h)=\sum_i\mu_i(3m_i^2-4h_i m_i)\ \ge\ 0.
$$

Equivalently, with $D=\operatorname{diag}(\mu)$, delete row and column $j$ from the symmetric matrix

$$
3P^\top DP-2(DP+P^\top D)
$$

and require the remaining matrix to be positive semidefinite for every $s>0$. This is a rational test with just $n-1$ independent positive parameters since one may set $s_j=1$. It also works for arbitrary zero patterns.

**Derivation.** Invert the equations. The map $X_i(s)=s_i/\sqrt{(Bs)_i}$ is the inverse of $f$ by existence and uniqueness. Along the straight path $s_i(t)=s_i(1+th_i)$, direct differentiation at zero gives

$$
X_i'/X_i=h_i-m_i/2,\qquad
X_i''/X_i=-h_i m_i+3m_i^2/4.
$$

In particular its derivative is invertible, so $f$ is smooth. Now take the straight input path $x(t)=X(s)+t X'(0)$ and let $F(t)=f(x(t))$. The first derivatives satisfy $F_i'(0)=s_i h_i$. The second derivative of $X(F(t))$ vanishes. With $k_i=F_i''(0)/s_i$ this yields

$$
(I-P/2)k=h m-\tfrac34 m^2,\qquad k_j=-Q_j(h)/4.
$$

For $h_j=0$, the second derivative of $\sqrt{F_j(t)}$ has the sign of $k_j$. These directions suffice. The Hessian of $g=\sqrt{f_j}$ annihilates the radial vector by degree-one homogeneity, and that vector corresponds to $h_i=2$ for every $i$. Subtracting a radial component arranges $h_j=0$ without changing the Hessian quadratic form. This proves necessity and sufficiency.

## 3. The sharp two-dimensional threshold

Write $B=\left(\begin{smallmatrix}d&e\\c&b\end{smallmatrix}\right)$. Both components have the desired property precisely when

$$
B\text{ is diagonal}\qquad\text{or}\qquad 2db\le3ec.
$$

For component one write $P=\left(\begin{smallmatrix}p&1-p\\q&1-q\end{smallmatrix}\right)$. From $\mu(I-P/2)=(1,0)$ we have $\mu_2/\mu_1=(1-p)/(1+q)$. Take $h=(0,1)$. If $e=0$ this component always passes. Otherwise dividing the test by $\mu_1(1-p)>0$ gives

$$
(1-q)(1+3q)\le 3(1-p)(1+q).
$$

Suppose $c,b>0$. As $s_1/s_2$ varies, $q$ runs through $(0,1)$. Put $\rho=db/(ec)$. Substitution gives $(1-q)/(1-p)=1+(\rho-1)q$. The condition becomes

$$
(\rho-1)q(1+3q)\le2\qquad (0<q<1).
$$

This holds exactly when $\rho\le3/2$, by taking $q$ up to one. If $b=0$, then $q=1$ and the test holds automatically. If $c=0$, then $q=0$ and $1\le3(1-p)$ holds uniformly precisely for $d=0$. Interchange indices for the other component to get the stated criterion.

## 4. Zero diagonal in dimension three

By permutation symmetry it suffices to take $j=1$. Write

$$
P=\begin{pmatrix}0&a&1-a\\1-u&0&u\\1-v&v&0\end{pmatrix},
\qquad 0\le a,u,v\le1.
$$

Set $D_0=4-uv$, $r=2a+(1-a)v$, $s'=2(1-a)+au$. The second and third entries of $\mu(I-P/2)=(1,0,0)$ give $\mu_2/\mu_1=r/D_0,\ \mu_3/\mu_1=s'/D_0$. The quadratic form $D_0 Q_1/\mu_1$ in $(h_2,h_3)$ has matrix $\left(\begin{smallmatrix}X&Z\\Z&Y\end{smallmatrix}\right)$ with

$$
X=3(a^2 D_0+s'v^2),\qquad Y=3((1-a)^2 D_0+ru^2),
$$

$$
Z=3a(1-a)D_0-2(ru+s'v).
$$

Both diagonal entries are nonnegative. We give a short certificate for the determinant on the whole unit cube.

## 5. A polynomial certificate and the first failure

Let $E(t)$ be the column with entries $t^i(1-t)^{3-i}$ for $0\le i\le3$, in increasing order. Put $C_i(u,v)=E(u)^\top M_i E(v)$, where

$$
M_0=\begin{pmatrix}
0&0&56&56\\0&0&152&134\\0&0&132&114\\0&0&36&36
\end{pmatrix},\qquad
M_1=\begin{pmatrix}
0&96&176&80\\0&304&540&236\\0&304&532&237\\0&96&168&90
\end{pmatrix}.
$$

Expanding the two sides gives the identity

$$
XY-Z^2=E(a)^\top
\begin{pmatrix}C_0(u,v)\\C_1(u,v)\\C_1(v,u)\\C_0(v,u)\end{pmatrix}.
$$

Every term on the right is nonnegative. This completes dimension three, including all boundary cases.

**Dimension four.** Take $(Bf)_i$ in order to be $f_2+f_3,f_1,f_4,f_3$. This is a zero-diagonal matrix. For $x=(c,4,t,t)$ with $c=1/\sqrt{4+t^2}$ the solution is $(1,4,t^2,t^2)$. Use the two endpoints

$$
(c,t)=(12/25,7/12),\qquad (c,t)=(15/34,16/15).
$$

At their midpoint $c=783/1700,\ t=33/40$, the vector $w=(999/1000,4,t^2,t^2)$ is an upper solution. Indeed $c^2(4+t^2)=4591423521/4624000000<(999/1000)^2$ and the remaining three inequalities follow immediately. Thus $f_1$ dips below one between equal endpoint values. Extra equations depending only on the first component extend the example to every larger dimension.

**Formal verification.** Lean checks the general polynomial criterion for quasiconcavity given a positive solution function, the scalar threshold inequality, the nonnegative determinant certificate and the rational failure witness. The contraction proof, equivalence with log-concavity, differential calculation and matrix reductions are given here in prose.

## Reproducing the verification

[Four-page PDF](solution.pdf) · [Lean source](Radicals.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/196295)

The [old target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-249566.lean) formalizes fedja's counterexample from the comments. The criterion here applies to any dimension and any component on the strictly positive domain of the original system. The separate optimization problem in the motivation involves a sum of components. Componentwise log-concavity alone gives no conclusion about that sum.

`Radicals.test` permits weights zero and one as well. Neither can give a strict failure, by `Radicals.compare`. The formalization uses $A$ in the source convention. The displayed matrices in the proof use $B=A^\top$. The scalar variable `b` in `Radicals.threshold` denotes the transition probability $q$ of Section 3.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Radicals.olean Radicals.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean RadicalsAudit.lean'
```
