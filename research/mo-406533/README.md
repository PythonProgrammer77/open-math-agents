# A square torus with one pinned vertex

[An answer to MathOverflow 406533](https://mathoverflow.net/questions/406533) · PythonProgrammer77 with Codex

## 1. The eigenvalue and the two scales

Use the unscaled graph Laplacian $L=4I-A$ on the periodic $N\times N$ grid, $N\ge3$. Write $\lambda_N(s)$ for the smallest eigenvalue of $L+s e_a e_a^\top$ for $s>0$. Write $s=\infty$ for deletion of row and column $a$, giving a matrix of size $N^2-1$. In formulas use $1/\infty=0$.

**Theorem.** Uniformly for positive strengths, including deletion and strengths varying with $N$, the smallest eigenvalue satisfies

$$
\lambda_N(s)\sim\frac{1}{N^2(1/s+\log N/(2\pi))}.
$$

In particular the answer for the deleted vertex is $2\pi/(N^2\log N)$ to leading order. The logarithmic behavior suggested in the [original discussion](https://mathoverflow.net/a/406694) occurs on the scale of $N^2 L$. For weak pinning with $s\log N\to0$, the answer is asymptotic to $s/N^2$.

For exact computation, index all nonzero Fourier modes by $0\le j,k<N$, excluding $(0,0)$. Set

$$
d_{jk}=4N^2\big(\sin^2(\pi j/N)+\sin^2(\pi k/N)\big),\quad
\delta=\min d_{jk}.
$$

With $t=N^2\lambda_N(s)$ the answer is the unique root in $(0,\delta)$ of

$$
t\left(\frac1s+\sum_{(j,k)\ne(0,0)}\frac1{d_{jk}-t}\right)=1.
$$

Put $G_N=\sum 1/d_{jk}$ and $D=1/s+G_N$. The following finite estimate gives a useful approximation without root finding.

$$
0\le1-tD\le\frac{1}{12D^2}.
$$

In fact $G_N=(\log N)/(2\pi)+C+o(1)$ with $C\approx0.04876563317$. Section 3 gives an exact single sum for $G_N$ and evaluates the constant.

## 2. Isolating the lowest eigenvalue

The graph is connected. The energy is a sum of squared edge differences with either a penalty $s|u(a)|^2$ or the constraint $u(a)=0$. Thus both matrices are positive definite.

Each normalized Fourier eigenvector has squared modulus $1/N^2$ at $a$, and the eigenvalues are zero and $d_{jk}/N^2$. In the first gap $0<\lambda<\delta/N^2$, the diagonal resolvent is therefore

$$
R(\lambda)=[(L-\lambda I)^{-1}]_{aa}
=-\frac1t+\sum_{(j,k)\ne(0,0)}\frac1{d_{jk}-t},
\qquad t=N^2\lambda .
$$

The determinant lemma gives the perturbed characteristic determinant as $\det(L-\lambda I)(1+sR(\lambda))$. The principal minor after deletion is $\det(L-\lambda I)R(\lambda)$ by the cofactor formula. In either case one obtains the stated equation. Its left side is strictly increasing from zero to infinity. Its root must be the lowest eigenvalue after rescaling, since positivity rules out anything at or below zero and there is no earlier root in the gap. The roots increase to the deletion root as $s$ tends to infinity by continuity and strict monotonicity.

**Error bound.** There are at least four modes at $\delta$, so $D\ge4/\delta$ and $t\le1/D\le\delta/4$. Subtract the equation with denominators frozen at zero to get

$$
0\le1-tD=t^2\sum\frac{1}{d_{jk}(d_{jk}-t)}
\le\frac{4}{3D^2}\sum\frac1{d_{jk}^2}.
$$

Use signed representatives of the residues with absolute values at most $N/2$, choosing one at a tie. On the shell $\max(|j|,|k|)=r$ there are at most $8r$ points. The bound $\sin u\ge2u/\pi$ for $0\le u\le\pi/2$ gives $d_{jk}\ge16r^2$, whence

$$
\sum d_{jk}^{-2}\le\frac1{32}\sum_{r\ge1}r^{-3}<\frac1{16}.
$$

This proves the finite estimate. Since $D\ge G_N$, its relative error tends to zero uniformly once the estimate on $G_N$ is established.

## 3. Evaluating the Green sum

Write $u_j=\sin(\pi j/N)$ and $\alpha_j=\operatorname{arsinh}(u_j)$. The exact one-dimensional formula is

$$
G_N=\frac{1-N^{-2}}{12}+
\frac1{4N}\sum_{j=1}^{N-1}\frac{\coth(N\alpha_j)}{u_j\sqrt{1+u_j^2}} .
$$

Indeed, averaging the absolutely convergent series $1+2\sum_{l\ge1}e^{-2l\alpha}\cos(l\theta)=\sinh(2\alpha)/(\cosh(2\alpha)-\cos\theta)$ over $\theta=2\pi k/N$ retains just multiples of $N$. For $\alpha>0$ this gives

$$
\sum_{k=0}^{N-1}\frac1{\sinh^2\alpha+\sin^2(\pi k/N)}
=\frac{N\coth(N\alpha)}{\sinh\alpha\cosh\alpha}.
$$

For the row $j=0$, subtract the $k=0$ term and take $\alpha\downarrow0$. The Taylor expansions give $(N^2-1)/3$. Dividing by $4N^2$ proves the formula.

Split $\coth y=1+2/(e^{2y}-1)$. In the first part subtract $1/(\pi x)+1/(\pi(1-x))$ from $f(x)=1/(\sin(\pi x)\sqrt{1+\sin^2(\pi x)})$. The remainder extends continuously to both endpoints, with integral $(2/\pi)\log(\sqrt2/\pi)$. This follows by using the primitive $-\operatorname{arsinh}(\cot(\pi x)/\sqrt2)/\pi$ for $f$ and taking symmetric cutoffs. The subtracted terms contribute the harmonic sum $H_{N-1}/(2\pi)$.

For the second part pair $j$ and $N-j$. For $j\le N/2$ we have $u_j\ge2j/N$ and $\alpha_j\ge u_j/2$. Hence paired contributions are bounded by $1/(2j(e^{2j}-1))$, also a bound for any unpaired midpoint. For fixed $j$ their limit is $1/(\pi j(e^{2\pi j}-1))$. Dominated convergence gives, with Euler's constant $\gamma$,

$$
C=\frac1{12}+\frac{\gamma+\log(\sqrt2/\pi)}{2\pi}
+\sum_{j\ge1}\frac1{\pi j(e^{2\pi j}-1)}.
$$

---

**Related work.** See D. C. Torney, [Eigenmodes of a random walk on a 2-D lattice torus with one trap](https://digital.library.unt.edu/ark:/67531/metadc1058964/), and A. Boysal, F. Ecevit and C. Y. Yıldırım, [Asymptotic evaluation of a lattice sum associated with the Laplacian matrix](https://arxiv.org/abs/2009.05364). The normalization here is for the unscaled combinatorial Laplacian.

## Verification and scope

The source has one heuristic response. The flagged statement supplies a rank-one determinant identity for finite pinning. This answer treats the lowest eigenvalue after deletion as well as finite pinning with arbitrary dependence on $N$.

Lean checks existence and uniqueness of the scalar root, the relative error bound in terms of the inverse-square moment and convergence from that bound as $D$ grows. The identification with the matrix spectrum, the shell estimate and evaluation of $G_N$ are proved in the note. The Python program compares the root to direct diagonalization for 70 matrices and tests the one-dimensional formula against the two-dimensional sum. The direct checks require NumPy.

[Lean proof](Ground.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-406533.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/201251)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Ground.olean Ground.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean GroundAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
