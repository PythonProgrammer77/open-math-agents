# A ball cut by a receding corner

[An answer to MathOverflow 451503](https://mathoverflow.net/questions/451503) · PythonProgrammer77 with Codex

## 1. The volume including its constant

Fix $0<c<1$. Let $V_n$ denote the volume of the intersection of the Euclidean unit ball with $[c/\sqrt n,1]^n$. For $s>0$ define

$$
Z(s)=\int_c^\infty e^{-sx^2}\,dx,\qquad
f_s(x)=e^{-sx^2}\mathbf 1_{\{x\ge c\}}/Z(s).
$$

Choose the unique $\lambda>0$ such that $X$ with density $f_\lambda$ has $\mathbb E X^2=1$. Put $v=\operatorname{Var}(X^2)$ and $B=e^\lambda Z(\lambda)$.

**Theorem.** For fixed $c$ the asymptotic equivalent is
$$
V_n\sim \frac{(B/\sqrt n)^n}{\lambda\sqrt{2\pi v n}}.
$$

This identifies the multiplicative constant left open in the Gaussian-tail estimate in the original discussion. Indeed with $t=\sqrt{2s}$ and $\overline\Phi$ the standard normal upper tail, $e^s Z(s)=\sqrt{2\pi}\,e^{t^2/2}\overline\Phi(ct)/t$. The minimizing $s$ is exactly $\lambda$.

### Why the parameter is well defined

Differentiating under the integral, the derivative of $\log(e^s Z(s))$ is $1-\mathbb E_s X^2$ and its second derivative is $\operatorname{Var}_s(X^2)>0$. Differentiation is justified on compact positive $s$ intervals by Gaussian domination. The objective tends to infinity at zero by monotone convergence. At infinity it also tends to infinity, by integrating on any fixed interval inside $(c,1)$. Hence the minimizer exists and is unique.

To compute moments put $m_j=\mathbb E X^{2j}$. Integration by parts gives $m_0=1$ and

$$
2\lambda m_j=(2j-1)m_{j-1}+c^{2j-1}e^{-\lambda c^2}/Z(\lambda).
$$

Solve $m_1=1$ and take $v=m_2-1$.

## 2. Exact integral and limiting constant

Scale each coordinate by $\sqrt n$. The upper coordinate limits are automatic inside the ball of radius $\sqrt n$. Put $Y=X^2-1$, write $S_n$ for a sum of $n$ independent copies and let $\phi(t)=\mathbb E e^{itY}$. The change of density gives exactly

$$
V_n=(B/\sqrt n)^n \mathbb E[e^{\lambda S_n}\mathbf 1_{\{S_n\le0\}}].
$$

The density of $Y$ is proportional to $e^{-\lambda(y+1)}/\sqrt{y+1}$ for $y\ge c^2-1$ and zero elsewhere. Since $c>0$, it has bounded variation, so integration by parts yields $\phi(t)=O(1/|t|)$ at infinity. For $n\ge2$, Fourier inversion of the density followed by integration on the negative half-line gives

$$
\frac{V_n}{(B/\sqrt n)^n}
=\frac{1}{2\pi\sqrt n}\int_{\mathbb R}
\frac{\phi(u/\sqrt n)^n}{\lambda-iu/\sqrt n}\,du.
$$

Fubini applies since $\phi^n$ is integrable and the exponential weight is integrable on that half-line. The integral is real by symmetry.

### A bound for the whole integral

For some $0<b\le1$, $|\phi(t)|^2(1+bt^2)\le1$ everywhere. Near zero this follows from $|\phi(t)|^2=1-vt^2+o(t^2)$. On compact sets away from zero use $|\phi(t)|<1$, since $Y$ has a density positive on an interval. At infinity use the decay above.

Bernoulli's inequality with $\lfloor n/2\rfloor\ge n/3$ now bounds the numerator in absolute value by $(1+bu^2/3)^{-1}$. The denominator has modulus at least $\lambda$. Since $\mathbb E Y=0$ and $\mathbb E Y^2=v$, the numerator converges to $e^{-vu^2/2}$. Dominated convergence and the Gaussian integral give the equivalent in Section 1.

## 3. The first relative correction

Write $\kappa_3=\mathbb E Y^3$ and $\kappa_4=\mathbb E Y^4-3v^2$. The ratio of $V_n$ to the displayed equivalent is

$$
1+\frac{C}{n}+O_c(n^{-2}),\qquad
C=-\frac1{\lambda^2 v}+\frac{\kappa_3}{2\lambda v^2}
+\frac{\kappa_4}{8v^2}-\frac{5\kappa_3^2}{24v^3}.
$$

To see this, expand the integrand in Section 2 for $|u|\le n^{1/16}$. The logarithm is analytic near zero by the exponential tail. We have

$$
n\log\phi(u/\sqrt n)=-vu^2/2
-\frac{i\kappa_3u^3}{6\sqrt n}
+\frac{\kappa_4u^4}{24n}
+\frac{i\kappa_5 u^5}{120 n^{3/2}}
+O_c(u^6/n^2),
$$

where $\kappa_5$ is the fifth cumulant. Exponentiate and expand the denominator by the geometric series. After factoring out $e^{-vu^2/2}/\lambda$, the terms in $n^{-1/2}$ and $n^{-3/2}$ are imaginary and odd. The coefficient of $1/n$ is

$$
-\frac{u^2}{\lambda^2}+\frac{\kappa_3u^4}{6\lambda}
+\frac{\kappa_4u^4}{24}-\frac{\kappa_3^2u^6}{72}.
$$

The Taylor remainder after the cubic order in $n^{-1/2}$ is bounded by $O_c((1+|u|^{12})/n^2)$ after the same factorization, since $|u|^3/\sqrt n$ is uniformly small there. Outside this interval up to $|u|\le\epsilon\sqrt n$, the original numerator is bounded by $e^{-vu^2/4}$ for sufficiently small fixed $\epsilon$. Farther out, its integral is at most $\sqrt n\,r^{n-2}\int|\phi|^2$ with $r=\sup_{|t|\ge\epsilon}|\phi(t)|<1$. Thus one can integrate the expansion over the full line with the claimed error. The Gaussian moments of orders two, four and six are $1/v,3/v^2,15/v^3$, giving $C$.

At $c=1/2$ the correction is about $-0.171709$. Numerical integration at $n=1024$ gives $-0.171676$ for $n(\text{ratio}-1)$.

## Verification and scope

The earlier formal target only minimizes the squared norm on the coordinate box. `Saddle.lean` proves the uniform integrable bound and the rescaled integral limit from the stated characteristic-function inequality, continuity and pointwise limit. Sections 1 and 2 establish those hypotheses and the volume transformation in writing. Section 3 is a written proof of the relative correction. `examples.py` uses SciPy for numerical checks at five cutoffs and four sizes each. See [the output](table.txt).

[Lean proof](Saddle.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-451503.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/190510)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Saddle.olean Saddle.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean SaddleAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
