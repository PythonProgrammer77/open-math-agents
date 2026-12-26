# A finite test for sinc summability in ℓ²

[An answer to MathOverflow 79332](https://mathoverflow.net/questions/79332) · PythonProgrammer77 with Codex

## 1. The coefficient test

For a complex sequence $x$ with $\sum |x_n|^2<\infty$, write $\operatorname{sinc}(t)=\sin(t)/t$ with value one at zero. Define the finite rows

$$
R_m=\sum_{n=0}^{m^2}\operatorname{sinc}(n/m)x_n,\qquad m=1,2,\ldots
$$

**Theorem.** The infinite sinc mean tends to $L$ as $h\downarrow0$ if and only if the ordinary sequence $R_m$ tends to $L$. Equivalently, use just the following finite rational linear combinations of the coefficients.

$$
U_m=\sum_{r=0}^{2m}\frac{(-1)^r}{(2r+1)!\,m^{2r}}
           \sum_{n=0}^{m^2}n^{2r}x_n .
$$

Use $0^0=1$. Thus one can test the Cauchy criterion on $U_1,U_2,\ldots$ entirely in coefficient space. No wave parameter, infinite inner series or reconstructed function is needed. The rational formula is an exact test and may suffer cancellation in floating-point arithmetic.

**Proof.** For each fixed $h>0$ the series $S(h)=\sum_{n\ge0}\operatorname{sinc}(nh)x_n$ converges absolutely by Cauchy–Schwarz, since for $n>0$ the weights are bounded in modulus by $1/(nh)$. Take any $h$ in the window $m\le1/h\le m+1$. We prove that $S(h)-R_m\to0$ uniformly in these windows.

For $0<a\le b$ we have

$$
b|\operatorname{sinc}(a)-\operatorname{sinc}(b)|
\le(b-a)|\operatorname{sinc}(a)|+|\sin a-\sin b|\le2(b-a).
$$

Taking $a=nh,\ b=n/m$ gives an error of at most $2/m$ for each retained weight. For discarded weights the error is at most $(m+1)/n$. These bounds give the crucial uniform square-sum estimate below.

## 2. Controlling the error

Put $d_n=\operatorname{sinc}(nh)-\mathbf 1_{n\le m^2}\operatorname{sinc}(n/m)$. The preceding estimates give

$$
\sum_{n=0}^{\infty}|d_n|^2
\le m^2(2/m)^2+(m+1)^2\sum_{n>m^2}\frac1{n^2}\le8.
$$

Indeed $d_0=0$ and the tail of the sum of inverse squares is at most $1/m^2$. For any fixed $N\le m^2$, split the pairing at $N$ to obtain

$$
|S(h)-R_m|\le
\frac2m\sum_{n\le N}|x_n|+\sqrt{8}\left(\sum_{n>N}|x_n|^2\right)^{1/2}.
$$

Choose $N$ large, then let $m\to\infty$. This proves uniform convergence of the difference to zero. Taking $h=1/m$ gives necessity, and taking $m=\lfloor1/h\rfloor$ gives sufficiency.

**Rational weights.** For $0\le t\le m$, Taylor's theorem for sine through degree $4m+2$ gives

$$
\left|\operatorname{sinc}(t)-\sum_{r=0}^{2m}
          \frac{(-1)^r t^{2r}}{(2r+1)!}\right|
\le\frac{m^{4m+2}}{(4m+3)!}
\le(e/4)^{4m+2}.
$$

The last bound follows from $k!\ge(k/e)^k$ at $k=4m+2$. By Cauchy–Schwarz, $|R_m-U_m|\le\sqrt{m^2+1}(e/4)^{4m+2}\|x\|_2$, proving the second assertion.

**Why the window argument matters.** A sample sequence can miss large excursions of a continuous function near zero. Here the difference of the weights stays bounded in $\ell^2$ and tends to zero in each coordinate. This is enough for its pairing with every fixed $\ell^2$ vector to vanish. One cannot simply pass to the limit in the original series using absolute summability of $x$.

## 3. Ordinary summation is incomparable

The author asks in the comments about equivalence with ordinary convergence. Both implications fail, even for real sequences. Set all unspecified coefficients to zero.

**Sinc limit with divergent ordinary sums.** For each $j\ge1$, start at $N=4^j$ and take $D=2^j$ consecutive entries $1/D$ followed by $D$ entries $-1/D$. The blocks are disjoint, with squared norms $2/D$. Their partial sums rise from zero to one and return to zero. Pair corresponding positive and negative positions in each block. The estimate of Section 1 bounds the whole block's contribution by $2D/N$ uniformly in $h>0$. These bounds are summable in $j$, and each fixed block tends to zero. Therefore $S(h)\to0$.

**Ordinary convergence with unbounded sinc means.** For $j\ge1$ set $M=M_j=2^{4^j}$, $D=\sqrt M$ and $h_j=2\pi/M$. On the disjoint blocks put

$$
x_n=\frac{\sin(nh_j)}{jM},\qquad M\le n<MD.
$$

Each block consists of full periods of sum zero. Every partial sum inside it has magnitude at most $1/j$, and its squared norm is at most $1/(j^2\sqrt M)$. Hence the series converges to zero and belongs to $\ell^2$.

At $h=h_j$ this block contributes

$$
\frac1{2\pi j}\sum_{M\le n<MD}\frac{\sin^2(nh_j)}{n}
\ \ge\ \frac1{4\pi j}\sum_{r=1}^{D-1}\frac1{r+1}\ \longrightarrow\ +\infty .
$$

Each period has squared-sine sum $M/2$, and $\log D$ grows like $4^j$. Earlier blocks have total ordinary sum zero and lie below $K=M_{j-1}^{3/2}$ for $j>1$. Using $|\operatorname{sinc}(t)-1|\le |t|$ from the cosine integral representation, their combined contribution is at most $h_j K^{3/2}\|x\|_2=o(1)$. Later blocks contribute at most $O(M/\sqrt{M_{j+1}})\|x\|_2=o(1)$ by the inverse-square tail estimate. Here $M_{j+1}=M_j^4$. This proves divergence along $h_j\downarrow0$.

---

**Verification.** Lean verifies the two-way finite-row criterion for every complex square-summable sequence and prescribed complex limit. It uses a telescoping bound of 32 in place of 8. The rational approximation and both separating examples are proved here in prose.

## Reproduction and scope

[Three-page PDF](solution.pdf) · [Lean source](SincTest.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/189834)

The [previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-79332.lean) only states the sufficient condition of absolute summability. `SincTest.criterion` gives an equivalence for every square-summable input. The intermediate bound in Lean uses $|d_n|\le 4m/(m^2+n)$ and telescopes the differences of $32m^2/(m^2+n)$. The test is an infinite sequence of finite calculations. It does not certify convergence from a single finite prefix.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o SincTest.olean SincTest.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean SincTestAudit.lean'
```
