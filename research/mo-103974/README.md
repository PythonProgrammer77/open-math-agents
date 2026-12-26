# A stability test for two exponential terms

[An answer to MathOverflow 103974](https://mathoverflow.net/questions/103974) · PythonProgrammer77 with Codex

## 1. Count crossings on a bounded interval

Write $H(z)=z+a+be^{-z}+ce^{-kz}$ with complex coefficients. First suppose $k$ is real and nonnegative. If $c=0$, set $k=0$ regardless of its given value. Choose any $R>|a|+|b|+|c|$ and write

$$
U(w)+iV(w)=H(iw)=iw+a+be^{-iw}+ce^{-ikw}.
$$

Find the real zeros of $V$ in $(-R,R)$. There are finitely many since $V$ is real analytic with opposite strict signs at the endpoints. At each zero where $U<0$ score $+1$ if $V$ changes from negative to positive, $-1$ for the reverse change, and zero for no sign change. Ignore zeros where $U>0$.

**Theorem.** All roots are strictly in the left half-plane exactly when there is no simultaneous zero of $U,V$ on this interval and the total score is zero. In the absence of boundary roots, the score counts the open right half-plane roots with multiplicities.

For real coefficients the functions are simply $U=a+b\cos w+c\cos(kw)$ and $V=w-b\sin w-c\sin(kw)$. Include the origin when applying the test.

### Proof

For $\Re z\ge0$ we have $|H(z)-z|\le |a|+|b|+|c|$. Thus all closed right half-plane roots have modulus less than $R$. On the right semicircle of radius $R$, $\Re(\bar z H(z))>0$, which keeps its image off the entire nonpositive real ray.

Traverse the half-disk boundary counterclockwise. On the imaginary diameter $w$ decreases from $R$ to $-R$. In this orientation a positive score crosses the negative real ray downwards, increasing the continuous argument through $\pi$. The reverse crossing contributes the opposite sign. A tangency without sign change contributes zero. Equivalently, sum the corrections to the principal argument at these crossings. This gives precisely the winding number, hence the root count by the argument principle.

## 2. A certificate using only function samples

There is also a test avoiding the need to isolate trigonometric zeros. Keep $k\ge0$ and let $L=1+|b|+k|c|$.

**Theorem.** Strict stability holds if and only if there exists a positive integer $N$ for which all samples
$$
z_{pq}=\frac{p}{N}+\mathrm{i}\left(\frac{q}{N}-R\right),
\qquad 0\le p\le NR,\quad 0\le q\le 2NR
$$
with integer indices satisfy $|H(z_{pq})|>2L/N$.

Indeed $|H'|\le L$ on the closed right half-plane. Every point in the rectangle $[0,R]\times[-R,R]$ is within $2/N$ of a sample by rounding both coordinates down from the lower left corner. A zero there contradicts the strict inequalities by the straight-line bound. Outside this rectangle the estimate of Section 1 excludes all other closed right half-plane zeros. Conversely in the stable case $|H|$ has positive minimum on the rectangle, so every sufficiently fine grid works.

The certificate is finite for each $N$. Searching for it alone may continue forever on unstable inputs.

### Faster sampling on the axis

Take integer $R$ and sample just the diameter with spacing $1/N$. If the sampled magnitudes exceed $L/N$, each small curve segment and its chord lie in a disk centered at its first sample of radius $L/N$ avoiding zero. Replacing the curve by the polygon preserves the winding with the arc unchanged. Hence the crossing score can be computed on the polygon. When there is no boundary root, compactness guarantees eventual success. Exact equality on the boundary needs separate handling.

### Example

For $H(z)=z+d e^{-z}$ with $d>0$, boundary roots occur at $d=\pi/2+2\pi j$ for $j\ge0$. At each such parameter the pair crosses to the right since $dz/dd=z/(d(1+z))$ there. For small $d>0$, any possible right half-plane root has $|z|\le d$, forcing $\Re z=-d e^{-\Re z}\cos(\Im z)<0$. On bounded parameter intervals roots cannot enter from infinity. Thus the stable range is $0<d<\pi/2$.

## 3. Advanced terms

If $k<0$ and $c\ne0$, there are infinitely many right half-plane roots. The same conclusion holds for nonreal $k$ if a complex delay parameter is allowed. This completes the classification.

### Locating disks of roots

Put $\lambda=-k$. We are considering $\lambda$ positive real or nonreal. Let $w_j=2\pi\mathrm{i}j/\lambda$, using integers $j$ tending to infinity in absolute value. For nonreal $\lambda$ choose the sign so that $\Re w_j$ grows linearly and positively. Define

$$
z_j=w_j+\lambda^{-1}\log(-w_j/c),
$$

choosing arguments in $(-\pi,\pi]$. Then $ce^{\lambda z_j}=-w_j$. For positive real $\lambda$, $\Re z_j=\lambda^{-1}\log |w_j/c|$ tends to infinity. For nonreal $\lambda$ the logarithmic correction is $O(\log |j|)$ and the real part again tends to infinity.

Fix $0<\rho<2\pi/|\lambda|$. On the circle $|z-z_j|=\rho$ compare $H$ with

$$
G_j(z)=w_j(1-e^{\lambda(z-z_j)}).
$$

The minimum modulus of $G_j$ there is a fixed positive constant times $|w_j|$. Indeed $1-e^{\lambda u}$ has no zero on $|u|=\rho$. On the same circle

$$
H(z)-G_j(z)=z-w_j+a+be^{-z}=O(\log |j|).
$$

For all sufficiently large indices Rouché's theorem gives one root inside the disk, since $G_j$ has exactly one simple zero there. The real parts of these disks tend to infinity, proving the assertion.

### Scope

The tests allow complex $a,b,c$, zero coefficients, coincident delays and multiple roots. The crossing formula uses standard argument-principle methods. A stricter sufficient bound such as $\Re a>|b|+|c|$ would miss the entire stable interval in the example in Section 2.

## Verification and scope

The previous target gives a sufficient small-coefficient inequality. `Stability.lean` proves the root bound, Lipschitz estimate and full grid equivalence for complex coefficients and every nonnegative real delay, with any real $R\ge |a|+|b|+|c|$. The crossing count, advanced case and example are written proofs. `examples.py` runs floating-point illustrations. It makes no claim of certified rounding.

[Lean proof](Stability.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-103974.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/200803)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Stability.olean Stability.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean StabilityAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
