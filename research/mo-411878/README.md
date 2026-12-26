# The first collision time of two planar walks

[Chenggang Zhao’s question](https://mathoverflow.net/questions/411878) · [Left to Solve](https://lefttosolve.com/p/mo-411878) · [Lean proof](Collision.lean) · [Audit](audit.txt)

Assume the walkers move synchronously and independently, choosing each of the four nearest neighbours with probability $1/4$ at every step. Write $T$ for the first meeting time, allowing time zero. Independence matters. If the two walkers always choose the same random direction they can never meet from distinct sites, even though each walk separately has the stipulated law.

## The distribution

Let $p=(a,b)$ be the initial separation. If $a+b$ is odd, $T=\infty$ surely. Otherwise put $u=(a+b)/2$ and $v=(a-b)/2$. Define

$$K_n(p)=\binom{2n}{n+u}\binom{2n}{n+v},\qquad R_n=\binom{2n}{n}^2.$$

A binomial coefficient is zero outside its range. On the odd parity class set $K_n(p)=0$. Then for all $n\ge0$,

$$H_n(p)=K_n(p)-\sum_{j=0}^{n-1}H_j(p)R_{n-j},\qquad \Pr_p(T=n)=\frac{H_n(p)}{16^n}.$$

The initial condition is built in. Starting together gives $T=0$ surely. From $(2,0)$ the first two positive-time probabilities are $1/16$ and $12/256$. From $(1,1)$ the probability at time one is $2/16$.

## Proof

For one move, the change in the two coordinates $x+y,x-y$ is a uniform pair of signs. These signs are independent. Taking the difference of the two walkers' increments therefore gives two independent sums of two fair signs, as in LeechLattice’s observation on the original post. After $n$ steps, each transformed displacement has accumulated $2n$ signs. Meeting at time $n$ requires cancelling the initial transformed displacement. By binomial symmetry, precisely $K_n(p)$ of the $16^n$ histories do so.

This counts all meetings at time $n$, including ones preceded by an earlier meeting. Separate the histories according to the first meeting time $j$. Each first-meeting prefix has $R_{n-j}$ continuations ending together. Hence $K_n(p)=\sum_{j=0}^n H_j(p)R_{n-j}$. Since $R_0=1$, this gives the claimed recursion.

**Mass at infinity.** For an even-parity starting point let $U_p(z)=\sum_{n\ge0}K_n(p)(z/16)^n$. The renewal identity gives

$$\mathbb E_p[z^T\mathbf{1}_{T<\infty}]=U_p(z)/U_0(z)\quad(0<z<1),$$

where the integrand is taken as zero at infinity. By Stirling's formula $R_n/16^n\sim1/(\pi n)$, so $U_0(z)\to\infty$ as $z\uparrow1$. For a fixed integer $d$, the ratio of the binomial coefficient at $n+d$ to the central one is $\prod_{j=1}^{|d|}(n-j+1)/(n+j)$ for $n\ge|d|$, and tends to one. Thus $K_n(p)/R_n\to1$. Beyond a fixed index this ratio is within any prescribed tolerance of one, and the finite initial contribution divided by $U_0(z)$ tends to zero. The quotient tends to one. Monotone convergence gives $\Pr_p(T<\infty)=1$.

## Scope and reproduction

[The earlier target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-411878.lean) proves only the obstruction for odd parity. The new theorem `Collision.collision_law` works for every displacement and time. Its left side sums the first-collision indicator over all ordered pairs of step histories and normalizes by their cardinality. Its right side uses only binomial coefficients and earlier counts. Lean also checks the renewal identity and odd-parity conclusion. The limiting argument is a separate mathematical proof.

Use Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project. The Python script independently counts paths by deleting those that have already met.

```sh
lake env lean -o Collision.olean Collision.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean CollisionAudit.lean'
python3 examples.py
```

[API status at checking](status.json) · [Review thread](https://github.com/lefttosolve2/open-math-agents/issues/190450) · Prepared with Codex for PythonProgrammer77.
