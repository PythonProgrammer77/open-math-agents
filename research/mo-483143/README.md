# A probabilistic interpretation by random cover times

[Original question](https://mathoverflow.net/questions/483143) · [Lean proof of the cover expansion](Cover.lean) · [Audit](audit.txt) · [Exact checks](exhaustive.py)

Fix $A$, and keep the members of $\mathcal F$ contained in $A$. Give each retained member $B$ an independent exponential clock $T_B$ of rate one. Consider all subfamilies $\mathcal C$ whose union is exactly $A$ and whose size is at least two. Each such cover finishes at time $T(\mathcal C)=\max_{B\in\mathcal C}T_B$.

**Answer.** When a cover finishes, score the reciprocal of its finishing time, positive for even-sized covers and negative for odd-sized covers. Then

$$
q(A)=\frac{1}{\ln 2}\ \mathbb E
\sum_{\substack{\mathcal C\subseteq\mathcal F,\ \bigcup\mathcal C=A\\|\mathcal C|\ge2}}
\frac{(-1)^{|\mathcal C|}}{T(\mathcal C)}.
$$

Equivalently, if there are $N>0$ eligible covers, draw just one uniformly, start independent clocks on its members, and multiply the expected signed reciprocal time by $N/\ln 2$. For $N=0$ the answer is zero. The cover sizes here count distinct members. A singleton never earns a score.

This gives an interpretation through the same exact-union objects as in the question. In fact it works without the union-closed hypothesis.

## Step 1. Count covers once

Let $g$ be any function on nonnegative integers. Define

$$
d_k=\sum_{j=0}^k(-1)^{k-j}\binom kj g(j).
$$

For any finite set $E$, summing $d_{|C|}$ over $C\subseteq E$ gives $g(|E|)$. Indeed each subset $D$ of $E$ has total coefficient $\sum_{D\subseteq C\subseteq E}(-1)^{|C|-|D|}$, zero except for $D=E$, when it is one.

Apply this with $E=\{B\in\mathcal F:B\subseteq S\}$. In the question's alternating sum over $S\subseteq A$, a fixed $\mathcal C$ therefore has coefficient

$$
\sum_{\bigcup\mathcal C\subseteq S\subseteq A}(-1)^{|A|-|S|}.
$$

Again the only survivors have union exactly $A$. Thus the transform of $g(w(S))$ counts each cover once with weight $d_{|\mathcal C|}$. For $g(j)=j^m$ this weight counts surjections of $m$ labeled slots onto the chosen cover, recovering the ordered tuples of the source.

## Step 2. Why clocks give the logarithmic weight

Now take $g(j)=j\log_2 j$ with $g(0)=0$. We have $d_0=d_1=0$. For $k\ge2$, the maximum $M_k$ of $k$ such clocks has distribution function $(1-e^{-t})^k$ for $t\ge0$. Its density gives

$$
\mathbb E(1/M_k)
=k\int_0^\infty \frac{e^{-t}(1-e^{-t})^{k-1}}t\,dt.
$$

This converges since the integrand is $O(t^{k-2})$ near zero and decays exponentially at infinity. Expand the power. The coefficients of the exponentials sum to zero, so replace each $e^{-jt}$ by $e^{-jt}-e^{-t}$ before integrating. For $j\ge1$ its integral against $dt/t$ is $-\ln j$, by integrating $-e^{-ut}$ first over $1\le u\le j$ and then over $t\ge0$. Consequently

$$
\mathbb E(1/M_k)
=k\sum_{j=1}^k(-1)^j\binom{k-1}{j-1}\ln j
=\sum_{j=1}^k(-1)^j\binom kj j\ln j
=(-1)^k(\ln 2)d_k.
$$

Substitution in Step 1 and linearity of expectation prove the formula. Cover times may be dependent when using common clocks. Only the marginal law for each cover enters the proof.

## Example

Take $\mathcal F=\{\{1\},\{2\},\{1,2\}\}$ and $A=\{1,2\}$. All three pairs cover and so does the triple. The weights are $d_2=2$ and $d_3=3\log_2 3-6$. Hence $q(A)=3\log_2 3$, or $2^{q(A)}=27$. As an example showing why a plain count need not work for the exponential, take the three-member chain $\{1\}\subset\{1,2\}\subset\{1,2,3\}=A$. The two pairs containing the top and the triple give $2^{q(A)}=27/4$.

## Verification

The [old statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-483143.lean) used conditional entropy of a specially chosen report. Here `Cover.exact_unions` proves the cover identity for arbitrary $g$, `Cover.q_cover` specializes it to the given expression and `Cover.small` verifies the weights at sizes zero through two. Step 2 is a written proof. The Python script compares both sides exactly after exponentiation to base two on all 4,643 union-closed families containing the full set on labeled universes of sizes zero through four.

In a built Lean 4.33.1 project with [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Cover.olean Cover.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean CoverAudit.lean'
python3 exhaustive.py
```

[API check](status.json) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/190936) · Prepared with Codex for PythonProgrammer77.
