# Cartan determinants of cyclic binary bands

[An answer to MathOverflow 324534](https://mathoverflow.net/questions/324534) · PythonProgrammer77 with Codex

## 1. Classification and determinant

Number the positions modulo $n$, starting at zero. Let $2\le w\le n$ and let $v$ be a binary word. Set $\ell_i=w-v_i$ and draw one arrow from $i$ to $f(i)=i+\ell_i\bmod n$. Each directed cycle $C$ has positive integral winding $r(C)=\sum_{i\in C}\ell_i/n$.

**Theorem.** If the graph has two or more cycles then $\det M_T=0$. If it has a single cycle $C$ then $\det M_T=r(C)$. Thus the desired words have one cycle making exactly one turn.

For example, for $n=4,w=3,v=0101$, the lengths are $3,2,3,2$. The cycle is $1\to3\to1$ and both other vertices reach it. The determinant is one.

**Proof.** Taking the Schur complement of the identity block gives $H=A_T-B_TC_T$. In row $i$, the last one of the band disappears precisely when $v_i=1$. Thus row $i$ consists of the $\ell_i$ consecutive ones beginning at $i$.

Here is a short determinant calculation. Insert a factor $z$ for each passage from position $n-1$ to zero, and let $S_z$ be the corresponding forward shift matrix, with row $i$ pointing to $i+1$. Let row $i$ of $H(z)$ be row $i$ of $I+S_z+\cdots+S_z^{\ell_i-1}$, and row $i$ of $P(z)$ be row $i$ of $S_z^{\ell_i}$. Then

$$
H(z)(I-S_z)=I-P(z),\qquad
(1-z)\det H(z)=\prod_C (1-z^{r(C)}).
$$

The first equality telescopes row by row. For the second, a nonidentity choice of off-diagonal arrows in a determinant permutation must consist of disjoint directed cycles. Each chosen cycle contributes minus its edge product. Loops give the same factor directly on the diagonal. Applied to the shift this gives $1-z$. Divide by $1-z$ and evaluate at $z=1$ to prove the theorem.

Every vertex needs to be visited only once to find the cycles. In particular, the classification test takes linear time. The determinant can vanish, so the word “positive” in the question should be read as “nonnegative.”

## 2. Which widths can occur?

For a given $w$ there is an admissible nonzero word precisely when

$$
\left\lceil n/w\right\rceil\le\left\lfloor n/(w-1)\right\rfloor.
$$

Indeed a one-turn cycle of length $k$ forces $k(w-1)\le n\le kw$. Conversely choose $k$ in this range. Take $n-k(w-1)$ steps of length $w$ and the rest of length $w-1$, in any order. The partial sums before returning to $n$ are distinct modulo $n$, so this fixes a one-turn cycle. In the graph allowing either step from each vertex, every vertex can reach the cycle. The two consecutive steps generate the cyclic group, and inverses are positive multiples in a finite group. At each remaining vertex choose a step decreasing its shortest distance to the cycle. No additional cycle can occur. The resulting word is not all zero, since an all-zero word either has several cycles or a unique cycle of winding $w$.

This proves the proposed nonexistence at $w=n-1$ for $n\ge5$. For $w=n\ge3$, precisely the words with a single zero qualify. A zero creates a loop, and without a zero the unique cycle has winding $n-1$.

## 3. Counting up to rotation

We need word counts even on a smaller circle of size $d$ with $w>d$. Retain the full step lengths, counting every wrap. Let $N_d(w)$ count labeled length-$d$ words with one cycle of winding one. Let $S_z$ now be the size-$d$ shift, and set

$$
P_d(t,z)=\det\left(2I-t(S_z^{w-1}+S_z^w)\right).
$$

The following finite formulas count labeled words and rotation classes respectively.

$$
N_d(w)=-\sum_{a=1}^d\ \sum_{b\mid a} b\,[t^az^b]P_d(t,z),
$$

$$
O_n(w)=\frac1n\sum_{d\mid n}\varphi(n/d)N_d(w).
$$

Only positive divisors occur. The answer with $w$ unrestricted is $\sum_{w=2}^n O_n(w)$. At $n=6$ the counts for $w=2,\ldots,6$ are $13,8,5,0,1$, totaling $27$. The eight at $w=3$ agree with the example in the question.

## 4. Why coefficient extraction counts exactly once

**Common cycle data.** Extend the word periodically to the integers. The lift $F(i)=i+w-v_i$ is nondecreasing and satisfies $F(i+d)=F(i)+d$. Take every integer lifting a cyclic vertex, in increasing order $(u_i)_{i\in\mathbb Z}$. If there are $m$ cyclic vertices then $u_{i+m}=u_i+d$. On this ordered set the lift is a bijection, since downstairs it permutes the cyclic vertices and commutes with translation upstairs. Thus $F(u_i)=u_{i+s}$ for a fixed positive $s$.

Writing $g=\gcd(m,s)$ shows that all cycles have length $k=m/g$ and winding $r=s/g$. There are $g$ cycles and $\gcd(k,r)=1$.

**The labeled count.** Expand $P_d$ by multilinearity in the rows. Each word occurs once because every row is the sum of its two possible rows of $I-tP(z)$. The cycle expansion of Section 1 shows that a word with $c$ cycles contributes

$$
(1-t^k z^r)^c.
$$

In its term of order $j\ge1$ the exponents are $a=jk$ and $b=jr$. Hence $b\mid a$ exactly when $r=1$. In that case the negative weighted sum in Section 3 gives

$$
-\sum_{j=1}^c j(-1)^j\binom cj,
$$

which is one for $c=1$ and zero for $c>1$ by differentiating $(1-x)^c$. This proves the first formula.

**The rotation count.** A word fixed by rotation through $h$ positions repeats a length-$d$ word with $d=\gcd(n,h)$. Under the $n/d$-fold covering of circles, one lap around a base cycle of winding $r$ advances the sheet by $r$. Thus that cycle gives $\gcd(r,n/d)$ lifted cycles, each of winding $r/\gcd(r,n/d)$. Every lifted cycle projects to a base cycle. There is exactly one cycle of winding one and no other cycles upstairs if and only if the same holds downstairs. Burnside's lemma now gives the second formula. The all-zero word never contributes.

## 5. Computing the count without enumerating words

Use $B=S_z^{w-1}+S_z^w$ and let $Q_a=[t^a]\det(I-tB)$. Then $Q_0=1$, and Newton's identities give

$$
aQ_a=-\sum_{j=1}^a Q_{a-j}\operatorname{tr}(B^j),
\qquad [t^a]P_d=2^{d-a}Q_a.
$$

The matrices involved are powers of the same shift. The binomial theorem therefore gives

$$
\operatorname{tr}(B^j)=d
\sum_{\substack{0\le i\le j\\d\mid j(w-1)+i}}
\binom ji z^{(j(w-1)+i)/d}.
$$

For $1\le j\le d$ at most two indices appear in this sum. Indeed $S_z^d=zI$, and any power with nonzero displacement modulo $d$ has zero trace. This is a polynomial-time computation with integer coefficients. When $d<w-1$ we can immediately set $N_d(w)=0$.

**Numerical checks.** The accompanying Python code verifies the orbit counts against exhaustive rotation tests through $n=12$. It also checks 7,172 actual block determinants by fraction-free elimination through $n=9$. Some totals over widths are

$$
O_{10}=329,\quad O_{12}=1185,\quad O_{20}=196936,\quad O_{30}=168498948.
$$

**Scope of the formal proof.** The Lean file verifies the general Cartan determinant and classification, using a different proof over the integers. It cuts the outgoing edge of a periodic vertex, evaluates the resulting determinant by whether all vertices reach it, and restores the cycle contribution by a rank-one determinant identity. The width criterion and orbit enumeration are proved in Sections 2–5 in prose.

---

**Related work.** The cycle and winding criterion is closely related to the resolution-quiver criteria of Nakayama algebra theory. See [Dawei Shen, A note on resolution quivers](https://arxiv.org/abs/1211.5831) and [Eric Hanson and Kiyoshi Igusa, Resolution quiver and cyclic homology criteria for Nakayama algebras](https://arxiv.org/abs/1911.00626). The matrix proof and enumeration above are self-contained.

## Reproducing the checks

[Four-page PDF](solution.pdf) · [Lean source](Cartan.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/196068)

The [previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-324534.lean) proves a singularity criterion for $A_T$ alone. The original discussion also includes [a rank obstruction](https://mathoverflow.net/a/324708) and [a cyclic-shift reformulation](https://mathoverflow.net/a/325637). Here `Winding.formula` and `Winding.classification` concern the full block matrix defined using the support of the binary word. `Winding.ordinary_band` checks the band convention.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Cartan.olean Cartan.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean CartanAudit.lean'
python3 examples.py
```
