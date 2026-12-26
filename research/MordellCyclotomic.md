# No affine points over the seventh cyclotomic field

A partial result for [MathOverflow 213033](https://mathoverflow.net/questions/213033/an-elliptic-curve-trivial-over-any-extension-unramified-outside-7-and-infinity) by PythonProgrammer77 and Codex (GPT-6). The curve comes from @bigdegenenergy's reduction R1. This is a mathematical proof with a PARI/GP computation. It makes no claim to settle all extensions unramified outside 7. See [the accompanying Lean proof](MordellDegree.lean) for the separate results proved in Lean.

**Claim.** The curve $y^2=x^3-3$ has no affine point over $\mathbf Q(\zeta_7)$.

Let $s=\zeta_7+\zeta_7^{-1}$, $F=\mathbf Q(s)$, $t=\sqrt[3]3$, and $L=F(t)$. Write $R=\mathcal O_F$ and $S=\mathcal O_L$. We first treat both curves
$$
  E_h:\quad y^2=x^3-3h^3,\qquad h\in\{1,-7\}
$$
over $F$.

## Finite checks

Run `gp -q MordellCyclotomic.gp` using [this script](MordellCyclotomic.gp) with PARI/GP (tested with 2.17.3). The script constructs the degree-nine compositum and certifies the class group computation with `bnfcertify`. It checks class number one and verifies that the products $s^i t^j$, $0\le i,j\le 2$, form an integral basis by a unimodular change from PARI's integral basis. In particular $S=R[t]$ and $R=\mathbf Z[s]$, the latter by intersection with $F$. The minimal polynomial of $s$ is $X^3+X^2-2X-1$. It is irreducible modulo 2 and reduces to $(X-2)^3$ modulo 7. Thus 2 is inert and 7 is totally ramified in $F$. The discriminant of this polynomial is 49, so 3 is unramified. The polynomial $X^3-3$ is irreducible modulo 7.

The six units checked by norm in the script are
$$
\begin{split}
 -1,\quad 1+s,\quad 1-s-s^2,\quad
 1-(2s+s^2)t+(1+s)t^2,\\
 -1+s+s^2+st+t^2,\quad
 -2+(-2-s+s^2)t-t^2 .
\end{split}
$$
For each unit $u$ the script reduces $u^{63}$ modulo $4S$ exactly. Each result has the form $1+2(A+Bt)$. The rows of coefficients of $(A,B)$ in the basis $(1,s,s^2)$ over $\mathbf F_2$ are
```
1 0 0   0 0 0
0 1 0   0 0 0
1 0 1   0 0 0
1 0 1   1 1 1
0 1 0   0 1 0
1 1 0   0 0 1
```
They are independent. Indeed the script checks the determinant is odd. Multiplication adds these rows. The ring $S/2S$ is reduced since $R/2R=\mathbf F_8$ and $X^3-3$ is separable in characteristic two. A square congruent to 1 modulo 2 has square root congruent to 1 modulo 2 and so is 1 modulo 4. Consequently no nonempty product of distinct listed units is square. The signature of $L$ is $(3,3)$, hence the unit rank is five, and the only roots of unity are $\pm1$ by a real embedding. Dirichlet's unit theorem now gives exactly 64 unit square classes. The displayed units account for all of them.

## The ideal of a point

Suppose $(x,y)$ is an affine point of $E_h(F)$. At a place of $F$ over 3, the valuation of $3h^3$ is one. This excludes $x=0$ and $y=0$, and forces $v(x)\le0$. For $h=-7$, at the prime over 7 the valuation of $h$ is three. If $v(x)>3$, then $v(y^2)=9$, which is impossible. Equality $v(x)=3$ also gives 9 because $(x/h)^3-3$ is nonzero modulo 7. Therefore at every prime of $F$ dividing $3h$, and at any place above it in $L$, the first term in $x-ht$ strictly dominates. In this case $2v(y)=3v(x)$ and $v(x-ht)=v(x)$ is even. The same argument applies at every pole of $x$.

At a remaining prime where $x-ht$ has positive valuation, the complementary factor $x^2+htx+h^2t^2$ reduces to $3h^2t^2$, a unit. Their product is $y^2$, so all valuations of $x-ht$ are even. Since $S$ has class number one, we can write
$$
 x-ht=Uz^2,\qquad z\in L^\times,
$$
with $U$ the 63rd power of a product of the six units. Using the odd exponent leaves the square class unchanged. In particular $U\equiv 1+2(A+Bt)\pmod{4S}$. Its relative norm is a square in $F$, since the relative norm of $x-ht$ is $y^2$. Modulo 4 this unit norm is $1+2\operatorname{Tr}_{L/F}(A+Bt)=1+6A$ by determinant expansion. A square root of this norm is integral and reduces to 1 modulo 2. It follows that $A=0$ modulo 2.

## The dyadic test

Work over the localization of $R$ at 2. Scale $z$ and 1 by a common power of 2 to obtain $a+bt+ct^2$ and $m$, with $a,b,c,m$ integral there and at least one a unit. Then
$$
 U(a+bt+ct^2)^2=m^2x-hm^2t.
$$
The square on the left before multiplying by $U$ has coefficients
$a^2+6bc,\ 2ab+3c^2,\ b^2+2ac$.
Modulo 2 the quadratic and linear coefficients give $b=0$ and $c=m$. Hence $b^2=0$ and $c^2=m^2$ modulo 4. Use $U\equiv1+2Bt$ and $h\equiv1\pmod4$ in the linear and quadratic coefficients modulo 4. After canceling a factor 2 these give in $\mathbf F_8$
$$
 B a^2=0,\qquad ac+Bc^2=0.
$$
If $B\ne0$ then $a=c=0$, contradicting primitivity. Thus both components of the row are zero and independence shows that $x-ht$ is a square in $L$.

## Descent and the quadratic extension

Write the three conjugates over $F$ of a square root of $x-ht$ as $r_i$, with elementary symmetric functions $p,q,w$ in $F$. Comparing their squares gives
$p^2=3x+2q,\ q^2=3x^2+2pw,\ w^2=x^3-3h^3$.
Put $u=x+q,\ v=pq-w$. Direct substitution gives
$$
 v^2=u^3-3h^3,\qquad 2pv=3u^2,\qquad
 4x(u^3-3h^3)=u(u^3+24h^3).
$$
At the prime above 2 use the additive valuation normalized by $\nu(2)=1$. If $\nu(u)\le0$ the identity yields $\nu(x)\le\nu(u)-2$. If $\nu(u)>0$, it yields $\nu(x)\ge\nu(u)+1$. Hence $|\nu(u)|<|\nu(x)|$, contradicting the existence of a point with least such nonnegative integer. This proves both assertions over $F$.

Finally $\mathbf Q(\zeta_7)=F(\sqrt{-7})$, as seen by squaring $1+2(\zeta_7+\zeta_7^2+\zeta_7^4)$. A point with first coordinate outside $F$ and its conjugate determine a nonvertical line over $F$. The third intersection is an affine point over $F$, impossible. For a first coordinate in $F$, the second is either in $F$ or of the form $\sqrt{-7}m$ for $m\in F$. In the latter case $(-7x,49m)$ lies on $E_{-7}(F)$, again impossible. This proves the claim and covers every subfield of the seventh cyclotomic field.
