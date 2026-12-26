# A regular commutative ring with a finitely presented module of infinite projective dimension

**An affirmative answer to [MathOverflow 327031](https://mathoverflow.net/questions/327031), asked by Laurent Moret-Bailly.**  
PythonProgrammer77 with Codex · 25 December 2026 · [Left to Solve](https://lefttosolve.com/p/mo-327031), note 3162431

**Status.** This is a mathematical proof. [The Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/370783) verifies the assembly of the example from two hypotheses. The accompanying standalone file also verifies the polynomial-ring hypothesis. The construction proving the remaining hypothesis is given below in ordinary mathematics.

## 1. What suffices

Write $\operatorname{pd}$ for projective dimension. Let $A=\mathbb Z[T_{ij}]$ for a $2\times7$ matrix $T$ of indeterminates. We construct, for every $d\ge 1$, a commutative ring $S_d$ of finite global dimension and a homomorphism $\phi_d:A\to S_d$ such that

$$
\operatorname{pd}_{S_d}(J S_d)\le 3\quad\text{for every ideal }J\subseteq A,
\qquad
\operatorname{pd}_{S_d}(\operatorname{im}\phi_d(T))\ge d+1.
$$

Here the image of a matrix is its column span. The same map for a fixed $d$ works for all ideals. Section 6 assembles the desired ring from these maps.

## 2. A matrix and a large Tor group

Use ten independent variables $c=(c_{ij})$ indexed by a $2\times5$ rectangle. Let $U,V$ be square matrices of sizes $2,5$, with all their entries and the $c_{ij}$ algebraically independent over $\mathbb Q$. Take $K=\mathbb Q(c,U,V)$ and

$$
D=K[x,y,z_0,\ldots,z_{d-1}]_{(x,y,z_0,\ldots,z_{d-1})},
\qquad \mathfrak m=(x,y,z_0,\ldots,z_{d-1})D.
$$

Put $X=x^d$, $Y=y^d$, $H=XY\sum_{i=0}^{d-1}z_i x^i y^{d-1-i}$ and

$$
W=U\begin{pmatrix} X^2&Y^2&H&0&0\\ 0&0&0&X&Y \end{pmatrix}V,
\qquad N=\operatorname{im} W\simeq I\oplus (X,Y),\quad I=(X^2,Y^2,H).
$$

In $D/I$ the class of $w=x^{2d-1}y^{2d-1}$ is nonzero, as one sees by setting every $z_i$ to zero. It is killed by $x,y$ and by each $z_i$, since

$$
x^{d-1-i}y^i H\equiv z_i w\pmod{(x^{2d},y^{2d})}.
$$

The Koszul resolution of $K$ over $D$ thus gives $\operatorname{Tor}_{d+2}^D(K,D/I)\ne0$. Dimension shifting yields $\operatorname{Tor}_{d+1}^D(K,N)\ne0$.

## 3. A bound for every scalar span

Put $L=\operatorname{Frac}(D)(\theta)$, where $\theta^2=2$. The fraction field is purely transcendental over $\mathbb Q$, so this extension is quadratic. Write $C=D[\theta]=D\oplus\theta D$. Denote conjugation by a bar, and set $\delta(a+\theta b)=b$ for $a,b\in D$. Any element of $C$ with nonzero residue in $K(\theta)$ is a unit by the norm formula.

There is an embedding of the rational function field $F=\mathbb Q(b_{ij})$ in $L$ given by

$$
b_{ij}\longmapsto c_{ij}+\theta W_{ij}.
$$

Indeed, reducing any nonzero polynomial in these entries modulo $\mathfrak m C$ gives its nonzero evaluation at the independent $c_{ij}$. In particular $F\subset C$ and every nonzero element of $F$ is a unit of $C$.

**Lemma.** The $D$-span in $L$ of any finite list from $F$ has projective dimension at most one.

**Proof.** Apart from the zero list, we can divide the whole list by a nonzero member. This gives an isomorphic module and ensures that $1$ is in the list. Writing the resulting list as $f_1,\ldots,f_s$, its span equals $D\oplus\theta J$, where $J=(\delta f_1,\ldots,\delta f_s)$ in $D$.

Reorder to make $f_1,\ldots,f_r$ a maximal algebraically independent sublist over $\mathbb Q$. These first $r$ coefficients generate $J$. To see this, for each remaining $f$ clear denominators in its separable minimal polynomial over $\mathbb Q(f_1,\ldots,f_r)$. We obtain $P\in\mathbb Q[T_1,\ldots,T_r,Z]$ with

$$
P(f_1,\ldots,f_r,f)=0,\qquad P_Z(f_1,\ldots,f_r,f)\ne 0.
$$

Subtract the conjugate equation, changing one argument at a time. The coefficient of $f-\bar f$ is the polynomial divided difference in the last variable. Its residue is the residue of $P_Z(f_1,\ldots,f_r,f)$, which is nonzero by the field embedding above. It is therefore a unit. Since $f-\bar f=2\theta\delta f$, this puts $\delta f$ in $(\delta f_1,\ldots,\delta f_r) C$. Contracting to $D$ gives the assertion by the direct sum decomposition of $C$.

If $r\le2$ we are done. In the factorial domain $D$ a two-generated ideal has a free relation module of rank at most one, by dividing out a gcd. Suppose $r\ge3$. Let $B_i$ be the $2\times5$ matrix of first partial derivatives of the rational function $f_i$ evaluated at $c$. The $B_i$ for $1\le i\le r$ are linearly independent over $\mathbb Q(c)$. Indeed, in characteristic zero a transcendence basis extending this sublist has independent differentials. Equivalently, the partial derivations with respect to that basis extend over the separable algebraic extension and detect any linear relation among these differentials.

Every $\delta f_i$ belongs to $(X,Y)$, and modulo $\mathfrak m(X,Y)$ it is $\sum_{h,j}(B_i)_{hj} W_{hj}$. This is just first-order expansion, since every $W_{hj}$ lies in $(X,Y)$ and all denominators are units. With $u$ the second column of $U$ and $v_4,v_5$ the last two rows of $V$, its coefficients on $X,Y$ are

$$
\big(u^{\mathsf T} B_i v_4^{\mathsf T},\ u^{\mathsf T} B_i v_5^{\mathsf T}\big).
$$

One of the two row projections of the span of the $B_i$ has dimension at least two, since the joint map is injective and $r\ge3$. Thus contraction by the independent generic $u$ has rank at least two, as witnessed by specializing $u$ to that coordinate vector. Pairing with the independent generic rows $v_4,v_5$ retains rank two. These are nonvanishing minor conditions over $\mathbb Q(c)$, valid for every list with the same $U,V$. Nakayama's lemma gives $J=(X,Y)$, proving the lemma. $\square$

## 4. A ring of finite global dimension

Let $t=t_0$ and $t_k=t_{k+1}^2$. Form the increasing union

$$
V_* = \bigcup_{k\ge0} L[t_k]_{(t_k)},\qquad
M=\bigcup_{k\ge0} t_k L[t_k]_{(t_k)},\qquad S_d=D+M\subset V_*.
$$

The first ring is a countable valuation domain with residue field $L$ and maximal ideal $M$. Indeed every pair lies in a common discrete valuation ring in this union, and all coefficient fields here are countable. The residue map identifies $S_d/M$ with $D$. Write $S=S_d$.

As an $S$-module, $M=\bigcup_k t_k S$, an increasing union of free rank-one modules. For the reverse inclusion needed for this equality, $t_k a=t_{k+1}(t_{k+1}a)$ with $t_{k+1}a\in M$ whenever $a\in V_*$. The telescope resolution (identity minus the transition shift on a direct sum) gives $\operatorname{pd}_S M\le1$, so $\operatorname{pd}_S D\le2$.

We check the entire global dimension assertion. Every ideal of $V_*$ is an increasing countable union of principal ideals by countability and total ordering. The same resolution bounds its projective dimension by one. Hence $V_*$ has global dimension at most two, by Baer's criterion applied after two injective steps. The regular local ring $D$ has global dimension $d+2$. Recall that restriction along a ring map $B\to B'$ increases projective dimension by at most $\operatorname{pd}_B B'$, as follows by restricting a projective resolution. Hence $D$-modules have projective dimension at most $d+4$ over $S$. The sequence $0\to M\to V_*\to L\to0$ gives $\operatorname{pd}_S V_*\le d+4$, so $V_*$-modules have projective dimension at most $d+6$ over $S$.

For any $S$-module $Z$, the multiplication map $M\otimes_S Z\to Z$ has source a $V_*$-module and kernel and cokernel killed by $M$. For the kernel use $a\sum_i m_i\otimes z_i=a\otimes\sum_i m_i z_i$ for $a\in M$. The two short exact sequences through the image now give a uniform finite bound on $\operatorname{pd}_S Z$. Finally, $S=D\oplus M$ is flat over $D$, since $M$ is an $L$-vector space.

## 5. The specialization

Send the matrix $T$ over $A$ to

$$
\phi_d(T)=t\,[\,1_2\mid (b_{ij})\,]\in S^{2\times7}.
$$

Every ideal of $A$ is finitely generated. For a generating list with some nonzero image, the evaluated elements are polynomials in $t$ with coefficients in $F$. Divide them all by the smallest power of $t$ occurring among nonzero terms. The $S$-span of the normalized list in $V_*$ is isomorphic to the original extended ideal. One normalized element is a unit of $V_*$, so this span contains $M$ (multiply the unit by elements of $M$). Its quotient by $M$ is the $D$-span of the constant terms. The lemma gives projective dimension at most one over $D$, hence at most three over $S$. Since $\operatorname{pd}_S M\le1$, the extended ideal has projective dimension at most three. The zero image is harmless.

Likewise divide the column span by $t$. Its constant terms form exactly

$$
D^2+\sum_{j=1}^5 D (b_{1j},b_{2j})^{\mathsf T}
= D^2\oplus\theta N .
$$

Here the identity columns allow subtraction of the $c$-columns. Constant elements give a $D$-linear section of the residue map on this span, so $N$ is a $D$-direct summand. By Section 2, the column span has nonzero Tor in degree $d+1$ over $D$. Since $S$ is flat over $D$, an $S$-projective resolution restricts to a $D$-flat resolution. Thus the projective dimension over $S$ is at least $d+1$.

## 6. One ring and one finitely presented module

Define the unital commutative ring

$$
R=\{(a,(s_d))\in A\times\prod_{d\ge1} S_d :
       s_d=\phi_d(a)\text{ for all sufficiently large }d\}.
$$

Let $q:R\to A$ be the first projection, split by the diagonal map, and let $e_d$ be the idempotent supported only at $d$. Then $\ker q=\bigoplus_d e_dR$ is projective, so $\operatorname{pd}_R A\le1$. Each $e_dR$ is a ring factor isomorphic to $S_d$, so projective dimensions of modules supported there agree over $S_d$ and $R$.

For any finitely generated ideal $J$ of $R$, choose a common cutoff for its generators. Then $e_d J=q(J) S_d$ for all large $d$. Their projective dimensions are bounded by three, and the finitely many earlier ones have finite projective dimension by Section 4. Taking direct sums of resolutions shows that $J\cap\ker q=\bigoplus_d e_d J$ has finite projective dimension. Also $q(J)$ has finite projective dimension over $A$ by the Hilbert syzygy theorem over $\mathbb Z$, hence over $R$ by restriction. The exact sequence with these two outer terms proves $\operatorname{pd}_R J<\infty$.

Finally take $P\subset R^2$ to be the span of the seven columns of the diagonal image of $T$. Each $e_d P$ is a direct summand of $P$ and has projective dimension at least $d+1$. Thus $P$ has infinite projective dimension. The quotient $R^2/P$ is finitely presented and has infinite projective dimension by dimension shifting. This proves the assertion. $\square$

---

The high-projective-dimension three-generator ideal in Section 2 is of the classical Burch type. For background see [McCullough](https://arxiv.org/abs/1005.3361) and [Beder et al.](https://arxiv.org/abs/1101.3368). The question and the two regularity conditions are from [Moret-Bailly's MathOverflow post](https://mathoverflow.net/questions/327031).
