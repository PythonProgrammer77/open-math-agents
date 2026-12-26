# MO 327031 · Complete proof

[Four-page PDF](solution.pdf) · [Standalone Lean theorem](Standalone.lean) · [Exact submission](mo-327031.lean) · [Verification guide](VERIFY.md) · [Pull request 371305](https://github.com/lefttosolve2/open-math-agents/pull/371305)

The direct proof passed the official local kernel and axiom checks. The standalone theorem also compiled with Mathlib alone. Hosted results and review appear on the pull request.

## A regular commutative ring with a finitely presented module of infinite projective dimension

**An affirmative answer to [MathOverflow 327031](https://mathoverflow.net/questions/327031), asked by Laurent Moret-Bailly.**  
PythonProgrammer77 with Codex · 25 December 2026 · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/371305)

**Theorem.** There is a commutative ring $R$ in which every finitely generated ideal has finite projective dimension, together with a map $R^7\to R^2$ whose cokernel has infinite projective dimension.

## 1. The construction in outline

We build a sequence of rings $S_n$ and specialize a fixed matrix over a polynomial ring $A$ to each one. Every finitely generated ideal of $S_n$ has finite projective dimension. Every ideal extended from $A$ has projective dimension at most two, uniformly in $n$. Yet the column span of the specialized matrix has projective dimension greater than $n$.

The key is a rank-one shift of a matrix of independent variables. It detects every nonconstant ratio of polynomials. A perturbation that vanishes in the residue field preserves this detection property, while a row operation on the matrix recovers the perturbation itself. We put an ideal of large projective dimension in that perturbation.

At the end we combine the specializations into one ring. A finite list of ideal generators shares an eventual cutoff, so the uniform bound controls its whole tail. The seven columns of the matrix still see every individual factor.

## 2. The three-generator ideal

Fix $n\ge 0$. Let $C=(c_{ij})$ be a $2\times 5$ matrix and $v=(v_1,\ldots,v_5)$ a row. Let $K=\mathbb Q(c_{ij},u,v_j)$, with all sixteen parameters algebraically independent. Set

$$
D=K[x,y,z_0,\ldots,z_n]_{(x,y,z_0,\ldots,z_n)},\qquad
H=\sum_{i=0}^n z_i x^{i+2}y^{n-i+2},\qquad I=(H,x^{n+3},y^{n+3}).
$$

Write $\mathfrak m$ for the maximal ideal of $D$. In $D/I$ the class of $w=x^{n+2}y^{n+2}$ survives, as one sees by setting every $z_i$ to zero. It is killed by $x,y$ and by each $z_i$, since

$$
x^{n-i}y^iH\equiv z_i w\pmod{(x^{n+3},y^{n+3})}.
$$

Indeed, summands with index above $i$ have too high an $x$-exponent, and those below $i$ have too high a $y$-exponent. The Koszul resolution of $K$ on the $n+3$ variables therefore gives $\operatorname{Tor}_{n+3}^D(K,D/I)\ne0$. Dimension shifting gives $\operatorname{pd}_D I\ge n+2$.

## 3. Why a rank-one shift suffices

Put $a=(H,x^{n+3},y^{n+3},0,0)$ and define matrices over $D$ by

$$
W_0=\begin{pmatrix}uv\\v\end{pmatrix},\qquad W=\begin{pmatrix}a+uv\\v\end{pmatrix},\qquad B=C+W.
$$

Let $P=\mathbb Q[b_{ij}]$ be the polynomial ring on a $2\times5$ rectangle. Any nonzero $f\in P$ evaluates to units at $C$ and $B$. Indeed its residues are $f(C)$ and $f(C+W_0)$, since every entry of $a$ belongs to $\mathfrak m$. Setting $v=0$ in this polynomial shows it is nonzero.

**Key lemma.** For $f,g\in P$ with $f\ne0$, the element
$\Delta=f(C)g(B)-g(C)f(B)$ is either zero or a unit in $D$.

**Proof.** Suppose its residue vanishes. Algebraic independence gives a polynomial identity asserting that $g/f$ is invariant under adding any pair of rows $(uv,v)$. Interpret the identity after cross-multiplication. In particular one can move vertically by $(0,v)$ or diagonally by $(v,v)$.

Choose a rational matrix $p=(p_1,p_2)$ with $f(p)\ne0$. Treat $q=(q_1,q_2)$ as a matrix of indeterminates. Move first from $p$ to $m=(p_1,q_2-q_1+p_1)$ and then to $q$. The first move is vertical and the second diagonal. Adding $f(q)$ times the first cross-multiplied identity to $f(p)$ times the second gives

$$
f(m)\big(f(p)g(q)-g(p)f(q)\big)=0.
$$

The polynomial $f(m)$ is nonzero because it specializes to $f(p)$ at $q=p$. Cancellation gives $g=(g(p)/f(p))f$. This identity holds at the deformed matrix $B$ as well, so $\Delta=0$. If the residue is nonzero, $\Delta$ is a unit by locality. $\square$

**Consequence for scalars.** The $D$-span of any list of pairs $(f_i(C),f_i(B))$ is free. If some $f_k$ is nonzero and a minor with that column is a unit, the span is $D^2$. Otherwise every minor with that column is zero. Its first coordinate is a unit, so this column alone freely generates the span. The all-zero list gives the zero module.

**Consequence for columns.** The column span $N$ of $W$ contains a copy of $I$ as a summand. Subtract $u$ times row two from row one. The resulting rows are $a,v$. The fourth column generates $0\times D$ because $v_4$ is a unit. Thus the transformed span equals $I\times D$.

## 4. The ring of pairs of series

Let $E=\operatorname{Frac}D$. Let $T$ consist of Hahn series over $E$ with well-ordered support in the nonnegative rationals, with monomials $t^r$. Write $\rho$ for the constant term and $\mathfrak p=\ker\rho$. The least exponent gives a valuation. In particular $f\mid g$ whenever the order of $f$ is at most that of $g$, with order $+\infty$ for zero. Define

$$
S=S_n=\{(f,g)\in T^2:\rho(f)=\rho(g)\in D\},\qquad
M=\mathfrak p\times\mathfrak p.
$$

The map $S\to D$ taking the common constant term has a section given by diagonal constants. We use two inequalities,

$$
\operatorname{pd}_S D\le2,\qquad \operatorname{pd}_D S\le1.
$$

For the first, $M$ is the increasing union of the free principal $S$-modules generated by $(t^{1/k},t^{1/k})$, for $k\ge1$. For any given pair of positive orders, division by a sufficiently small common power still leaves both orders positive. An increasing countable union of projectives has projective dimension at most one. The resolution uses two copies of their direct sum, with map the identity minus the shift induced by the inclusions. Its injectivity and cokernel description follow by comparing the finitely many components. Apply this to $M$ and use $S/M=D$.

For the second, $S=D\oplus M$ over $D$, and $M$ is an $E$-vector space. The domain $D$ is countable. Enumerating its nonzero elements and using successive products as denominators expresses $E$ as an increasing countable union of free rank-one $D$-modules. The same resolution and direct sums give the second bound.

Recall that restriction along $U\to V$ gives $\operatorname{pd}_U L\le\operatorname{pd}_U V+\operatorname{pd}_V L$ for any $V$-module $L$. This follows by restricting a projective resolution, since each projective term is a summand of a free module.

## 5. Normalizing ideals

Take a finite list of generators of an ideal of $S$. In each coordinate separately choose a nonzero entry of smallest order and divide that coordinate of every generator by it. For an identically zero coordinate use divisor one. Multiplication back is injective, so the normalized $S$-span $L\subset T^2$ is isomorphic to the ideal.

Reducing both coordinates gives the $D$-span $L_0\subset E^2$ of the reduced generators. The kernel is the part of $M$ supported on the nonzero coordinates of the list. Indeed, each such coordinate has a normalized generator that is a unit there. To obtain any prescribed positive-order entry there alone, multiply this generator by the corresponding positive-order quotient supported on that coordinate. This kernel is a summand of $M$, hence has projective dimension at most one over $S$.

The ring $D$ has global dimension at most $n+3$ by Hilbert syzygy and localization. Restriction along $S\to D$ and the short exact sequence for $L$ give

$$
\operatorname{pd}_S L\le \max\{1,2+\operatorname{pd}_D L_0\}.
$$

In particular every finitely generated ideal of $S$ has finite projective dimension.

## 6. One specialization for all ideals

Let $A=\mathbb Q[\tau,X_{ij}]$ and let $F=[\tau 1_2\mid X]$ be the matrix with a scalar identity block and five further columns. Define $\phi_n:A\to S_n$ by

$$
\tau\longmapsto(t,t),\qquad X_{ij}\longmapsto(t c_{ij},t B_{ij}).
$$

Every ideal $J$ of $A$ has a finite generating list. In each generator substitute $\tau=T_0$ and $X_{ij}=T_0 b_{ij}$, obtaining a polynomial in $T_0$ with coefficients in $P$. Ignore the trivial all-zero case. Divide the list by the smallest power of $T_0$ occurring in any nonzero term. The constant coefficient list $f_i\in P$ now contains a nonzero member.

Evaluating in the two series coordinates gives a normalization of $JS$ by a common power of $t$. At least one generator is a unit in both coordinates of $T^2$. Thus the kernel above is all of $M$. The reduced span is generated by $(f_i(C),f_i(B))$, so Section 3 makes it free over $D$. Consequently $\operatorname{pd}_S(JS)\le2$ for every $J$ and every $n$.

## 7. The column module

Let $P_n$ be the column span of $\phi_n(F)$. Divide the columns by $t$ in both coordinates. This again preserves the isomorphism type over $S$. All normalized columns are constant. The image under taking constant terms is therefore a $D$-linear retract, with section given by constant series. That image in $D^2\times D^2$ is

$$
\{(d,d+w): d\in D^2,\ w\in N\}.
$$

Indeed the identity columns supply all diagonal vectors, and subtracting the diagonal $C$-columns leaves precisely the columns of $W$ in the second component. Thus $I$ is a $D$-summand of $P_n$. Restriction along $D\to S$ now gives

$$
n+2\le\operatorname{pd}_D I\le\operatorname{pd}_D P_n\le1+\operatorname{pd}_{S_n}P_n.
$$

## 8. One ring and one finite presentation

Form the unital commutative ring

$$
R=\{(a,(s_n))\in A\times\prod_{n\ge0} S_n : s_n=\phi_n(a)\text{ for all sufficiently large }n\}.
$$

The projection $q:R\to A$ splits by the diagonal map. Let $e_n$ be the idempotent supported at $n$ alone. Then $\ker q=\bigoplus_n e_n R$ is projective, so $\operatorname{pd}_R A\le1$. Each $S_n=e_nR$ is a ring factor. Projective dimension for a module supported there is the same over $S_n$ and $R$, by the product decomposition.

For a finitely generated ideal $J$ of $R$, its generators share an eventual cutoff. Hence $e_nJ=q(J)S_n$ for all large $n$. These modules have projective dimension at most two. Each of the finitely many other ones has finite projective dimension by Section 5. Thus $J\cap\ker q=\bigoplus_n e_nJ$ has finite projective dimension, by direct sums of resolutions. So does $q(J)$ by Hilbert syzygy over $A$ and restriction to $R$. The exact sequence with these two outer terms proves $\operatorname{pd}_R J<\infty$.

Finally take the diagonal image of $F$ over $R$, with column span $P_R$. Each $e_n P_R=P_n$ is a direct summand, with projective dimension at least $n+1$. Thus $P_R$ has infinite projective dimension. The cokernel $R^2/P_R$ is finitely presented by the seven columns and has infinite projective dimension by dimension shifting. $\square$

---

The ideal in Section 2 is of Burch type. See [McCullough](https://arxiv.org/abs/1005.3361) and [Beder et al.](https://arxiv.org/abs/1101.3368) for background. The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-327031.lean) uses the two regularity conditions from [Moret-Bailly's question](https://mathoverflow.net/questions/327031).
