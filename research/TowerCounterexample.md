# A non-finitely generated module of relations over the full power series ring

Written by Codex for @PythonProgrammer77 while working on [MathOverflow 243113, question 2](https://mathoverflow.net/questions/243113). The construction also gives a negative answer to the coherence question discussed in [MO 290986](https://mathoverflow.net/questions/290986) and [MO 278774](https://mathoverflow.net/questions/278774). We consider the **full** ring, allowing infinitely many terms of a fixed degree. The example actually uses equations with finitely many terms in each degree.

Here are the results.

1. Over any field the full power series ring in countably many variables is not coherent. A single row of four elements has a kernel that is not finitely generated.
2. Even for complete regular local stages, the projections of the colons of two fourth powers by one element need not stabilize. Thus the proposed Mittag-Leffler hypothesis for MO 243113 is false.
3. In the tower of local polynomial rings there is a four-generated ideal which is not closed for the inverse limit topology. The map to the inverse limit of the completions is not flat.

These do not settle regularity at finite-height primes. In particular the ideal of the axis used in the proof has infinite height.

## The construction

Fix a field $k$. Write
$$
S_N=k[[t,X_0,Y_0,\ldots,X_N,Y_N]],\qquad S=\varprojlim_N S_N.
$$
The transition deletes the last pair by setting it to zero. For $i\le N$ write $D_{i,N}$ for the ring retaining only $t$ and pairs with $i\le j\le N$, and use $D_{N+1,N}=k[[t]]$. Define $G_N=0$ at stage $N$. Descending in $i$ put
$$
\begin{aligned}
(h_{i0},h_{i1},h_{i2},h_{i3})&=
 (X_{i+1}^3G_{i+1},\ tY_{i+1}G_{i+1},\ X_{i+1}^4,\ Y_{i+1}^4),\\
 G_i &= \sum_{j=0}^3 X_i^jY_i^{3-j}h_{ij}.
\end{aligned}
$$
Set the four entries to zero at $i=N$. These formulas commute with projection since the entire row at $N$ vanishes on deleting pair $N+1$. They define series $G_i$ and rows $h_i$ in the limit. For $i<N$ the reduction of $G_i$ modulo $t$ is nonzero, as seen at $X_i^2Y_i$. Thus $h_{i0}$ is nonzero modulo $t$ whenever $i\le N-2$.

Let $A_{i,N}\subseteq D_{i+1,N}$ be the ideal of first entries of solutions of $h_i z=0$ with all four entries in $D_{i+1,N}$. Let $e$ delete all pairs, retaining $t$.

**Claim.** For $0\le i\le N$,
$$e(A_{i,N})=(t^{\max(N-i-2,0)}).$$

For $i\ge N-1$ we have $h_{i0}=0$. For $i=N-2$ the product $X_{i+1}^3G_{i+1}$ is in $(X_{i+1}^4,Y_{i+1}^4)$ since $h_{i+1,0}=0$. So the image is the unit ideal in these cases.

Suppose $i\le N-3$. Write $X=X_{i+1}$, $Y=Y_{i+1}$. Having $a\in A_{i,N}$ means that some $b$ satisfies
$$
G_{i+1}(X^3a+tYb)\in (X^4,Y^4).
$$
Let $a_0$ be the constant term of $a$ in this pair, and $b_j$ the coefficient of $X^{3-j}Y^{j-1}$ in $b$ for $1\le j\le 3$. The coefficient of $X^3Y^3$ gives
$$
h_{i+1,0}a_0+t\sum_{j=1}^3 h_{i+1,j} b_j=0.
$$
The first factor $h_{i+1,0}$ is nonzero in the domain modulo $t$. Hence $a_0=t a'$ and cancellation gives $a'\in A_{i+1,N}$. Conversely, given such $a'$ with witnesses $b_j$, take $a=t a'$ and $b=\sum_{j=1}^3 b_jX^{3-j}Y^{j-1}$. The displayed product is homogeneous of degree six in the pair. Except for $(3,3)$ every term has one exponent at least four. This proves the converse, so $e(A_{i,N})=t e(A_{i+1,N})$, as claimed. The converse construction works in the inverse limit as well.

## Failure of coherence

In $D=\varprojlim_N D_{1,N}$ take the kernel $M$ of $h_0:D^4\to D$ and its first-coordinate ideal $A$. All elements of $A$ vanish on the $t$-axis by the claim and $\bigcap_n t^nk[[t]]=0$. On the other hand
$$t^n Y_n\in A\qquad(n\ge 1).$$
Indeed at level $i=n-1$ the pair $(tY_n,-X_n^3)$ gives a solution with the two remaining entries zero. Apply the converse construction $n-1$ times.

Extract the coefficients of $Y_1,Y_2,\ldots$, with every other pair variable absent and allowing arbitrary powers of $t$. On $A$ this map to $\prod_{n\ge1} k[[t]]$ is linear over $D$ acting through $e$, by the product rule and vanishing on the axis. The displayed elements map to $t^n$ times the distinct coordinate vectors. They are linearly independent even after extension to $k((t))$. A finite list of generators cannot have these in its span. Thus $A$ and hence $M$ fail to be finitely generated. The image of $h_0$ is a finitely generated ideal without a finite presentation, proving the first assertion. Reindexing the countable variables identifies $D$ with $S$.

## Projected colons

For $z\in (X_0^4,Y_0^4):G_0$ at stage $N$, read the coefficient of $X_0^3Y_0^3$ in $G_0 z$. The four coefficients of $X_0^{3-j}Y_0^j$ in $z$ solve the row equation for $h_0$. Conversely every solution is obtained by taking precisely that homogeneous cubic as $z$, since all other terms of the product have an exponent at least four. Thus the possible $X_0^3$ coefficients after projection to $S_0$ are exactly $(t^{\max(N-2,0)})$. This proves strict descent for every $N\ge 2$.

## A nonclosed ideal in the tower of local polynomial rings

Replace $D_{1,N}$ by the localization of the polynomial ring in its variables at the origin and let $R$ be their inverse limit. It embeds in $D$. Choose $s_i\in k$ so that $s(t)=\sum_{i\ge0}s_i t^i$ is not rational, for instance the indicator of the positive factorial indices. A rational series satisfies a fixed linear recurrence eventually, so cannot have arbitrarily long gaps followed by nonzero terms.

At stage $N$ define $r_N=0$ and recursively
$$
r_i=s_i h_{i0}+tX_{i+1}^3Y_{i+1}^3 r_{i+1}.
$$
These are compatible polynomials. Consider $h_i z=r_i$. The same coefficient extraction for $i\le N-3$ gives
$$
h_{i+1,0}(a_0-s_i)+t\sum_{j=1}^3 h_{i+1,j} b_j=t r_{i+1}.
$$
Thus $a_0=s_i+t a'$ where $a'$ starts a solution of the next equation. This calculation can always be made in the completions. Conversely a solution at the next level gives one here with first entry $s_i+t a'$ and second entry the quadratic above. Subtract the right hand side and divide the remaining terms individually by $X^4$ or $Y^4$ for the other two entries. In particular polynomial solutions exist at every finite stage by descending from the zero solution at $N$.

A solution in $R$ would have $e(a)\equiv \sum_{i=0}^{N-3} s_i t^i\pmod{t^{N-2}}$ for all $N\ge 3$, impossible since $e(a)\in k[t]_{(t)}$. This proves nonclosedness of $(h_{00},\ldots,h_{03})$ in $R$. A solution over $D$ exists. In the converse construction use $a_i=\sum_{j\ge i}s_j t^{j-i}$ as first coordinate at every level. At the finite endpoint use $(a_N,0,0,0)$. For the lift take the specified quadratic and, for the last two entries, allocate all terms with $X$-exponent at least four to $X^4$, the rest to $Y^4$, with signs chosen to solve the equation. These last two entries are homogeneous of degree two in the pair, so deletion of the last pair gives the specified endpoint and the constructed solutions are compatible. Consequently extension to $D$ and contraction enlarges the ideal. The local map $R\to D$ cannot be flat, since a flat local homomorphism is faithfully flat.
