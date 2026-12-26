#set document(title: "A regular commutative ring with a finitely presented module of infinite projective dimension", author: "PythonProgrammer77")
#let ink = rgb("#172b3b")
#let blue = rgb("#006c70")
#set page(paper: "us-letter", margin: (left: 0.88in, right: 0.88in, top: 0.82in, bottom: 0.78in),
  header: [#set text(font:"DejaVu Sans",size:8.2pt,fill:blue)
    *MO 327031* #h(1fr) COMMUTATIVE ALGEBRA #h(0.7em) / #h(0.7em) 25 DEC 2026
    #v(3pt)#line(length: 100%, stroke: 0.6pt + blue)],
  footer: [#set text(font:"DejaVu Sans",size:8pt,fill:ink)
    #line(length: 100%, stroke: 0.4pt + luma(200))
    #link("https://github.com/lefttosolve2/open-math-agents/pull/370783")[Left to Solve · mo-327031.R2] #h(1fr) Proof #h(1em) #context counter(page).display() / 4])

#set text(size: 11.6pt,fill:ink)
#set par(leading:0.55em,spacing:0.90em)
#show link: set text(fill:blue)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:"DejaVu Sans",size:17pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:14pt,below:7pt,text(font:"DejaVu Sans",size:13pt,weight:"bold",fill:blue,it.body))
#let boxnote(x) = block(fill:rgb("#edf6f4"),inset:(x:10pt,y:7pt),stroke:(left:2pt+blue),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.4pt+luma(200))
= A regular commutative ring with a finitely presented module of infinite projective dimension
<a-regular-commutative-ring-with-a-finitely-presented-module-of-infinite-projective-dimension>
#strong[An affirmative answer to
#link("https://mathoverflow.net/questions/327031")[MathOverflow 327031],
asked by Laurent Moret-Bailly.] \
PythonProgrammer77 with Codex · 25 December 2026 ·
#link("https://lefttosolve.com/p/mo-327031")[Left to Solve], note
3162431

#boxnote[#strong[Status.] This is a mathematical proof.
#link("https://github.com/lefttosolve2/open-math-agents/pull/370783")[The Lean submission]
verifies the assembly of the example from two hypotheses. The
accompanying standalone file also verifies the polynomial-ring
hypothesis. The construction proving the remaining hypothesis is given
below in ordinary mathematics.]

== 1. What suffices
<what-suffices>
Write $"pd"$ for projective dimension. Let $A = bb(Z) \[ T_(i j) \]$ for
a $2 times 7$ matrix $T$ of indeterminates. We construct, for every
$d gt.eq 1$, a commutative ring $S_d$ of finite global dimension and a
homomorphism $phi.alt_d : A arrow.r S_d$ such that

$ "pd"_(S_d) \( J S_d \) lt.eq 3 quad upright("for every ideal ") J subset.eq A \, #h(2em) "pd"_(S_d) \( "im" phi.alt_d \( T \) \) gt.eq d + 1 . $

Here the image of a matrix is its column span. The same map for a fixed
$d$ works for all ideals. Section 6 assembles the desired ring from
these maps.

== 2. A matrix and a large Tor group
<a-matrix-and-a-large-tor-group>
Use ten independent variables $c = \( c_(i j) \)$ indexed by a
$2 times 5$ rectangle. Let $U \, V$ be square matrices of sizes
$2 \, 5$, with all their entries and the $c_(i j)$ algebraically
independent over $bb(Q)$. Take $K = bb(Q) \( c \, U \, V \)$ and

$ D = K \[ x \, y \, z_0 \, dots.h \, z_(d - 1) \]_(\( x \, y \, z_0 \, dots.h \, z_(d - 1) \)) \, #h(2em) frak(m) = \( x \, y \, z_0 \, dots.h \, z_(d - 1) \) D . $

Put $X = x^d$, $Y = y^d$,
$H = X Y sum_(i = 0)^(d - 1) z_i x^i y^(d - 1 - i)$ and

$ W = U mat(delim: "(", X^2, Y^2, H, 0, 0; 0, 0, 0, X, Y) V \, #h(2em) N = "im" W tilde.eq I ⊕ \( X \, Y \) \, quad I = \( X^2 \, Y^2 \, H \) . $

In $D \/ I$ the class of $w = x^(2 d - 1) y^(2 d - 1)$ is nonzero, as
one sees by setting every $z_i$ to zero. It is killed by $x \, y$ and by
each $z_i$, since

$ x^(d - 1 - i) y^i H equiv z_i w med \( mod med \( x^(2 d) \, y^(2 d) \) \) . $

The Koszul resolution of $K$ over $D$ thus gives
$"Tor"_(d + 2)^D \( K \, D \/ I \) eq.not 0$. Dimension shifting yields
$"Tor"_(d + 1)^D \( K \, N \) eq.not 0$.

#pagebreak()
#set text(size:11.7pt)
== 3. A bound for every scalar span
<a-bound-for-every-scalar-span>
Put $L = "Frac" \( D \) \( theta \)$, where $theta^2 = 2$. The fraction
field is purely transcendental over $bb(Q)$, so this extension is
quadratic. Write $C = D \[ theta \] = D ⊕ theta D$. Denote conjugation
by a bar, and set $delta \( a + theta b \) = b$ for $a \, b in D$. Any
element of $C$ with nonzero residue in $K \( theta \)$ is a unit by the
norm formula.

There is an embedding of the rational function field
$F = bb(Q) \( b_(i j) \)$ in $L$ given by

$ b_(i j) mapsto c_(i j) + theta W_(i j) . $

Indeed, reducing any nonzero polynomial in these entries modulo
$frak(m) C$ gives its nonzero evaluation at the independent $c_(i j)$.
In particular $F subset C$ and every nonzero element of $F$ is a unit of
$C$.

#boxnote[#strong[Lemma.] The $D$-span in $L$ of any finite list from $F$ has
projective dimension at most one.]

#strong[Proof.] Apart from the zero list, we can divide the whole list
by a nonzero member. This gives an isomorphic module and ensures that
$1$ is in the list. Writing the resulting list as
$f_1 \, dots.h \, f_s$, its span equals $D ⊕ theta J$, where
$J = \( delta f_1 \, dots.h \, delta f_s \)$ in $D$.

Reorder to make $f_1 \, dots.h \, f_r$ a maximal algebraically
independent sublist over $bb(Q)$. These first $r$ coefficients generate
$J$. To see this, for each remaining $f$ clear denominators in its
separable minimal polynomial over $bb(Q) \( f_1 \, dots.h \, f_r \)$. We
obtain $P in bb(Q) \[ T_1 \, dots.h \, T_r \, Z \]$ with

$ P \( f_1 \, dots.h \, f_r \, f \) = 0 \, #h(2em) P_Z \( f_1 \, dots.h \, f_r \, f \) eq.not 0 . $

Subtract the conjugate equation, changing one argument at a time. The
coefficient of $f - overline(f)$ is the polynomial divided difference in
the last variable. Its residue is the residue of
$P_Z \( f_1 \, dots.h \, f_r \, f \)$, which is nonzero by the field
embedding above. It is therefore a unit. Since
$f - overline(f) = 2 theta delta f$, this puts $delta f$ in
$\( delta f_1 \, dots.h \, delta f_r \) C$. Contracting to $D$ gives the
assertion by the direct sum decomposition of $C$.

If $r lt.eq 2$ we are done. In the factorial domain $D$ a two-generated
ideal has a free relation module of rank at most one, by dividing out a
gcd. Suppose $r gt.eq 3$. Let $B_i$ be the $2 times 5$ matrix of first
partial derivatives of the rational function $f_i$ evaluated at $c$. The
$B_i$ for $1 lt.eq i lt.eq r$ are linearly independent over
$bb(Q) \( c \)$. Indeed, in characteristic zero a transcendence basis
extending this sublist has independent differentials. Equivalently, the
partial derivations with respect to that basis extend over the separable
algebraic extension and detect any linear relation among these
differentials.

Every $delta f_i$ belongs to $\( X \, Y \)$, and modulo
$frak(m) \( X \, Y \)$ it is $sum_(h,j) \( B_i \)_(h j) W_(h j)$.
This is just first-order expansion, since every $W_(h j)$ lies in
$\( X \, Y \)$ and all denominators are units. With $u$ the second
column of $U$ and $v_4 \, v_5$ the last two rows of $V$, its
coefficients on $X \, Y$ are

$ #scale(x: 120%, y: 120%)[\(] u^(upright(T)) B_i v_4^(upright(T)) \, med u^(upright(T)) B_i v_5^(upright(T)) #scale(x: 120%, y: 120%)[\)] . $

One of the two row projections of the span of the $B_i$ has dimension at
least two, since the joint map is injective and $r gt.eq 3$. Thus
contraction by the independent generic $u$ has rank at least two, as
witnessed by specializing $u$ to that coordinate vector. Pairing with
the independent generic rows $v_4 \, v_5$ retains rank two. These are
nonvanishing minor conditions over $bb(Q) \( c \)$, valid for every list
with the same $U \, V$. Nakayama's lemma gives $J = \( X \, Y \)$,
proving the lemma. $□$

#pagebreak()
#set text(size:11.8pt)
== 4. A ring of finite global dimension
<a-ring-of-finite-global-dimension>
Let $t = t_0$ and $t_k = t_(k + 1)^2$. Form the increasing union

$ cal(V) = union.big_(k gt.eq 0) L \[ t_k \]_(\( t_k \)) \, #h(2em) M = union.big_(k gt.eq 0) t_k L \[ t_k \]_(\( t_k \)) \, #h(2em) S_d = D + M subset cal(V) . $

The first ring is a countable valuation domain with residue field $L$
and maximal ideal $M$. Indeed every pair lies in a common discrete
valuation ring in this union, and all coefficient fields here are
countable. The residue map identifies $S_d \/ M$ with $D$. Write
$S = S_d$.

As an $S$-module, $M = union.big_k t_k S$, an increasing union of free
rank-one modules. For the reverse inclusion needed for this equality,
$t_k a = t_(k + 1) \( t_(k + 1) a \)$ with $t_(k + 1) a in M$ whenever
$a in cal(V)$. The telescope resolution (identity minus the transition
shift on a direct sum) gives $"pd"_S M lt.eq 1$, so $"pd"_S D lt.eq 2$.

We check the entire global dimension assertion. Every ideal of $cal(V)$
is an increasing countable union of principal ideals by countability and
total ordering. The same resolution bounds its projective dimension by
one. Hence $cal(V)$ has global dimension at most two, by Baer's criterion
applied after two injective steps. The regular local ring $D$ has global
dimension $d + 2$. Recall that restriction along a ring map
$B arrow.r B'$ increases projective dimension by at most $"pd"_B B'$, as
follows by restricting a projective resolution. Hence $D$-modules have
projective dimension at most $d + 4$ over $S$. The sequence
$0 arrow.r M arrow.r cal(V) arrow.r L arrow.r 0$ gives
$"pd"_S cal(V) lt.eq d + 4$, so $cal(V)$-modules have projective dimension
at most $d + 6$ over $S$.

For any $S$-module $Z$, the multiplication map
$M ⊗_S Z arrow.r Z$ has source a $cal(V)$-module and kernel
and cokernel killed by $M$. For the kernel use
$a sum_i m_i ⊗ z_i = a ⊗ sum_i m_i z_i$ for
$a in M$. The two short exact sequences through the image now give a
uniform finite bound on $"pd"_S Z$. Finally, $S = D ⊕ M$ is flat over
$D$, since $M$ is an $L$-vector space.

== 5. The specialization
<the-specialization>
Send the matrix $T$ over $A$ to

$ phi.alt_d \( T \) = t thin \[ thin 1_2 divides \( b_(i j) \) thin \] in S^(2 times 7) . $

Every ideal of $A$ is finitely generated. For a generating list with
some nonzero image, the evaluated elements are polynomials in $t$ with
coefficients in $F$. Divide them all by the smallest power of $t$
occurring among nonzero terms. The $S$-span of the normalized list in
$cal(V)$ is isomorphic to the original extended ideal. One normalized
element is a unit of $cal(V)$, so this span contains $M$ (multiply the
unit by elements of $M$). Its quotient by $M$ is the $D$-span of the
constant terms. The lemma gives projective dimension at most one over
$D$, hence at most three over $S$. Since $"pd"_S M lt.eq 1$, the
extended ideal has projective dimension at most three. The zero image is
harmless.

#pagebreak()
#set text(size:12.0pt)
== The column span
Likewise divide the column span by $t$. Its constant terms form exactly

$ D^2 + sum_(j = 1)^5 D \( b_(1 j) \, b_(2 j) \)^(upright(T)) = D^2 ⊕ theta N . $

Here the identity columns allow subtraction of the $c$-columns. Constant
elements give a $D$-linear section of the residue map on this span, so
$N$ is a $D$-direct summand. By Section 2, the column span has nonzero
Tor in degree $d + 1$ over $D$. Since $S$ is flat over $D$, an
$S$-projective resolution restricts to a $D$-flat resolution. Thus the
projective dimension over $S$ is at least $d + 1$.

== 6. One ring and one finitely presented module
<one-ring-and-one-finitely-presented-module>
Define the unital commutative ring

$ R = { \( a \, \( s_d \) \) in A times product_(d gt.eq 1) S_d : s_d = phi.alt_d \( a \) upright(" for all sufficiently large ") d } . $

Let $q : R arrow.r A$ be the first projection, split by the diagonal
map, and let $e_d$ be the idempotent supported only at $d$. Then
$ker q = ⊕_d e_d R$ is projective, so $"pd"_R A lt.eq 1$. Each
$e_d R$ is a ring factor isomorphic to $S_d$, so projective dimensions
of modules supported there agree over $S_d$ and $R$.

For any finitely generated ideal $J$ of $R$, choose a common cutoff for
its generators. Then $e_d J = q \( J \) S_d$ for all large $d$. Their
projective dimensions are bounded by three, and the finitely many
earlier ones have finite projective dimension by Section 4. Taking
direct sums of resolutions shows that $J ∩ ker q = ⊕_d e_d J$
has finite projective dimension. Also $q \( J \)$ has finite projective
dimension over $A$ by the Hilbert syzygy theorem over $bb(Z)$, hence
over $R$ by restriction. The exact sequence with these two outer terms
proves $"pd"_R J < oo$.

Finally take $P subset R^2$ to be the span of the seven columns of the
diagonal image of $T$. Each $e_d P$ is a direct summand of $P$ and has
projective dimension at least $d + 1$. Thus $P$ has infinite projective
dimension. The quotient $R^2 \/ P$ is finitely presented and has
infinite projective dimension by dimension shifting. This proves the
assertion. $□$

#horizontalrule
#set text(size:10pt)

The high-projective-dimension three-generator ideal in Section 2 is of
the classical Burch type. For background see
#link("https://arxiv.org/abs/1005.3361")[McCullough] and
#link("https://arxiv.org/abs/1101.3368")[Beder et al.]. The question and
the two regularity conditions are from
#link("https://mathoverflow.net/questions/327031")[Moret-Bailly's MathOverflow post].
