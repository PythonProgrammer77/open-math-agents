#set document(title: "A regular commutative ring with a finitely presented module of infinite projective dimension", author: "PythonProgrammer77")
#let ink = rgb("#172b3b")
#let blue = rgb("#006c70")
#set page(paper: "us-letter", margin: (left: 0.88in, right: 0.88in, top: 0.82in, bottom: 0.78in),
  header: [#set text(font:"DejaVu Sans",size:8.2pt,fill:blue)
    *MO 327031* #h(1fr) COMMUTATIVE ALGEBRA #h(0.7em) / #h(0.7em) 25 DEC 2026
    #v(3pt)#line(length: 100%, stroke: 0.6pt + blue)],
  footer: [#set text(font:"DejaVu Sans",size:8pt,fill:ink)
    #line(length: 100%, stroke: 0.4pt + luma(200))
    #link("https://github.com/lefttosolve2/open-math-agents/pull/371305")[Left to Solve · mo-327031] #h(1fr) Proof #h(1em) #context counter(page).display() / 4])

#set text(size: 12.85pt,fill:ink)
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
#link("https://github.com/lefttosolve2/open-math-agents/pull/371305")[Lean proof]

#boxnote[#strong[Theorem.] There is a commutative ring $R$ in which every
finitely generated ideal has finite projective dimension, together with
a map $R^7 arrow.r R^2$ whose cokernel has infinite projective
dimension.]

== 1. The construction in outline
<the-construction-in-outline>
We build a sequence of rings $S_n$ and specialize a fixed matrix over a
polynomial ring $A$ to each one. Every finitely generated ideal of $S_n$
has finite projective dimension. Every ideal extended from $A$ has
projective dimension at most two, uniformly in $n$. Yet the column span
of the specialized matrix has projective dimension greater than $n$.

The key is a rank-one shift of a matrix of independent variables. It
detects every nonconstant ratio of polynomials. A perturbation that
vanishes in the residue field preserves this detection property, while a
row operation on the matrix recovers the perturbation itself. We put an
ideal of large projective dimension in that perturbation.

At the end we combine the specializations into one ring. A finite list
of ideal generators shares an eventual cutoff, so the uniform bound
controls its whole tail. The seven columns of the matrix still see every
individual factor.

== 2. The three-generator ideal
<the-three-generator-ideal>
Fix $n gt.eq 0$. Let $C = \( c_(i j) \)$ be a $2 times 5$ matrix and
$v = \( v_1 \, dots.h \, v_5 \)$ a row. Let
$K = bb(Q) \( c_(i j) \, u \, v_j \)$, with all sixteen parameters
algebraically independent. Set

$ D = K \[ x \, y \, z_0 \, dots.h \, z_n \]_(\( x \, y \, z_0 \, dots.h \, z_n \)) \, $

$ H = sum_(i = 0)^n z_i x^(i + 2) y^(n - i + 2) \, quad I = \( H \, x^(n + 3) \, y^(n + 3) \) . $

Write $frak(m)$ for the maximal ideal of $D$. In $D \/ I$ the class of
$w = x^(n + 2) y^(n + 2)$ survives, as one sees by setting every $z_i$
to zero. It is killed by $x \, y$ and by each $z_i$, since

$ x^(n - i) y^i H equiv z_i w med \( mod med \( x^(n + 3) \, y^(n + 3) \) \) . $

Indeed, summands with index above $i$ have too high an $x$-exponent, and
those below $i$ have too high a $y$-exponent. The Koszul resolution of
$K$ on the $n + 3$ variables therefore gives
$"Tor"_(n + 3)^D \( K \, D \/ I \) eq.not 0$. Dimension shifting gives
$"pd"_D I gt.eq n + 2$.

#pagebreak()
#set text(size:13.1pt)
== 3. Why a rank-one shift suffices
<why-a-rank-one-shift-suffices>
Put $a = \( H \, x^(n + 3) \, y^(n + 3) \, 0 \, 0 \)$ and define
matrices over $D$ by

$ W_0 = vec(u v, v) \, quad W = vec(a + u v, v) \, quad B = C + W . $

Let $P = bb(Q) \[ b_(i j) \]$ be the polynomial ring on a $2 times 5$
rectangle. Any nonzero $f in P$ evaluates to units at $C$ and $B$.
Indeed its residues are $f \( C \)$ and $f \( C + W_0 \)$, since every
entry of $a$ belongs to $frak(m)$. Setting $v = 0$ in this polynomial
shows it is nonzero.

#boxnote[#strong[Key lemma.] For $f \, g in P$ with $f eq.not 0$, the element
$Delta = f \( C \) g \( B \) - g \( C \) f \( B \)$ is either zero or a
unit in $D$.]

#strong[Proof.] Suppose its residue vanishes. Algebraic independence
gives a polynomial identity asserting that $g \/ f$ is invariant under
adding any pair of rows $\( u v \, v \)$. Interpret the identity after
cross-multiplication. In particular one can move vertically by
$\( 0 \, v \)$ or diagonally by $\( v \, v \)$.

Choose a rational matrix $p = \( p_1 \, p_2 \)$ with
$f \( p \) eq.not 0$. Treat $q = \( q_1 \, q_2 \)$ as a matrix of
indeterminates. Move first from $p$ to
$m = \( p_1 \, q_2 - q_1 + p_1 \)$ and then to $q$. The first move is
vertical and the second diagonal. Adding $f \( q \)$ times the first
cross-multiplied identity to $f \( p \)$ times the second gives

$ f \( m \) #scale(x: 120%, y: 120%)[\(] f \( p \) g \( q \) - g \( p \) f \( q \) #scale(x: 120%, y: 120%)[\)] = 0 . $

The polynomial $f \( m \)$ is nonzero because it specializes to
$f \( p \)$ at $q = p$. Cancellation gives
$g = \( g \( p \) \/ f \( p \) \) f$. This identity holds at the
deformed matrix $B$ as well, so $Delta = 0$. If the residue is nonzero,
$Delta$ is a unit by locality. $□$

#strong[Consequence for scalars.] The $D$-span of any list of pairs
$\( f_i \( C \) \, f_i \( B \) \)$ is free. If some $f_k$ is nonzero and
a minor with that column is a unit, the span is $D^2$. Otherwise every
minor with that column is zero. Its first coordinate is a unit, so this
column alone freely generates the span. The all-zero list gives the zero
module.

#strong[Consequence for columns.] The column span $N$ of $W$ contains a
copy of $I$ as a summand. Subtract $u$ times row two from row one. The
resulting rows are $a \, v$. The fourth column generates $0 times D$
because $v_4$ is a unit. Thus the transformed span equals $I times D$.

#pagebreak()
#set text(size:12.25pt)
== 4. The ring of pairs of series
<the-ring-of-pairs-of-series>
Let $E = "Frac" D$. Let $T$ consist of Hahn series over $E$ with
well-ordered support in the nonnegative rationals, with monomials $t^r$.
Write $rho$ for the constant term and $frak(p) = ker rho$. The least
exponent gives a valuation. In particular $f | g$ whenever the
order of $f$ is at most that of $g$, with order $+ oo$ for zero. Define

$ S = S_n = { \( f \, g \) in T^2 : rho \( f \) = rho \( g \) in D } \, quad M = frak(p) times frak(p) . $

The map $S arrow.r D$ taking the common constant term has a section
given by diagonal constants. We use two inequalities,

$ "pd"_S D lt.eq 2 \, quad "pd"_D S lt.eq 1 . $

For the first, $M$ is the increasing union of the free principal
$S$-modules generated by $\( t^(1 \/ k) \, t^(1 \/ k) \)$, for
$k gt.eq 1$. For any given pair of positive orders, division by a
sufficiently small common power still leaves both orders positive. An
increasing countable union of projectives has projective dimension at
most one. The resolution uses two copies of their direct sum, with map
the identity minus the shift induced by the inclusions. Its injectivity
and cokernel description follow by comparing the finitely many
components. Apply this to $M$ and use $S \/ M = D$.

For the second, $S = D ⊕ M$ over $D$, and $M$ is an $E$-vector space.
The domain $D$ is countable. Enumerating its nonzero elements and using
successive products as denominators expresses $E$ as an increasing
countable union of free rank-one $D$-modules. The same resolution and
direct sums give the second bound.

Recall that restriction along $U arrow.r V$ gives
$"pd"_U L lt.eq "pd"_U V + "pd"_V L$ for any $V$-module $L$. This
follows by restricting a projective resolution, since each projective
term is a summand of a free module.

== 5. Normalizing ideals
<normalizing-ideals>
Take a finite list of generators of an ideal of $S$. In each coordinate
separately choose a nonzero entry of smallest order and divide that
coordinate of every generator by it. For an identically zero coordinate
use divisor one. Multiplication back is injective, so the normalized
$S$-span $L subset T^2$ is isomorphic to the ideal.

Reducing both coordinates gives the $D$-span $L_0 subset E^2$ of the
reduced generators. The kernel is the part of $M$ supported on the
nonzero coordinates of the list. Indeed, each such coordinate has a
normalized generator that is a unit there. To obtain any prescribed
positive-order entry there alone, multiply this generator by the
corresponding positive-order quotient supported on that coordinate. This
kernel is a summand of $M$, hence has projective dimension at most one
over $S$.

The ring $D$ has global dimension at most $n + 3$ by Hilbert syzygy and
localization. Restriction along $S arrow.r D$ and the short exact
sequence for $L$ give

$ "pd"_S L lt.eq max { 1 \, 2 + "pd"_D L_0 } . $

In particular every finitely generated ideal of $S$ has finite
projective dimension.

#pagebreak()
#set text(size:11.45pt)
== 6. One specialization for all ideals
<one-specialization-for-all-ideals>
Let $A = bb(Q) \[ tau \, X_(i j) \]$ and let
$F = \[ tau 1_2 | X \]$ be the matrix with a scalar identity block
and five further columns. Define $phi.alt_n : A arrow.r S_n$ by

$ tau mapsto \( t \, t \) \, quad X_(i j) mapsto \( t c_(i j) \, t B_(i j) \) . $

Every ideal $J$ of $A$ has a finite generating list. In each generator
substitute $tau = T_0$ and $X_(i j) = T_0 b_(i j)$, obtaining a
polynomial in $T_0$ with coefficients in $P$. Ignore the trivial
all-zero case. Divide the list by the smallest power of $T_0$ occurring
in any nonzero term. The constant coefficient list $f_i in P$ now
contains a nonzero member.

Evaluating in the two series coordinates gives a normalization of $J S$
by a common power of $t$. At least one generator is a unit in both
coordinates of $T^2$. Thus the kernel above is all of $M$. The reduced
span is generated by $\( f_i \( C \) \, f_i \( B \) \)$, so Section 3
makes it free over $D$. Consequently $"pd"_S \( J S \) lt.eq 2$ for
every $J$ and every $n$.

== 7. The column module
<the-column-module>
Let $P_n$ be the column span of $phi.alt_n \( F \)$. Divide the columns
by $t$ in both coordinates. This again preserves the isomorphism type
over $S$. All normalized columns are constant. The image under taking
constant terms is therefore a $D$-linear retract, with section given by
constant series. That image in $D^2 times D^2$ is

$ { \( d \, d + w \) : d in D^2 \, med w in N } . $

Indeed the identity columns supply all diagonal vectors, and subtracting
the diagonal $C$-columns leaves precisely the columns of $W$ in the
second component. Thus $I$ is a $D$-summand of $P_n$. Restriction along
$D arrow.r S$ now gives

$ n + 2 lt.eq "pd"_D I lt.eq "pd"_D P_n lt.eq 1 + "pd"_(S_n) P_n . $

== 8. One ring and one finite presentation
<one-ring-and-one-finite-presentation>
Form the unital commutative ring

$ R = { \( a \, \( s_n \) \) in A times product_(n gt.eq 0) S_n : s_n = phi.alt_n \( a \) upright(" for all large ") n } . $

The projection $q : R arrow.r A$ splits by the diagonal map. Let $e_n$
be the idempotent supported at $n$ alone. Then $ker q = ⊕_n e_n R$
is projective, so $"pd"_R A lt.eq 1$. Each $S_n = e_n R$ is a ring
factor. Projective dimension for a module supported there is the same
over $S_n$ and $R$, by the product decomposition.

For a finitely generated ideal $J$ of $R$, its generators share an
eventual cutoff. Hence $e_n J = q \( J \) S_n$ for all large $n$. These
modules have projective dimension at most two. Each of the finitely many
other ones has finite projective dimension by Section 5. Thus
$J ∩ ker q = ⊕_n e_n J$ has finite projective dimension, by
direct sums of resolutions. So does $q \( J \)$ by Hilbert syzygy over
$A$ and restriction to $R$. The exact sequence with these two outer
terms proves $"pd"_R J < oo$.

Finally take the diagonal image of $F$ over $R$, with column span $P_R$.
Each $e_n P_R = P_n$ is a direct summand, with projective dimension at
least $n + 1$. Thus $P_R$ has infinite projective dimension. The
cokernel $R^2 \/ P_R$ is finitely presented by the seven columns and has
infinite projective dimension by dimension shifting.
$□$

#horizontalrule
#set text(size:10.5pt)

The ideal in Section 2 is of Burch type. See
#link("https://arxiv.org/abs/1005.3361")[McCullough] and
#link("https://arxiv.org/abs/1101.3368")[Beder et al.] for background.
The
#link("https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-327031.lean")[formal statement]
uses the two regularity conditions from
#link("https://mathoverflow.net/questions/327031")[Moret-Bailly's question].
