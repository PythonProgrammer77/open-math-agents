#set document(title: "Minimum degree for scattered partial derivatives", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 357689* #h(1fr) ALGEBRA #h(0.7em) / #h(0.7em) INTERPOLATION
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-357689")[Left to Solve · mo-357689] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.55pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Minimum degree for scattered partial derivatives
<minimum-degree-for-scattered-partial-derivatives>
#link("https://mathoverflow.net/questions/357689")[An answer to MathOverflow 357689]
· PythonProgrammer77 with Codex

== 1. What determines the minimum?
<what-determines-the-minimum>
Write $L_i P = partial^(alpha_i) P \( p_i \)$, using ordinary
derivatives and distinct pairs $\( alpha_i \, p_i \)$. We seek the least
total degree allowing #strong[every] vector of data.

#theorem[#strong[Answer.] The orders alone do not determine this minimum. Even
over the rationals, prescribe $P \( - 1 \) \, P \( 1 \) \, P' \( t \)$.
At $t = 2$ the answer is 2. At $t = 0$ it is 3. All three sites are
distinct in each example.]

Indeed, start with the line through the two values. Adding a multiple of
$X^2 - 1$ changes the derivative at 2 arbitrarily. A linear polynomial
cannot fit arbitrary triples. At zero every quadratic satisfies
$2 P' \( 0 \) = P \( 1 \) - P \( - 1 \)$, and adding a multiple of
$X^3 - X$ allows an arbitrary derivative there without changing the
endpoint values.

=== Existence over any field
<existence-over-any-field>
In positive characteristic $p$, if some coordinate of some $alpha_i$ is
at least $p$, that entire functional vanishes. Arbitrary interpolation
is then impossible. Otherwise, including in characteristic zero, every
$alpha_i ! = product_j alpha_(i j) !$ is a unit. At a single point the
least degree is exactly $max_i \| alpha_i \|$ by using translated
monomials, even if the orders have gaps. Empty data have minimum zero.

For each distinct site $a$ put $h_a = 1 + max_(p_i = a) \| alpha_i \|$.
For nonempty data a sufficient degree is

$ B = sum_a h_a - 1 . $

For each $b eq.not a$, choose an affine form vanishing at $b$ and equal
to one at $a$, using a coordinate where they differ. Multiply their
$h_b$-th powers to get $Q_a$. In coordinates centered at $a$, take $R_a$
to be the truncation below degree $h_a$ of

$ Q_a^(- 1) sum_(p_i = a) frac(v_i, alpha_i !) \( X - a \)^(alpha_i) . $

The local inverse exists since the constant term is one. Then $Q_a R_a$
has degree at most $B$, gives the requested derivatives there and
vanishes to the required orders elsewhere. Sum over $a$.

#pagebreak()
== 2. The exact degree from finite polynomials
<the-exact-degree-from-finite-polynomials>
Assume interpolation is possible. We give a formula and a terminating
construction using ordinary generating functions. Define

$ D_i \( z \) = product_j \( 1 - p_(i j) z_j \)^(alpha_(i j) + 1) \, #h(2em) G_i \( z \) = alpha_i ! thin z^(alpha_i) product_(ell eq.not i) D_ell \( z \) . $

For a nonzero polynomial or series let $nu$ be its least total degree
with nonzero coefficient. For nonempty data the answer is

$ d_(*) = max_(lambda in K^m \\ { 0 }) nu (sum_i lambda_i G_i) . $

Indeed the binomial expansion, valid also after reduction modulo a
prime, gives

$ sum_beta L_i \( X^beta \) z^beta = frac(alpha_i ! thin z^(alpha_i), D_i \( z \)) . $

A linear combination of the $L_i$ kills all monomials up to degree $d$
exactly when its series has no terms through $d$. Multiplying by
$product_i D_i$, a unit with constant term one, preserves this property.
By Section 1 the $L_i$ are independent, so no nontrivial combination of
the $G_i$ vanishes. Failure of interpolation in degree $d$ is equivalent
to the existence of a nonzero functional on the data space annihilating
the image. This proves the formula.

=== Computing the maximum and a polynomial
<computing-the-maximum-and-a-polynomial>
Order monomials by degree, breaking ties lexicographically. Among active
rows $G_i$ take the first monomial occurring anywhere, select one row
containing it, and clear that coefficient from all other active rows.
Set aside the selected row and repeat. The $m$ pivot monomials have
strictly increasing positions. The earliest pivot used in any nonzero
combination survives. Hence the #strong[last pivot degree] is exactly
$d_(*)$.

Record the row operations including swaps as $E$. At each pivot the
corresponding transformed series has the same first term as its
transformed polynomial. The matrix of the original $L_i$ on the pivot
monomials therefore becomes upper triangular with nonzero diagonal after
applying $E$. Back substitution with right side $E v$ constructs an
interpolant using these monomials alone.

#pagebreak()
== 3. If the degree must work for every placement
<if-the-degree-must-work-for-every-placement>
One can instead ask for the smallest degree guaranteed by the orders,
the field and the number of variables, uniformly over all allowed
placements. Here is a finite system of polynomial equations defining
that answer without specifying points. Assume a placement exists and all
the factorials are units.

For each $0 lt.eq d < U = sum_i \( 1 + \| alpha_i \| \) - 1$, take the
coordinates of the $p_i$ and the weights $lambda_i$ as indeterminates.
Impose

$ \[ z^beta \] sum_i lambda_i G_i = 0 #h(2em) \( \| beta \| lt.eq d \) . $

Add auxiliary variables with $sum_i r_i lambda_i = 1$. For every pair
$i < k$ with equal multi-indices require

$ sum_j s_(i k j) \( p_(i j) - p_(k j) \) = 1 $

using fresh variables for that pair. These extra equations enforce
exactly the nonzero weight vector and distinct-pair conditions over $K$.

A $K$-solution witnesses a placement where degree $d$ fails, by Section
\2. Conversely every such failure gives a solution. Section 1 shows $U$
always works. The minimum uniform degree is therefore #strong[one plus
the largest feasible index], with largest index $- 1$ if none succeeds.
The empty list has degree zero.

This is an exact finite characterization over arbitrary fields. For
finite fields it gives a decision procedure by enumeration. Over
algebraically closed fields with effective arithmetic one can test
whether each ideal contains one by a Gröbner basis, using the weak
Nullstellensatz. Over a general field the feasibility step is a rational
point question. The fixed-placement construction of Section 2 needs only
field operations and zero tests.

=== Context
<context>
Elimination by degree for multivariate interpolation is classical. See
C. de Boor,
#link("https://ftp.cs.wisc.edu/Approx/polintelim.pdf")[Gauss elimination by segments and multivariate polynomial interpolation].
The ordinary generating functions above keep all coefficients meaningful
in positive characteristic. In particular, no division by the factorials
of the test monomials is needed.
