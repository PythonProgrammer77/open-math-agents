#set document(title: "Real singular points of sparse plane curves", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 210195* #h(1fr) REAL ALGEBRAIC GEOMETRY #h(0.7em) / #h(0.7em) FEWNOMIALS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-210195")[Left to Solve · mo-210195] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Real singular points of sparse plane curves
<real-singular-points-of-sparse-plane-curves>
An answer to
#link("https://mathoverflow.net/questions/210195")[Ben's MathOverflow question 210195]
· PythonProgrammer77 with Codex

#theorem[#strong[Theorem.] For integers $m > k gt.eq 2$, nonzero real $a \, b$
and any real polynomial $p$ of total degree at most $k$, the curve
$ f \( x \, y \) = a x^m + b y^m + p \( x \, y \) = 0 $ has at most
$2 k^2$ distinct real singular points. In particular $x^100 + y^100 + p$
with an arbitrary quartic or lower perturbation has at most #strong[32].
No genericity condition on the coefficients is required.]

== 1. Remove the high powers
<remove-the-high-powers>
A singular point means an affine point satisfying $f = f_x = f_y = 0$.
Such a point lies on the auxiliary curve
$ H = x f_x + y f_y - m f = x p_x + y p_y - m p = 0 . $ This has degree
at most $k$. On the homogeneous part of $p$ of degree $j$, the operator
on the right multiplies by $j - m$. Thus $H$ is identically zero only
for $p = 0$, when just the origin is singular. A nonzero constant $H$
permits no singular points.

Take the distinct real irreducible factors $g$ of a nonconstant $H$. We
will bound the contribution from a factor of degree $d$ by
$d \( d + k \)$. Multiple factors can be ignored. Overcounting
intersections is harmless.

#strong[Choosing a derivative.] The leading forms of $f_x$ and $f_y$ are
nonzero multiples of $x^(m - 1)$ and $y^(m - 1)$. They have no common
factor, so neither do the derivatives. Choose $u$ from $x \, y$ so that
$g$ divides neither $u$ nor $f_u$. This is possible also for a
coordinate line, by choosing the other coordinate. Write $v$ for the
remaining coordinate, $h = p_u$, and $A$ for $a$ or $b$ accordingly.

On $g = 0$ away from $u = 0$, every target point satisfies
$ R = h / u^(m - 1) = - m A . $ Here and below, a target is a real
singular point of $f$ lying on this factor. There are only finitely many
such targets since $g$ does not divide $f_u$. The derivative of $R$
along $\( g_v \, - g_u \)$ equals $J \/ u^m$, where
$ J = #scale(x: 120%, y: 120%)[\(] u h_u - \( m - 1 \) h #scale(x: 120%, y: 120%)[\)] g_v - u h_v g_u \, #h(2em) deg J lt.eq d + k - 2 . $
The large exponent has disappeared from the degree bound.

#pagebreak()
#set text(size:12.85pt)
== 2. Count the level crossings
<count-the-level-crossings>
If $g$ has no smooth real affine point off $u = 0$, its real points are
covered by its singular locus and the line $u = 0$. Bézout with a
nonzero partial derivative of $g$ and with $u$ gives at most
$d \( d - 1 \) + d$ points. Real coprime polynomials have no common
complex component, since any common nonreal factor would bring along its
conjugate.

Otherwise $g$ is absolutely irreducible. Indeed, a real irreducible
polynomial that splits over $bb(C)$ is a product of conjugate factors up
to scale, and every real zero would be singular. If $g$ divides $J$,
then $R$ is constant on a smooth real arc off $u = 0$. For this constant
$c$, Bézout forces $g$ to divide $h - c u^(m - 1)$. Since $g$ does not
divide $f_u$, we have $c eq.not - m A$. Only the at most $d$ points on
$u = 0$ can contribute. Hence assume $g$ does not divide $J$.

#strong[Separate the branches.] Normalize the projective closure of
$g = 0$ over $bb(R)$. Its smooth projective model has real locus a
finite disjoint union of circles, by compactness and the classification
of one-dimensional manifolds. A degree-$e$ form not vanishing
identically on the curve has at most $d e$ distinct zeros on the complex
normalization. Indeed, divide the form by the $e$-th power of a general
linear form avoiding its zeros. The resulting meromorphic function has
at most $d e$ poles with multiplicity, by a general line section, hence
as many zeros with multiplicity. This counts separate lifts even when
they have the same image.

Delete the real lifts of $u = 0$ and of the line at infinity. These
remove at most $2 d$ points, producing at most $2 d$ open intervals in
addition to any uncut circles. For each target with a remaining real
lift, mark one such lift. Between successive marks Rolle's theorem gives
a critical point of $R$, counting cyclically on a circle, even with just
one mark. On an interval with $q$ marks this accounts for at least
$q - 1$ critical points. On an uncut circle with $q > 0$ marks it
accounts for at least $q$. Thus the number of marks is at most $2 d$
plus the number of these critical points. Each critical point lies over
$J = 0$ by the derivative computation at a smooth image, or because both
partials of $g$ vanish at a singular image.

#strong[Account for omitted points.] A target on $u = 0$ has $h = 0$ by
$f_u = 0$, hence $J = 0$. A target off that line with no real lift must
be singular on $g$, since normalization is an isomorphism over smooth
points. It too has $J = 0$. For each omitted target take one complex
lift. These are distinct and disjoint from the critical points just
counted. All together there are at most $d \( d + k - 2 \)$ lifts over
$J = 0$. The total is at most $2 d + d \( d + k - 2 \) = d \( d + k \)$.

Finally $sum d lt.eq k$, so $sum d \( d + k \) lt.eq 2 k^2$. This proves
the theorem.

#pagebreak()
#set text(size:13.05pt)
== 3. A general bound by number of terms
<a-general-bound-by-number-of-terms>
Without a finiteness qualification even three terms can give infinitely
many real singular points. For instance $\( x - 1 \)^2$ has an entire
singular line. For a nonzero polynomial with $t$ monomials the
#strong[isolated] real singular points admit a bound depending only on
$t$. This covers all real singular points whenever they form a finite
set.

Let $B = t \( t + 1 \) \/ 2$. In each open quadrant the singular locus
is exactly the zero set of $ S = f^2 + \( x f_x \)^2 + \( y f_y \)^2 . $
The two logarithmic derivatives use only exponents already present in
$f$. Hence $S$ has at most $B$ monomials, one possible exponent per
unordered pair with repetition. Reflections send the quadrant to the
positive orthant without increasing that count.

An isolated zero forms a connected component.
#link("https://mate.dm.uba.ar/~perrucci/Some_bounds_comp_sparse.pdf#page=3")[Perrucci's Theorem 2]
bounds the number of components in the positive orthant, including for
singular zero sets. In two variables the bound is
$3^(B - 1) 2^(1 + \( B - 1 \) \( B - 2 \) \/ 2)$.

On each of the four open coordinate rays, either all three restrictions
of $f \, f_x \, f_y$ vanish identically, in which case no point of the
ray is isolated, or one is a nonzero polynomial with at most $t$ terms.
Descartes' rule of signs after parametrizing the ray gives at most
$t - 1$ positive zeros. Allowing the origin as well gives the
degree-independent bound
$ 4 dot.op 3^(B - 1) 2^(1 + \( B - 1 \) \( B - 2 \) \/ 2) + 4 \( t - 1 \) + 1 . $
The smaller bound on the first page exploits the positions of the high
powers in addition to sparsity. Neither bound is claimed sharp.

#horizontalrule
#set text(size:11.6pt)

#strong[References.] Daniel Perrucci,
#link("https://mate.dm.uba.ar/~perrucci/Some_bounds_comp_sparse.pdf")[Some Bounds for the Number of Components of Real Zero Sets of Sparse Polynomials],
Theorem 2. For smooth projective models of curves, see
#link("https://stacks.math.columbia.edu/tag/0BXX")[The Stacks Project, Section 53.2].

#strong[Verification.] The accompanying Lean file checks the algebraic
reduction, degree bounds, tangential numerator identity and numerical
summation. The geometric argument on page two and the application of the
fewnomial theorem on this page are mathematical proofs in prose.
