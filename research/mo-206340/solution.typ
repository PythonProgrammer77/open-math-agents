#set document(title: "Roots and stationary points over a field", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 206340* #h(1fr) ALGEBRA #h(0.7em) / #h(0.7em) POLYNOMIALS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-206340")[Left to Solve · mo-206340] #h(1fr) #context counter(page).display() / 2])
#set text(size:13.1pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Roots and stationary points over a field
<roots-and-stationary-points-over-a-field>
#link("https://mathoverflow.net/questions/206340")[An answer to MathOverflow 206340]
· PythonProgrammer77 with Codex

== 1. Bounds independent of the positions
<bounds-independent-of-the-positions>
Let $k$ be the dimension of the polynomials of degree at most $d$ that
vanish on $S$ and whose formal derivative vanishes on $T$. Write
$s = \| S \|$, $t = \| T \|$ and put

$ u = \| S inter T \| \, quad B = T \\ S \, quad b = t - u \, quad N = max \( 0 \, d + 1 - s - u \) . $

#theorem[#strong[Theorem.] Over every field,
$ max \( 0 \, N - b \) med lt.eq k med lt.eq N - min \( b \, floor.l N \/ 2 floor.r \) . $]

In particular $k = d + 1 - s - t$ if $d + 1 gt.eq s + 2 t - u$. For
disjoint sets this gives equality from $d = s + 2 t - 1$ on. For
$T subset.eq S$ we get $k = N$, including when the degree is too small
for a nonzero solution.

=== Extracting the prescribed zeros
<extracting-the-prescribed-zeros>
Take
$H = product_(a in S) \( X - a \) product_(a in S inter T) \( X - a \)$.
A root $a$ is a double root precisely when the derivative also vanishes
there, by expanding in $X - a$. Thus $H$ divides every solution. If
$N = 0$ we are done. Otherwise multiplication by $H$ identifies the
desired space with the polynomials $g$ of degree $< N$ satisfying, for
each $x in B$,

$ L_x \( g \) = g' \( x \) + w \( x \) g \( x \) = 0 \, #h(2em) w \( x \) = H' \( x \) \/ H \( x \) . $

The $b$ equations give the lower bound. For the upper one, take any
$q = min \( b \, floor.l N \/ 2 floor.r \)$ sites $A subset.eq B$. For
each $x in A$, use

$ g_x = \( X - x \) product_(y in A \\ { x }) \( X - y \)^2 . $

Its degree is $2 q - 1 < N$. At every other site in $A$ it has a double
zero. At $x$ its derivative is nonzero and its value is zero. Thus the
$q$ functionals map these tests to nonzero multiples of distinct
coordinate vectors. This works for arbitrary weights $w$ and proves the
claimed bound.

#pagebreak()
== 2. What the characteristic changes
<what-the-characteristic-changes>
=== A stronger bound by the Wronskian
<a-stronger-bound-by-the-wronskian>
In characteristic zero or characteristic $p gt.eq N$, we have

$ k \( N - k \) med gt.eq med b \( k - 1 \) . $

For example if $b > 2 \( N - 2 \)$ then $k lt.eq 1$ under this
characteristic assumption. Indeed for $k gt.eq 2$ we have
$k \/ \( k - 1 \) lt.eq 2$.

For the proof take $k > 0$. Choose a basis of the reduced solution space
with distinct degrees $e_1 < dots.h < e_k < N$ by elimination. Form the
Wronskian with derivative orders $0 \, dots.h \, k - 1$. Its top
coefficient at degree $sum e_i - binom(k, 2)$ is the product of leading
coefficients times the Vandermonde in the $e_i$, since the falling
factorials are monic of successive degrees. This is nonzero in the
stated characteristics. Since the $e_i$ are distinct, the degree is at
most $k \( N - k \)$.

At any $x in B$ we can instead eliminate in increasing powers of $X - x$
to obtain distinct vanishing orders. Order one is impossible by
$L_x \( g \) = 0$. The sum of the orders is at least
$0 + 2 + dots.h + k$ (zero for $k = 1$). Each determinant term loses at
most $binom(k, 2)$ orders through differentiation. Hence the Wronskian
has order at least $k - 1$ there. Changing basis only multiplies it by a
nonzero scalar. Adding over $B$ proves the inequality.

=== An exact formula in characteristic two
<an-exact-formula-in-characteristic-two>
Let $e = floor.l d \/ 2 floor.r + 1$ and $o = d + 1 - e$. If
$s lt.eq e$, then

$ k = e - s + max \( 0 \, o - t \) . $

Write $f = E \( X^2 \) + X O \( X^2 \)$, with $deg E < e$ and
$deg O < o$. Then $f' = O \( X^2 \)$. Squaring is injective, so the $t$
derivative equations leave $max \( 0 \, o - t \)$ parameters in $O$. For
every such choice, interpolation of $E$ at the $s$ squared points is
possible and leaves $e - s$ parameters. In particular, taking $S$ empty
shows that the universal upper bound can be attained even with
arbitrarily many derivative sites over an infinite field.

=== Why positions matter
<why-positions-matter>
Over the rationals take $d = 2$ and $S = { - 1 \, 1 }$. The only
candidates are multiples of $X^2 - 1$. We get $k = 1$ for $T = { 0 }$
and $k = 0$ for $T = { 2 }$, with identical sizes and no overlap.
