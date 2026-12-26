#set document(title: "Six visible segments in a lattice parallelogram", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 87915* #h(1fr) GEOMETRY #h(0.7em) / #h(0.7em) LATTICE POLYGONS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-87915")[Left to Solve · mo-87915] #h(1fr) #context counter(page).display() / 2])
#set text(size:13.1pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Six visible segments in a lattice parallelogram
<six-visible-segments-in-a-lattice-parallelogram>
#link("https://mathoverflow.net/questions/87915")[An answer to MathOverflow 87915]
· PythonProgrammer77 with Codex

== 1. An area enumerator
<an-area-enumerator>
Call two lattice points visible to one another if the open segment
between them contains no lattice point. Choose a lattice parallelogram,
mark one corner and order the two incident edges positively. Identify
the marked shapes under translations by lattice vectors and
determinant-one integral linear maps.

#theorem[#strong[Theorem.] For every positive odd $n$, the number of such shapes
of area $n$ with all four vertices pairwise visible is
$ P \( n \) = n product_(p divides n \, med p med upright("prime")) (1 - 3 / p) . $]

In particular, visibility is required on #strong[both diagonals], as
well as on the four sides. Other lattice points in the interior of the
parallelogram are allowed.

=== Normal form
<normal-form>
Translate the corner to the origin. Write $u = \( x \, y \)$ and $v$ for
the two ordered edge vectors. A segment is visible exactly when the
coordinates of its displacement have gcd one. Indeed, dividing by a
common factor gives an interior lattice point, and for coprime
coordinates a Bézout combination forces every scalar producing integral
coordinates to be integral.

Choose $a \, b$ such that $a x + b y = 1$. The matrix with rows
$\( a \, b \)$ and $\( - y \, x \)$ has determinant one and sends the
edges to

$ u' = \( 1 \, 0 \) \, #h(2em) v' = \( t \, n \) . $

The second coordinate follows from the area. Every determinant-one
integral matrix fixing $\( 1 \, 0 \)$ is a shear
$\( r \, s \) mapsto \( r + j s \, s \)$ for an integer $j$. Hence two
marked normal forms are equivalent exactly when their $t$ values agree
modulo $n$.

The six segments give just four displacements up to sign, namely
$u' \, v' \, v' - u' \, v' + u'$. The first is already primitive. The
remaining three give exactly the conditions

$ gcd \( t \, n \) = gcd \( t - 1 \, n \) = gcd \( t + 1 \, n \) = 1 . $

#pagebreak()
== 2. Counting and forgetting the markings
<counting-and-forgetting-the-markings>
For each prime $p$ dividing $n$, precisely three distinct residues are
forbidden since $p$ is odd. Put $r = product_(p divides n) p$. The
Chinese remainder theorem identifies the permitted choices modulo $r$
with a product of sets of sizes $p - 3$. Each choice lifts in exactly
$n \/ r$ ways modulo $n$. This proves the formula, including the empty
product at $n = 1$.

The geometry also explains the exceptional primes. Modulo 2 pairwise
visibility would require $t$ to avoid both residues. Modulo 3 it would
have to avoid all three. In either case no such shape exists.

=== Unmarked shapes
<unmarked-shapes>
Now allow all affine lattice automorphisms, including reflections, and
forget the marking. For odd $n > 1$ the resulting count is

$ frac(P \( n \) + R \( n \), 4) \, #h(2em) R \( n \) = \# { s med mod med n : s^2 equiv - 1 med \( mod med n \) } . $

In fact, the slope is characterized intrinsically by
$v equiv t u med \( mod med n bb(Z)^2 \)$, with uniqueness by
primitivity of $u$. The two edges may be independently reversed by
changing corners, and they may be swapped. A reversal of one edge
negates the slope, and interchanging the edges inverts it. These
operations account for all choices of a corner and an ordering.
Normalization for either orientation is possible now that reflections
are allowed.

Apply orbit counting to the four operations
$t \, - t \, t^(- 1) \, - t^(- 1)$. Negation fixes no unit because $n$
is odd and bigger than one. Inversion fixes no admissible slope since
$t^2 = 1$ modulo any odd prime would give $t = plus.minus 1$ there. The
final operation fixes precisely the roots of $t^2 = - 1$, all
automatically admissible for odd $n$. This proves the second count. For
$n = 1$ there is one shape.

=== Example
<example>
At area five, the marked slopes are $2$ and $3$. Negation interchanges
them and the two unmarked shapes coincide. At area seven, the four
slopes $2 \, 3 \, 4 \, 5$ also give a single unmarked shape.
