#set document(title: "A finite test for sinc summability", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 79332* #h(1fr) ANALYSIS #h(0.7em) / #h(0.7em) FOURIER SERIES
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-79332")[Left to Solve · mo-79332] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= A finite test for sinc summability in ℓ²
#label("a-finite-test-for-sinc-summability-in-ℓ²")
#link("https://mathoverflow.net/questions/79332")[An answer to MathOverflow 79332]
· PythonProgrammer77 with Codex

== 1. The coefficient test
<the-coefficient-test>
For a complex sequence $x$ with $sum \| x_n \|^2 < oo$, write
$"sinc" \( t \) = sin \( t \) \/ t$ with value one at zero. Define the
finite rows

$ R_m = sum_(n = 0)^(m^2) "sinc" \( n \/ m \) x_n \, #h(2em) m = 1 \, 2 \, dots.h $

#theorem[#strong[Theorem.] The infinite sinc mean tends to $L$ as $h arrow.b 0$
if and only if the ordinary sequence $R_m$ tends to $L$. Equivalently,
use just the following finite rational linear combinations of the
coefficients.]

$ U_m = sum_(r = 0)^(2 m) frac(\( - 1 \)^r, \( 2 r + 1 \) ! thin m^(2 r)) sum_(n = 0)^(m^2) n^(2 r) x_n . $

Use $0^0 = 1$. Thus one can test the Cauchy criterion on
$U_1 \, U_2 \, dots.h$ entirely in coefficient space. No wave parameter,
infinite inner series or reconstructed function is needed. The rational
formula is an exact test and may suffer cancellation in floating-point
arithmetic.

#strong[Proof.] For each fixed $h > 0$ the series
$S \( h \) = sum_(n gt.eq 0) "sinc" \( n h \) x_n$ converges absolutely
by Cauchy--Schwarz, since for $n > 0$ the weights are bounded in modulus
by $1 \/ \( n h \)$. Take any $h$ in the window
$m lt.eq 1 \/ h lt.eq m + 1$. We prove that $S \( h \) - R_m arrow.r 0$
uniformly in these windows.

For $0 < a lt.eq b$ we have

$ b \| "sinc" \( a \) - "sinc" \( b \) \| lt.eq \( b - a \) \| "sinc" \( a \) \| + \| sin a - sin b \| lt.eq 2 \( b - a \) . $

Taking $a = n h \, med b = n \/ m$ gives an error of at most $2 \/ m$
for each retained weight. For discarded weights the error is at most
$\( m + 1 \) \/ n$. These bounds give the crucial uniform square-sum
estimate on the next page.

#pagebreak()
#set text(size:12.85pt)
== 2. Controlling the error
<controlling-the-error>
Put
$d_n = "sinc" \( n h \) - upright(bold(1))_(n lt.eq m^2) "sinc" \( n \/ m \)$.
The preceding estimates give

$ sum_(n = 0)^oo \| d_n \|^2 lt.eq m^2 \( 2 \/ m \)^2 + \( m + 1 \)^2 sum_(n > m^2) 1 / n^2 lt.eq 8 . $

Indeed $d_0 = 0$ and the tail of the sum of inverse squares is at most
$1 \/ m^2$. For any fixed $N lt.eq m^2$, split the pairing at $N$ to
obtain

$ \| S \( h \) - R_m \| lt.eq 2 / m sum_(n lt.eq N) \| x_n \| + sqrt(8) (sum_(n > N) \| x_n \|^2)^(1 \/ 2) . $

Choose $N$ large, then let $m arrow.r oo$. This proves uniform
convergence of the difference to zero. Taking $h = 1 \/ m$ gives
necessity, and taking $m = floor.l 1 \/ h floor.r$ gives sufficiency.

#strong[Rational weights.] For $0 lt.eq t lt.eq m$, Taylor's theorem for
sine through degree $4 m + 2$ gives

$ lr(|"sinc" \( t \) - sum_(r = 0)^(2 m) frac(\( - 1 \)^r t^(2 r), \( 2 r + 1 \) !)|) lt.eq frac(m^(4 m + 2), \( 4 m + 3 \) !) lt.eq \( e \/ 4 \)^(4 m + 2) . $

The last bound follows from $k ! gt.eq \( k \/ e \)^k$ at $k = 4 m + 2$.
By Cauchy--Schwarz,
$\| R_m - U_m \| lt.eq sqrt(m^2 + 1) \( e \/ 4 \)^(4 m + 2) parallel x parallel_2$,
proving the second assertion.

#strong[Why the window argument matters.] A sample sequence can miss
large excursions of a continuous function near zero. Here the difference
of the weights stays bounded in $ell^2$ and tends to zero in each
coordinate. This is enough for its pairing with every fixed $ell^2$
vector to vanish. One cannot simply pass to the limit in the original
series using absolute summability of $x$.

#pagebreak()
#set text(size:12.2pt)
== 3. Ordinary summation is incomparable
<ordinary-summation-is-incomparable>
The author asks in the comments about equivalence with ordinary
convergence. Both implications fail, even for real sequences. Set all
unspecified coefficients to zero.

#strong[Sinc limit with divergent ordinary sums.] For each $j gt.eq 1$,
start at $N = 4^j$ and take $D = 2^j$ consecutive entries $1 \/ D$
followed by $D$ entries $- 1 \/ D$. The blocks are disjoint, with
squared norms $2 \/ D$. Their partial sums rise from zero to one and
return to zero. Pair corresponding positive and negative positions in
each block. The estimate of Section 1 bounds the whole block's
contribution by $2 D \/ N$ uniformly in $h > 0$. These bounds are
summable in $j$, and each fixed block tends to zero. Therefore
$S \( h \) arrow.r 0$.

#strong[Ordinary convergence with unbounded sinc means.] For $j gt.eq 1$
set $M = M_j = 2^(4^j)$, $D = sqrt(M)$ and $h_j = 2 pi \/ M$. On the
disjoint blocks put

$ x_n = frac(sin \( n h_j \), j M) \, #h(2em) M lt.eq n < M D . $

Each block consists of full periods of sum zero. Every partial sum
inside it has magnitude at most $1 \/ j$, and its squared norm is at
most $1 \/ \( j^2 sqrt(M) \)$. Hence the series converges to zero and
belongs to $ell^2$.

At $h = h_j$ this block contributes

$ frac(1, 2 pi j) sum_(M lt.eq n < M D) frac(sin^2 \( n h_j \), n) med gt.eq med frac(1, 4 pi j) sum_(r = 1)^(D - 1) frac(1, r + 1) med arrow.r med + oo . $

Each period has squared-sine sum $M \/ 2$, and $log D$ grows like $4^j$.
Earlier blocks have total ordinary sum zero and lie below
$K = M_(j - 1)^(3 \/ 2)$ for $j > 1$. Using
$\| "sinc" \( t \) - 1 \| lt.eq \| t \|$ from the cosine integral
representation, their combined contribution is at most
$h_j K^(3 \/ 2) parallel x parallel_2 = o \( 1 \)$. Later blocks
contribute at most
$O \( M \/ sqrt(M_(j + 1)) \) parallel x parallel_2 = o \( 1 \)$ by the
inverse-square tail estimate. Here $M_(j + 1) = M_j^4$. This proves
divergence along $h_j arrow.b 0$.

#horizontalrule
#set text(size:11.6pt)

#strong[Verification.] Lean verifies the two-way finite-row criterion
for every complex square-summable sequence and prescribed complex limit.
It uses a telescoping bound of 32 in place of 8. The rational
approximation and both separating examples are proved here in prose.
