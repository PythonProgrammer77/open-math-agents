#set document(title: "A square torus with one pinned vertex", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 406533* #h(1fr) ANALYSIS #h(0.7em) / #h(0.7em) GRAPH SPECTRA
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-406533")[Left to Solve · mo-406533] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.4pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= A square torus with one pinned vertex
<a-square-torus-with-one-pinned-vertex>
#link("https://mathoverflow.net/questions/406533")[An answer to MathOverflow 406533]
· PythonProgrammer77 with Codex

== 1. The eigenvalue and the two scales
<the-eigenvalue-and-the-two-scales>
Use the unscaled graph Laplacian $L = 4 I - A$ on the periodic
$N times N$ grid, $N gt.eq 3$. Write $lambda_N \( s \)$ for the smallest
eigenvalue of $L + s e_a e_a^top$ for $s > 0$. Write $s = oo$ for
deletion of row and column $a$, giving a matrix of size $N^2 - 1$. In
formulas use $1 \/ oo = 0$.

#theorem[#strong[Theorem.] Uniformly for positive strengths, including deletion
and strengths varying with $N$, the smallest eigenvalue satisfies]

$ lambda_N \( s \) tilde.op frac(1, N^2 \( 1 \/ s + log N \/ \( 2 pi \) \)) . $

In particular the answer for the deleted vertex is
$2 pi \/ \( N^2 log N \)$ to leading order. The logarithmic behavior
suggested in the
#link("https://mathoverflow.net/a/406694")[original discussion] occurs
on the scale of $N^2 L$. For weak pinning with $s log N arrow.r 0$, the
answer is asymptotic to $s \/ N^2$.

For exact computation, index all nonzero Fourier modes by
$0 lt.eq j \, k < N$, excluding $\( 0 \, 0 \)$. Set

$ d_(j k) = 4 N^2 #scale(x: 120%, y: 120%)[\(] sin^2 \( pi j \/ N \) + sin^2 \( pi k \/ N \) #scale(x: 120%, y: 120%)[\)] \, quad delta = min d_(j k) . $

With $t = N^2 lambda_N \( s \)$ the answer is the unique root in
$\( 0 \, delta \)$ of

$ t (1 / s + sum_(\( j \, k \) eq.not \( 0 \, 0 \)) frac(1, d_(j k) - t)) = 1 . $

Put $G_N = sum 1 \/ d_(j k)$ and $D = 1 \/ s + G_N$. The following
finite estimate gives a useful approximation without root finding.

$ 0 lt.eq 1 - t D lt.eq frac(1, 12 D^2) . $

In fact $G_N = \( log N \) \/ \( 2 pi \) + C + o \( 1 \)$ with
$C approx 0.04876563317$. Section 3 gives an exact single sum for $G_N$
and evaluates the constant.

#pagebreak()
== 2. Isolating the lowest eigenvalue
<isolating-the-lowest-eigenvalue>
The graph is connected. The energy is a sum of squared edge differences
with either a penalty $s \| u \( a \) \|^2$ or the constraint
$u \( a \) = 0$. Thus both matrices are positive definite.

Each normalized Fourier eigenvector has squared modulus $1 \/ N^2$ at
$a$, and the eigenvalues are zero and $d_(j k) \/ N^2$. In the first gap
$0 < lambda < delta \/ N^2$, the diagonal resolvent is therefore

$ R \( lambda \) = \[ \( L - lambda I \)^(- 1) \]_(a a) = - 1 / t + sum_(\( j \, k \) eq.not \( 0 \, 0 \)) frac(1, d_(j k) - t) \, #h(2em) t = N^2 lambda . $

The determinant lemma gives the perturbed characteristic determinant as
$det \( L - lambda I \) \( 1 + s R \( lambda \) \)$. The principal minor
after deletion is $det \( L - lambda I \) R \( lambda \)$ by the
cofactor formula. In either case one obtains the stated equation. Its
left side is strictly increasing from zero to infinity. Its root must be
the lowest eigenvalue after rescaling, since positivity rules out
anything at or below zero and there is no earlier root in the gap. The
roots increase to the deletion root as $s$ tends to infinity by
continuity and strict monotonicity.

#strong[Error bound.] There are at least four modes at $delta$, so
$D gt.eq 4 \/ delta$ and $t lt.eq 1 \/ D lt.eq delta \/ 4$. Subtract the
equation with denominators frozen at zero to get

$ 0 lt.eq 1 - t D = t^2 sum frac(1, d_(j k) \( d_(j k) - t \)) lt.eq frac(4, 3 D^2) sum 1 / d_(j k)^2 . $

Use signed representatives of the residues with absolute values at most
$N \/ 2$, choosing one at a tie. On the shell
$max \( \| j \| \, \| k \| \) = r$ there are at most $8 r$ points. The
bound $sin u gt.eq 2 u \/ pi$ for $0 lt.eq u lt.eq pi \/ 2$ gives
$d_(j k) gt.eq 16 r^2$, whence

$ sum d_(j k)^(- 2) lt.eq 1 / 32 sum_(r gt.eq 1) r^(- 3) < 1 / 16 . $

This proves the finite estimate. Since $D gt.eq G_N$, its relative error
tends to zero uniformly once the estimate on $G_N$ is established.

#pagebreak()
== 3. Evaluating the Green sum
<evaluating-the-green-sum>
Write $u_j = sin \( pi j \/ N \)$ and $alpha_j = "arsinh" \( u_j \)$.
The exact one-dimensional formula is

$ G_N = frac(1 - N^(- 2), 12) + frac(1, 4 N) sum_(j = 1)^(N - 1) frac(coth \( N alpha_j \), u_j sqrt(1 + u_j^2)) . $

Indeed, averaging the absolutely convergent series
$1 + 2 sum_(l gt.eq 1) e^(- 2 l alpha) cos \( l theta \) = sinh \( 2 alpha \) \/ \( cosh \( 2 alpha \) - cos theta \)$
over $theta = 2 pi k \/ N$ retains just multiples of $N$. For
$alpha > 0$ this gives

$ sum_(k = 0)^(N - 1) frac(1, sinh^2 alpha + sin^2 \( pi k \/ N \)) = frac(N coth \( N alpha \), sinh alpha cosh alpha) . $

For the row $j = 0$, subtract the $k = 0$ term and take
$alpha arrow.b 0$. The Taylor expansions give $\( N^2 - 1 \) \/ 3$.
Dividing by $4 N^2$ proves the formula.

Split $coth y = 1 + 2 \/ \( e^(2 y) - 1 \)$. In the first part subtract
$1 \/ \( pi x \) + 1 \/ \( pi \( 1 - x \) \)$ from
$f \( x \) = 1 \/ \( sin \( pi x \) sqrt(1 + sin^2 \( pi x \)) \)$. The
remainder extends continuously to both endpoints, with integral
$\( 2 \/ pi \) log \( sqrt(2) \/ pi \)$. This follows by using the
primitive $- "arsinh" \( cot \( pi x \) \/ sqrt(2) \) \/ pi$ for $f$ and
taking symmetric cutoffs. The subtracted terms contribute the harmonic
sum $H_(N - 1) \/ \( 2 pi \)$.

For the second part pair $j$ and $N - j$. For $j lt.eq N \/ 2$ we have
$u_j gt.eq 2 j \/ N$ and $alpha_j gt.eq u_j \/ 2$. Hence paired
contributions are bounded by $1 \/ \( 2 j \( e^(2 j) - 1 \) \)$, also a
bound for any unpaired midpoint. For fixed $j$ their limit is
$1 \/ \( pi j \( e^(2 pi j) - 1 \) \)$. Dominated convergence gives,
with Euler's constant $gamma$,

$ C = 1 / 12 + frac(gamma + log \( sqrt(2) \/ pi \), 2 pi) + sum_(j gt.eq 1) frac(1, pi j \( e^(2 pi j) - 1 \)) . $

#horizontalrule
#set text(size:11.6pt)

#strong[Related work.] See D. C. Torney,
#link("https://digital.library.unt.edu/ark:/67531/metadc1058964/")[Eigenmodes of a random walk on a 2-D lattice torus with one trap],
and A. Boysal, F. Ecevit and C. Y. Yıldırım,
#link("https://arxiv.org/abs/2009.05364")[Asymptotic evaluation of a lattice sum associated with the Laplacian matrix].
The normalization here is for the unscaled combinatorial Laplacian.
