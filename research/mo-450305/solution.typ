#set document(title: "The maximum difference of two cosines", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 450305* #h(1fr) ANALYSIS #h(0.7em) / #h(0.7em) TRIGONOMETRY
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-450305")[Left to Solve · mo-450305] #h(1fr) #context counter(page).display() / 2])
#set text(size:13.3pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= The maximum difference of two cosines
<the-maximum-difference-of-two-cosines>
#link("https://mathoverflow.net/questions/450305")[An answer to MathOverflow 450305]
· PythonProgrammer77 with Codex

== 1. An exact formula and a maximizing point
<an-exact-formula-and-a-maximizing-point>
Let $p \, q$ be distinct nonnegative integers. Write
$g = gcd \( p \, q \)$ and put the two reduced frequencies in increasing
order $l < h$, so ${ p \, q } = { g l \, g h }$. We seek

$ M = max_(0 lt.eq x lt.eq 1) \| cos \( 2 p pi x \) - cos \( 2 q pi x \) \| . $

#strong[Mixed parity.] If $l \, h$ have opposite parity, $M = 2$,
attained at $x = 1 \/ \( 2 g \)$. This includes a zero frequency.

#strong[Both odd.] Set $a = \( h + l \) \/ 2$ and
$b = \( h - l \) \/ 2$. These are positive coprime integers of opposite
parity. Let $z$ be the unique positive solution of

$ b arctan \( b z \) + a arctan \( a z \) = pi \/ 2 . $

#theorem[#strong[Answer.] The exact maximum is

$ M = 2 / sqrt(\( 1 + a^2 z^2 \) \( 1 + b^2 z^2 \)) . $

]
The left side of the defining equation increases strictly from zero and
exceeds $pi \/ 2$ at one since $a > b gt.eq 1$. Thus bisection on
$\[ 0 \, 1 \]$ suffices for evaluation. For an algebraic specification,
$z$ is the #strong[smallest positive zero] of the even polynomial

$ "Re" #scale(x: 120%, y: 120%)[\(] \( 1 + i b z \)^b \( 1 + i a z \)^a #scale(x: 120%, y: 120%)[\)] . $

Indeed the product has positive modulus and its continuous argument from
zero is the increasing expression above. In particular no comparison of
competing extrema is needed.

For a maximizing point choose integers $u \, v$ with
$b u - a v = \( a - b - 1 \) \/ 2$. These exist by coprimality. Take the
fractional part of

$ frac(pi \/ 2 + u pi + arctan \( b z \), 2 pi g a) . $

#pagebreak()
== 2. Why the first root wins
<why-the-first-root-wins>
Put $t = 2 pi g x$. By the cosine difference identity, the objective is
$2 \| sin \( a t \) sin \( b t \) \|$. One may take any real $t$ since
$x$ can always be reduced modulo one.

Write $c_j = pi \/ 2 + j pi$. Take nearest such centers $c_i \, c_j$ to
$a t \, b t$ and put $U = \| a t - c_i \|$, $V = \| b t - c_j \|$. Then
$0 lt.eq U \, V lt.eq pi \/ 2$, and the product of the absolute sines is
$cos U cos V$. Cancellation of $t$ gives

$ b U + a V gt.eq \| a c_j - b c_i \| = pi / 2 \| a - b + 2 \( a j - b i \) \| gt.eq pi / 2 . $

The last step is the parity obstruction. Set $r = arctan \( b z \)$ and
$s = arctan \( a z \)$. These satisfy $b r + a s = pi \/ 2$. By the
tangent-line bound for cosine on $\[ 0 \, pi \/ 2 \]$,

$ frac(cos U, cos r) lt.eq 1 - b z \( U - r \) \, #h(2em) frac(cos V, cos s) lt.eq 1 - a z \( V - s \) . $

The two nonnegative ratios therefore sum to at most two, so their
product is at most one. This proves the upper bound $2 cos r cos s$,
equal to the claimed formula.

#strong[Attainment.] Take $u \, v$ from Section 1 and
$t = \( c_u + r \) \/ a$. Then $a c_v - b c_u = pi \/ 2 = b r + a s$, so
$b t = c_v - s$. Both ratios are exactly one. This proves the maximum
and the formula for an attaining point.

#strong[Example.] For $p = 1 \, q = 5$ one gets $a = 3 \, b = 2$. The
polynomial is $1 - 67 z^2 + 216 z^4$, giving

$ z^2 = frac(67 - 5 sqrt(145), 432) \, #h(2em) M approx 1.81571610422442 . $

The maximizing point from $u = v = 0$ is approximately $0.096368647919$.

#horizontalrule
#set text(size:11.6pt)

#strong[Verification.] Lean checks uniqueness in the indicated interval,
the global sharp inequality, attainment, and the cosine maximum for both
reduced cases. The polynomial specification and the elementary gcd
reduction are given here in prose.
