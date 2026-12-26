#set document(title: "Integral factors of symmetric Laurent polynomials", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 396132* #h(1fr) ALGEBRA #h(0.7em) / #h(0.7em) POLYNOMIALS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-396132")[Left to Solve · mo-396132] #h(1fr) #context counter(page).display() / 2])
#set text(size:12.8pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Integral factors of symmetric Laurent polynomials
<integral-factors-of-symmetric-laurent-polynomials>
#link("https://mathoverflow.net/questions/396132")[An answer to MathOverflow 396132]
· PythonProgrammer77 with Codex

== 1. A factorization test over the integers
<a-factorization-test-over-the-integers>
Let $Q \( x \) = a_0 + sum_(k = 1)^n a_k \( x^k + x^(- k) \)$. The zero
polynomial has the unique integer solution $p = 0$. Otherwise take $d$
to be the largest index with $a_d eq.not 0$. Form $F = x^d Q$ of degree
$2 d$ and factor over the integers. Take the content $c$ positive and
normalize each primitive irreducible factor to have positive leading
coefficient.

For a polynomial $f$ with nonzero constant term, write
$f^(*) = x^(deg f) f \( 1 \/ x \)$, and let $f^(\#)$ be $f^(*)$ with its
sign adjusted to give a positive leading coefficient.

#theorem[#strong[Theorem.] There is an integral $p$ with
$Q = p \( x \) p \( 1 \/ x \)$ if and only if $a_0 > 0$, the content $c$
is a square, and every factor $f$ with $f^(\#) = f$ has even
multiplicity in $F$.]

Thus a factor equal to the negative of its reversal also needs even
multiplicity. Every pair of distinct reciprocal factors automatically
has equal multiplicities.

#strong[Construction.] Start $p$ with the constant $sqrt(c)$. For each
fixed factor of multiplicity $2 e$, multiply by $f^e$. For a two-element
orbit ${ f \, f^(\#) }$ with common multiplicity $e$, choose any
$0 lt.eq j lt.eq e$ and multiply by $f^j \( f^(\#) \)^(e - j)$. Take
either overall sign. For the question's vectors $c_0 \, dots.h \, c_n$
take all shifts $x^s p$ with $0 lt.eq s lt.eq n - d$.

The number of integer coefficient vectors for nonzero admissible input
is therefore

$ 2 \( n - d + 1 \) product_(upright("two-element orbits")) \( e + 1 \) . $

For example $a = \( 3 \, 1 \)$ fails because $x^2 + 3 x + 1$ is
irreducible and self-reciprocal. For $a = \( 33 \, 20 \, 4 \)$ one gets
$F = \( x + 2 \)^2 \( 2 x + 1 \)^2$. The six solutions are the two signs
of each of
$\( 1 \, 4 \, 4 \) \, \( 2 \, 5 \, 2 \) \, \( 4 \, 4 \, 1 \)$.

#pagebreak()
== 2. Proof and other coefficient rings
<proof-and-other-coefficient-rings>
#strong[Necessity.] Shift a nonzero integral Laurent factor so that its
least exponent is zero. Its leading and constant coefficients have
nonzero product. Consequently its degree is exactly $d$, and
$F = p p^(*)$. Also $a_0$ is the sum of the coefficient squares. Gauss's
lemma gives $c = "cont" \( p \)^2$.

Reversal is multiplicative, preserves content, and takes irreducibles
with nonzero constant term to irreducibles. Indeed any factorization
after reversal reverses back. Since $F = F^(*)$, uniqueness of
factorization pairs the nonfixed factors. In $p p^(*)$ each fixed factor
occurs twice its multiplicity in $p$. This proves the conditions.

#strong[Sufficiency.] The constructed $p$ has degree $d$, by halving the
degree contribution of each orbit. Its product with $p^(*)$ has
precisely the content and normalized factors of $F$. Hence
$F = plus.minus p p^(*)$. The coefficient of $x^d$ in $p p^(*)$ is a
positive sum of squares. The condition $a_0 > 0$ forces the plus sign.
Conversely, the multiplicities of any factorization must arise from the
displayed choices. The sign and shift are unique once the normalized
factor is fixed.

#strong[Algebraically closed fields, including characteristic two.]
Write $t = x + x^(- 1)$. The symmetric expression $Q$ is a polynomial
$H \( t \)$ by the recurrence $S_0 = 2$, $S_1 = t$,
$S_(k + 1) = t S_k - S_(k - 1)$ for $S_k = x^k + x^(- k)$. Factor
$H \( t \) = b product_j \( t - lambda_j \)$. For each $j$ choose $r_j$
solving $r_j^2 - lambda_j r_j + 1 = 0$. It is nonzero, and

$ \( x - r_j \) \( x^(- 1) - r_j \) = - r_j \( t - lambda_j \) . $

Thus $p = u product_j \( x - r_j \)$ suffices with
$u^2 = b \/ product_j \( - r_j \)$. This avoids any assumption on the
characteristic and gives degree at most $n$.

#strong[General commutative rings.] The Laurent ring is free over
$R \[ t \]$ on $1 \, x$ via $R \[ t \] \[ X \] \/ \( X^2 - t X + 1 \)$,
with $X^(- 1) = t - X$. The norm image is precisely the set of
$u \( t \)^2 + t u \( t \) v \( t \) + v \( t \)^2$ with
$u \, v in R \[ t \]$. The degree reduction for the integer proof uses
absence of zero divisors.
