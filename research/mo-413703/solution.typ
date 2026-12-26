#set document(title: "Coefficients of the signed sum product", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 413703* #h(1fr) ALGEBRAIC COMBINATORICS #h(0.7em) / #h(0.7em) FINITE SUMS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-413703")[Left to Solve · mo-413703] #h(1fr) #context counter(page).display() / 6])
#set text(size:13.1pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
#set table(stroke:0.4pt + rgb("#9bafb8"),fill: (x,y) => if y == 0 {rgb("#ddefec")} else if calc.even(y) {rgb("#f1f5f7")}, inset:(x:10pt,y:4.5pt))
= Coefficients of the signed sum product
<coefficients-of-the-signed-sum-product>
#link("https://mathoverflow.net/questions/413703")[MathOverflow 413703 by PalmTopTigerMO]
· PythonProgrammer77 with Codex

== 1. The conjectured coefficients
<the-conjectured-coefficients>
For $n gt.eq 3$, put $M = 2^(n - 2)$ and $y_i = x_i^2$. Consider the
product

$ Q_n \( x \) = product_(epsilon in { - 1 \, 1 }^(n - 1)) (x_n + sum_(i = 1)^(n - 1) epsilon_i x_i) . $

Write $c_lambda$ for the coefficient of $y^lambda$ with
$\| lambda \| = M$. We prove the proposed formulas through length four,
give a symmetric finite table formula for length five in Section 5, and
give a general finite sum in Section 6.

#strong[Symmetry and restriction.] The factors represent the antipodal
pairs of sign vectors. Changing which coordinate is fixed positive
reverses exactly $2^(n - 2)$ factors, an even number. Permuting or
flipping the remaining signs permutes factors. Thus $Q_n$ is symmetric
in the squares. Keeping $r gt.eq 3$ variables and putting the others
equal to zero gives $Q_r^(2^(n - r))$ by repeating identical factors.

Write $\( u \)_j = product_(i = 0)^(j - 1) \( u + i \)$ with
$\( u \)_0 = 1$. Set

$ b = \( 1 - M \) \/ 2 \, #h(2em) a = b - 1 \, #h(2em) R_lambda = frac(M ! \( b \)_M, product_i lambda_i ! \( b \)_(lambda_i)) . $

This is the factor in the post since the step-two falling factorial
starting at $M - 1$ is $\( - 2 \)^j \( b \)_j$ at length $j$.

#strong[Lengths two and three.] We have $c_lambda = R_lambda$.

#strong[Length four.] Put $q = M \/ 4$ and retain the four nonzero
entries of $lambda$. Then

$ c_lambda = R_lambda sum_(j = 0)^(min_i lambda_i) frac(a + 2 j, a) frac(\( a \)_j \( - q \)_j, j ! \( b + q \)_j) product_(i = 1)^4 frac(\( - lambda_i \)_j, \( b + lambda_i \)_j) . $

This is the proposed terminating $thin zws_7 F_6 \( 1 \)$, since
$a = Lambda$ and
$\( 1 + a \/ 2 \)_j \/ \( a \/ 2 \)_j = \( a + 2 j \) \/ a$. The
denominators are nonzero. Padding a shorter partition with zeros makes
the sum equal to one whenever $4$ divides $M$.

#pagebreak()
#set text(size:12.5pt)
== 2. A polynomial with prescribed coefficient ratios
<a-polynomial-with-prescribed-coefficient-ratios>
In four $y$ variables let $e_i$ denote the elementary symmetric
polynomials. Put $D = e_1^2 - 4 e_2$, $Y = e_4$. Direct pairing gives
$Q_3 = D$ on three variables and $Q_4 = D^2 - 64 Y$ on four. Indeed,
grouping the factors by the relative signs of the last two variables
$r \, s$ gives the product of two copies of $Q_3$ with final variables
$r + s$ and $r - s$.

For any even $M gt.eq 0$ define
$Phi_M = sum_(\| lambda \| = M) R_lambda y^lambda$ over all ordered
four-tuples, with $b = \( 1 - M \) \/ 2$ recalculated for each $M$. We
claim

$ Phi_M = sum_(j = 0)^(floor.l M \/ 4 floor.r) frac(16^j \( - M \/ 2 \)_(2 j), j ! \( b \)_j) thin D^(M \/ 2 - 2 j) Y^j . $

#strong[Proof.] The operator $L_i = y_i partial_i^2 + b partial_i$
multiplies a monomial by $lambda_i \( b + lambda_i - 1 \)$ and lowers
its $i$-th exponent by one. For $M > 0$, let $mu$ have weight $M - 1$.
Cancelling the two new factors in the denominator gives

$ \[ y^mu \] L_i Phi_M = frac(M ! \( b \)_M, product_j mu_j ! \( b \)_(mu_j)) \, $

independent of $i$. Thus $L_i Phi_M = L_j Phi_M$. Together with
$\[ y_1^M \] Phi_M = 1$, these equations characterize $Phi_M$ among
homogeneous polynomials of degree $M$. Comparing coefficients determines
the ratio for every move of one unit between coordinates. All
multipliers at positive exponents are nonzero, and these moves connect
all compositions.

Call the claimed right side $F \( D \, Y \)$. With
$\( u \, v \, w \, z \) = \( y_1 \, y_2 \, y_3 \, y_4 \)$, the chain
rule, using $D_u = 4 u - 2 e_1$ and $Y_u = v w z$, gives

$ \( L_1 - L_2 \) F = \( u - v \) \( U + w z V \) \, $

$ U = 4 D F_(D D) + 8 Y F_(D Y) + \( 2 + 4 b \) F_D \, #h(2em) V = 16 F_(D D) - Y F_(Y Y) - b F_Y . $

Weighted homogeneity gives
$D F_(D D) + 2 Y F_(D Y) = \( M \/ 2 - 1 \) F_D$, so $U = 0$. If $A_j$
is the multiplier of $D^(M \/ 2 - 2 j) Y^j$, then

$ \( j + 1 \) \( b + j \) A_(j + 1) = 16 \( M \/ 2 - 2 j \) \( M \/ 2 - 2 j - 1 \) A_j . $

This gives $V = 0$, including the endpoint since the last power of $D$
is zero or one. Symmetry gives all the equations and the pure-power
coefficient is one. This proves the claim. Setting the fourth variable
to zero gives $D^(M \/ 2)$, proving the length-two and length-three
formulas by restriction.

#pagebreak()
#set text(size:13.0pt)
== 3. Convert the four-variable basis
<convert-the-four-variable-basis>
Suppose $M = 4 q$. Set $b = 1 \/ 2 - 2 q$, $a = b - 1$ and write

$ W_j = frac(a + 2 j, a) frac(\( a \)_j \( - q \)_j, j ! \( b + q \)_j) \, #h(2em) C_j = frac(16^j \( - 2 q \)_(2 j), \( b \)_(2 j)) W_j . $

The proposed four-variable coefficients are precisely the coefficients
of

$ P = sum_(j = 0)^q C_j Y^j Phi_(M - 4 j) . $

#strong[Coefficient check.] In $Phi_(M - 4 j)$ the parameter is
$b + 2 j$. For $j lt.eq min_i lambda_i$, cancellation of rising
factorials gives

$ frac(\[ y^lambda \] Y^j Phi_(M - 4 j), R_lambda) = frac(\( M - 4 j \) !, M !) \( b \)_(2 j)^2 product_(i = 1)^4 frac(\( - lambda_i \)_j, \( b + lambda_i \)_j) . $

Indeed the two end segments removed from $\( b \)_M$ have equal product
$\( b \)_(2 j)$ by $2 b = 1 - M$. Each of the four denominator ratios
contributes $\( b \)_(2 j) \/ \( b + lambda_i \)_j$. The signs from the
four falling factorials cancel. Finally
$M ! \/ \( M - 4 j \) ! = 16^j \( - 2 q \)_(2 j) \( b \)_(2 j)$ by
pairing even and odd factors. Multiplying by $C_j$ gives the term in
Section 1. For larger $j$ the monomial is absent.

#strong[Evaluate the sum.] Substitute Section 2 into $P$. For
$0 lt.eq l lt.eq q$, the multiplier of $D^(2 q - 2 l) Y^l$ becomes

$ frac(16^l \( - 2 q \)_(2 l), l ! \( b \)_l) sum_(j = 0)^l W_j thin frac(\( - 1 \)^j \( - l \)_j, \( b + l \)_j) . $

Indeed, after removing $16^l \( - 2 q \)_(2 l)$, the contribution at $j$
is

$ frac(W_j, \( b \)_(2 j) \( l - j \) ! \( b + 2 j \)_(l - j)) . $

Here $\( b \)_(2 j) \( b + 2 j \)_(l - j) = \( b \)_l \( b + l \)_j$.
Section 4 proves that the sum is $\( b \)_l \/ \( b + q \)_l$. Since
$\( - 2 q \)_(2 l) = 4^l \( - q \)_l \( b + q \)_l$, the multiplier
equals $64^l \( - q \)_l \/ l !$. By the binomial theorem,

$ P = \( D^2 - 64 Y \)^q = Q_4^q . $

Restriction now proves the four-variable formula for every allowed $n$.

#pagebreak()
#set text(size:13.2pt)
== 4. Proof of the finite summation
<proof-of-the-finite-summation>
Write $b = a + 1$. For nonnegative integers $q \, l$ and $a$ an integer
plus one half, define

$ T_(l \, j) = frac(a + 2 j, a) frac(\( a \)_j \( - q \)_j, j ! \( b + q \)_j) frac(\( - 1 \)^j \( - l \)_j, \( b + l \)_j) \, #h(2em) S_l = sum_(j = 0)^l T_(l \, j) . $

We need

$ S_l = frac(\( b \)_l, \( b + q \)_l) . $

A finite telescoping argument avoids any convergence conditions on
hypergeometric series. Put

$ G_(l \, j) = frac(j \( a + q + j \) \( a + l + j \), a + 2 j) T_(l \, j) . $

The consecutive terms satisfy

$ G_(l \, j) - G_(l \, j + 1) = #scale(x: 120%, y: 120%)[\(] l q + j \( a + j \) #scale(x: 120%, y: 120%)[\)] T_(l \, j) . $

To see this, express $T_(l \, j + 1)$ as $T_(l \, j)$ times its next
factors. The numerator identity is

$ j \( a + q + j \) \( a + l + j \) + \( a + j \) \( q - j \) \( l - j \) = \( a + 2 j \) #scale(x: 120%, y: 120%)[\(] l q + j \( a + j \) #scale(x: 120%, y: 120%)[\)] . $

No division by a vanishing summand is needed. For $l gt.eq 1$ the
falling factors in $l$ also give

$ l \( a + l \) T_(l - 1 \, j) = \( l - j \) \( a + l + j \) T_(l \, j) \, $

where $T_(l - 1 \, l) = 0$. Consequently

$ l #scale(x: 120%, y: 120%)[\(] \( a + q + l \) T_(l \, j) - \( a + l \) T_(l - 1 \, j) #scale(x: 120%, y: 120%)[\)] = G_(l \, j) - G_(l \, j + 1) . $

Summing from $0$ to $l$ annihilates the right side because
$G_(l \, 0) = G_(l \, l + 1) = 0$. We get

$ \( a + q + l \) S_l = \( a + l \) S_(l - 1) . $

Starting with $S_0 = 1$ gives the required ratio of rising factorials.
This summation is formalized in Lean as `Heron.telescope`, with the
parameter of the question in `Heron.summation`.

#pagebreak()
#set text(size:12.9pt)
== 5. A symmetric formula for length five
<a-symmetric-formula-for-length-five>
Let $h = M \/ 8$ and let $B$ consist of all ordered five-tuples of
nonnegative integers with sum eight. Define $w \( beta \)$ by sorting
$beta$ in decreasing order and looking up the result. In the table,
digits denote parts and trailing zeros are omitted.

#figure(
  align(center)[#table(
    columns: 6,
    align: (left,right,left,right,left,right,),
    table.header([Parts], [Weight], [Parts], [Weight], [Parts], [Weight],),
    table.hline(),
    [8], [1], [521], [−72], [3311], [−416],
    [71], [−8], [431], [40], [3221], [−272],
    [62], [28], [422], [36], [2222], [2008],
    [53], [−56], [332], [16], [41111], [−752],
    [44], [70], [5111], [−176], [32111], [928],
    [611], [40], [4211], [344], [22211], [−1520],
  )]
  , kind: table
  )

The answer for the five positive parts of $lambda$ is

$ c_lambda = sum_m frac(h !, product_(beta in B) m_beta !) product_(beta in B) w \( beta \)^(m_beta) \, $

where $m_beta$ are nonnegative integers with $sum m_beta = h$ and
$sum m_beta beta = lambda$. A permutation of the five entries simply
permutes the summation indices.

#strong[Proof of the table.] Use $e_i$ in five squared variables and
$D = e_1^2 - 4 e_2$. Splitting off the last pair of original variables
$r \, s$ again gives a product of two copies of $Q_4$ at $r + s$ and
$r - s$. Expansion gives

$ Q_5 = \( D^2 - 64 e_4 \)^2 - 2048 e_5 \( e_1 D + 8 e_3 \) . $

For a direct check let $A \, B' \, C$ be the elementary symmetric
polynomials in the first three squares. At final argument $t$ the factor
is

$ (\( A + t^2 \)^2 - 4 \( B' + A t^2 \))^2 - 64 C t^2 . $

Multiplying at the two arguments proves the displayed identity, also
checked as `Heron.five`. Expanding the elementary symmetric polynomials
gives the table. Equivalently the attached integer code reconstructs and
checks every entry directly from the original sixteen factors. The
multinomial theorem applied to $Q_5^h$ proves the formula.

#pagebreak()
#set text(size:13.0pt)
== 6. A finite formula for arbitrary length
<a-finite-formula-for-arbitrary-length>
Choose any index $s$ with $lambda_s > 0$, put $x_s = 1$, and set all
variables outside the support to zero. Let $I$ be the other supported
indices and $beta = \( lambda_i \)_(i in I)$. Homogeneity recovers the
omitted exponent uniquely. For a nonzero multi-index $alpha$ on $I$ put

$ L_alpha = - frac(M, \| alpha \|) frac(\( 2 \| alpha \| \) !, product_(i in I) \( 2 alpha_i \) !) . $

Write $E_beta$ for the nonzero multi-indices bounded by $beta$
coordinatewise. Then

$ c_lambda = sum_m product_(alpha in E_beta) frac(L_alpha^(m_alpha), m_alpha !) . $

The sum runs over nonnegative integers $\( m_alpha \)_(alpha in E_beta)$
satisfying $sum_(alpha in E_beta) m_alpha alpha = beta$. In particular
it is finite. For empty $I$ the value is one. The formula gives the same
number for each choice of $s$. Averaging over these choices gives a
manifestly symmetric version.

#strong[Proof.] Choose $s$ as the coordinate with fixed positive sign.
The specialized product has constant term one. In its formal logarithm,
sum the series for $log \( 1 + sum_(i in I) epsilon_i x_i \)$ over all
$2 M$ original sign choices, retaining repetitions. Every term with an
odd exponent cancels. The term of total degree $2 \| alpha \|$ and
exponent vector $2 alpha$ has multiplier $- 2 M \/ \( 2 \| alpha \| \)$
times its multinomial coefficient. Thus the logarithm equals
$sum_(alpha eq.not 0) L_alpha y^alpha$. Exponentiating proves the
formula.

#strong[Computation.] Let $A_gamma$ be the coefficient of $y^gamma$ in
the specialized product. Applying $sum_(i in I) y_i partial_i$ to that
exponential gives $A_0 = 1$ and

$ \| gamma \| A_gamma = - M sum_(0 < \| alpha \| \, med alpha lt.eq gamma) frac(\( 2 \| alpha \| \) !, product_i \( 2 alpha_i \) !) thin A_(gamma - alpha) . $

This recurrence uses only integer arithmetic with exact division, since
the original product has integer coefficients. Choosing a largest part
for $s$ minimizes the total degree needed.

#horizontalrule
#set text(size:10.7pt)

#strong[Verification scope.] The Lean files verify the telescoping
identity, the chain-rule polynomial identity, and the factorizations for
three, four and five variables. The coefficient arguments and general
logarithm formula are proved in prose. The Python checks compare the
formulas with exact expansions.
