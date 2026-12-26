#set document(title: "Cartan determinants of cyclic binary bands", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 324534* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) REPRESENTATION THEORY
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-324534")[Left to Solve · mo-324534] #h(1fr) #context counter(page).display() / 4])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Cartan determinants of cyclic binary bands
<cartan-determinants-of-cyclic-binary-bands>
#link("https://mathoverflow.net/questions/324534")[An answer to MathOverflow 324534]
· PythonProgrammer77 with Codex

== 1. Classification and determinant
<classification-and-determinant>
Number the positions modulo $n$, starting at zero. Let
$2 lt.eq w lt.eq n$ and let $v$ be a binary word. Set $ell_i = w - v_i$
and draw one arrow from $i$ to $f \( i \) = i + ell_i med mod med n$.
Each directed cycle $C$ has positive integral winding
$r \( C \) = sum_(i in C) ell_i \/ n$.

#theorem[#strong[Theorem.] If the graph has two or more cycles then
$det M_T = 0$. If it has a single cycle $C$ then $det M_T = r \( C \)$.
Thus the desired words have one cycle making exactly one turn.]

For example, for $n = 4 \, w = 3 \, v = 0101$, the lengths are
$3 \, 2 \, 3 \, 2$. The cycle is $1 arrow.r 3 arrow.r 1$ and both other
vertices reach it. The determinant is one.

#strong[Proof.] Taking the Schur complement of the identity block gives
$H = A_T - B_T C_T$. In row $i$, the last one of the band disappears
precisely when $v_i = 1$. Thus row $i$ consists of the $ell_i$
consecutive ones beginning at $i$.

Here is a short determinant calculation. Insert a factor $z$ for each
passage from position $n - 1$ to zero, and let $S_z$ be the
corresponding forward shift matrix, with row $i$ pointing to $i + 1$.
Let row $i$ of $H \( z \)$ be row $i$ of
$I + S_z + dots.h.c + S_z^(ell_i - 1)$, and row $i$ of $P \( z \)$ be
row $i$ of $S_z^(ell_i)$. Then

$ H \( z \) \( I - S_z \) = I - P \( z \) \, #h(2em) \( 1 - z \) det H \( z \) = product_C \( 1 - z^(r \( C \)) \) . $

The first equality telescopes row by row. For the second, a nonidentity
choice of off-diagonal arrows in a determinant permutation must consist
of disjoint directed cycles. Each chosen cycle contributes minus its
edge product. Loops give the same factor directly on the diagonal.
Applied to the shift this gives $1 - z$. Divide by $1 - z$ and evaluate
at $z = 1$ to prove the theorem.

Every vertex needs to be visited only once to find the cycles. In
particular, the classification test takes linear time. The determinant
can vanish, so the word “positive” in the question should be read as
“nonnegative.”

#pagebreak()
#set text(size:12.85pt)
== 2. Which widths can occur?
<which-widths-can-occur>
For a given $w$ there is an admissible nonzero word precisely when

$ ⌈n \/ w⌉ lt.eq ⌊n \/ \( w - 1 \)⌋ . $

Indeed a one-turn cycle of length $k$ forces
$k \( w - 1 \) lt.eq n lt.eq k w$. Conversely choose $k$ in this range.
Take $n - k \( w - 1 \)$ steps of length $w$ and the rest of length
$w - 1$, in any order. The partial sums before returning to $n$ are
distinct modulo $n$, so this fixes a one-turn cycle. In the graph
allowing either step from each vertex, every vertex can reach the cycle.
The two consecutive steps generate the cyclic group, and inverses are
positive multiples in a finite group. At each remaining vertex choose a
step decreasing its shortest distance to the cycle. No additional cycle
can occur. The resulting word is not all zero, since an all-zero word
either has several cycles or a unique cycle of winding $w$.

This proves the proposed nonexistence at $w = n - 1$ for $n gt.eq 5$.
For $w = n gt.eq 3$, precisely the words with a single zero qualify. A
zero creates a loop, and without a zero the unique cycle has winding
$n - 1$.

== 3. Counting up to rotation
<counting-up-to-rotation>
We need word counts even on a smaller circle of size $d$ with $w > d$.
Retain the full step lengths, counting every wrap. Let $N_d \( w \)$
count labeled length-$d$ words with one cycle of winding one. Let $S_z$
now be the size-$d$ shift, and set

$ P_d \( t \, z \) = det (2 I - t \( S_z^(w - 1) + S_z^w \)) . $

The following finite formulas count labeled words and rotation classes
respectively.

$ N_d \( w \) = - sum_(a = 1)^d med sum_(b divides a) b thin \[ t^a z^b \] P_d \( t \, z \) \, $

$ O_n \( w \) = 1 / n sum_(d divides n) phi \( n \/ d \) N_d \( w \) . $

Only positive divisors occur. The answer with $w$ unrestricted is
$sum_(w = 2)^n O_n \( w \)$. At $n = 6$ the counts for
$w = 2 \, dots.h \, 6$ are $13 \, 8 \, 5 \, 0 \, 1$, totaling $27$. The
eight at $w = 3$ agree with the example in the question.

#pagebreak()
#set text(size:12.8pt)
== 4. Why coefficient extraction counts exactly once
<why-coefficient-extraction-counts-exactly-once>
#strong[Common cycle data.] Extend the word periodically to the
integers. The lift $F \( i \) = i + w - v_i$ is nondecreasing and
satisfies $F \( i + d \) = F \( i \) + d$. Take every integer lifting a
cyclic vertex, in increasing order $\( u_i \)_(i in bb(Z))$. If there
are $m$ cyclic vertices then $u_(i + m) = u_i + d$. On this ordered set
the lift is a bijection, since downstairs it permutes the cyclic
vertices and commutes with translation upstairs. Thus
$F \( u_i \) = u_(i + s)$ for a fixed positive $s$.

Writing $g = gcd \( m \, s \)$ shows that all cycles have length
$k = m \/ g$ and winding $r = s \/ g$. There are $g$ cycles and
$gcd \( k \, r \) = 1$.

#strong[The labeled count.] Expand $P_d$ by multilinearity in the rows.
Each word occurs once because every row is the sum of its two possible
rows of $I - t P \( z \)$. The cycle expansion of Section 1 shows that a
word with $c$ cycles contributes

$ \( 1 - t^k z^r \)^c . $

In its term of order $j gt.eq 1$ the exponents are $a = j k$ and
$b = j r$. Hence $b divides a$ exactly when $r = 1$. In that case the
negative weighted sum in Section 3 gives

$ - sum_(j = 1)^c j \( - 1 \)^j binom(c, j) \, $

which is one for $c = 1$ and zero for $c > 1$ by differentiating
$\( 1 - x \)^c$. This proves the first formula.

#strong[The rotation count.] A word fixed by rotation through $h$
positions repeats a length-$d$ word with $d = gcd \( n \, h \)$. Under
the $n \/ d$-fold covering of circles, one lap around a base cycle of
winding $r$ advances the sheet by $r$. Thus that cycle gives
$gcd \( r \, n \/ d \)$ lifted cycles, each of winding
$r \/ gcd \( r \, n \/ d \)$. Every lifted cycle projects to a base
cycle. There is exactly one cycle of winding one and no other cycles
upstairs if and only if the same holds downstairs. Burnside's lemma now
gives the second formula. The all-zero word never contributes.

#pagebreak()
#set text(size:13pt)
== 5. Computing the count without enumerating words
<computing-the-count-without-enumerating-words>
Use $B = S_z^(w - 1) + S_z^w$ and let
$Q_a = \[ t^a \] det \( I - t B \)$. Then $Q_0 = 1$, and Newton's
identities give

$ a Q_a = - sum_(j = 1)^a Q_(a - j) "tr" \( B^j \) \, #h(2em) \[ t^a \] P_d = 2^(d - a) Q_a . $

The matrices involved are powers of the same shift. The binomial theorem
therefore gives

$ "tr" \( B^j \) = d sum_(0 lt.eq i lt.eq j\
d divides j \( w - 1 \) + i) binom(j, i) z^(\( j \( w - 1 \) + i \) \/ d) . $

For $1 lt.eq j lt.eq d$ at most two indices appear in this sum. Indeed
$S_z^d = z I$, and any power with nonzero displacement modulo $d$ has
zero trace. This is a polynomial-time computation with integer
coefficients. When $d < w - 1$ we can immediately set $N_d \( w \) = 0$.

#strong[Numerical checks.] The accompanying Python code verifies the
orbit counts against exhaustive rotation tests through $n = 12$. It also
checks 7,172 actual block determinants by fraction-free elimination
through $n = 9$. Some totals over widths are

$ O_10 = 329 \, quad O_12 = 1185 \, quad O_20 = 196936 \, quad O_30 = 168498948 . $

#strong[Scope of the formal proof.] The Lean file verifies the general
Cartan determinant and classification, using a different proof over the
integers. It cuts the outgoing edge of a periodic vertex, evaluates the
resulting determinant by whether all vertices reach it, and restores the
cycle contribution by a rank-one determinant identity. The width
criterion and orbit enumeration are proved in Sections 2--5 in prose.

#horizontalrule
#set text(size:11.6pt)

#strong[Related work.] The cycle and winding criterion is closely
related to the resolution-quiver criteria of Nakayama algebra theory.
See
#link("https://arxiv.org/abs/1211.5831")[Dawei Shen, A note on resolution quivers]
and
#link("https://arxiv.org/abs/1911.00626")[Eric Hanson and Kiyoshi Igusa, Resolution quiver and cyclic homology criteria for Nakayama algebras].
The matrix proof and enumeration above are self-contained.
