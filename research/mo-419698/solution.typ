#set document(title: "Odd descent classes by binary elimination", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 419698* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) DESCENT SETS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-419698")[Left to Solve · mo-419698] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.6pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Odd descent classes by binary elimination
<odd-descent-classes-by-binary-elimination>
#link("https://mathoverflow.net/questions/419698")[An answer to MathOverflow 419698]
· PythonProgrammer77 with Codex

== 1. A formula on two consecutive levels
<a-formula-on-two-consecutive-levels>
Let $f \( n \)$ count descent sets of permutations of $\[ n \]$ whose
multiplicities are odd. Write $k$ for the number of one-bits in $n$ and
$N = 2^k - 2$. The following formula removes two entire levels of the
Boolean lattice from the search.

#theorem[#strong[Result.] For $k gt.eq 3$, take the sets $X \, Y$ of subsets of
$\[ k \]$ of sizes $r = floor.l \( k - 1 \) \/ 2 floor.r$ and $r + 1$.
For each choice $O$ of vertices on the other nonempty proper levels
compute the signed weight $W \( O \)$ of Section 2 by one binary linear
system. Then
$ f \( n \) = 2^(n - 1 - N) frac(2^N - sum_O W \( O \), 2) . $ For
$k = 1 \, 2$ the answers are $2^(n - 1)$ and $2^(n - 2)$ respectively.]

=== Why Boolean chains appear
<why-boolean-chains-appear>
For a set $S$ of allowed descents, splitting the positions at $S$ gives
blocks of lengths $d_1 \, dots.h \, d_j$. Permutations with descent set
contained in $S$ number $binom(n, d_1 \, dots.h \, d_j)$ since each
block must increase. Over the two-element field, expanding
$\( x_1 + dots.h.c + x_j \)^n$ as a product of powers indexed by the
one-bits shows this coefficient is odd exactly when the bits are
distributed disjointly among the blocks.

The partial sums are then a chain of nonempty proper subsets of the $k$
bits. Conversely every such chain gives one odd coefficient.
Inclusion-exclusion for the exact descent set loses its signs modulo
two. Hence the parity for $S$ equals the parity of the number of chains
in the vertices selected by $S$, including the empty chain. The
$n - 1 - N$ positions outside the lattice are free.

This is the standard bit reduction. See Chebikin, Ehrenborg, Pylyavskyy
and Readdy,
#link("https://www.ms.uky.edu/~mread2/Papers/cyclotomic_factors.pdf")[Cyclotomic factors of the descent set polynomial].
The one-bit lattice has no proper vertices. For two bits the parity is
one plus the number of selected singletons modulo two.

#pagebreak()
== 2. The signed weight
<the-signed-weight>
Work over $bb(F)_2$. Fix the outer selection $O$. Let $c$ be its chain
parity. For a middle vertex $v$, let $p_v$ and $q_v$ count chains in $O$
strictly below and strictly above $v$ respectively, modulo two. Each
count includes the empty chain.

Let $x \, y$ be the two vectors of middle-level selection bits, indexed
by $X \, Y$. A chain uses at most one vertex of each level. There can be
no intermediate rank between those two vertices. Thus the full parity is

$ P \( x \, y \) = c + a^top x + b^top y + x^top D y \, $
$ a_i = p_i q_i \, quad b_j = p_j q_j \, quad D_(i j) = p_i q_j upright(bold(1))_({ i subset j }) \, #h(2em) i in X \, med j in Y . $

The weight $W \( O \)$ is the sum of $\( - 1 \)^(P \( x \, y \))$ over
all $x \, y$. For fixed $y$ the sum over $x$ cancels unless $D y = a$,
when all $2^(\| X \|)$ signs agree. Therefore the following rule is
exact.

+ If $D y = a$ is inconsistent, return zero.
+ If $b$ is outside the row space of $D$, return zero. Indeed some
  $u in ker D$ has $b^top u = 1$, and translation by $u$ pairs opposite
  signs.
+ Otherwise take any solution $y_0$ and return
  $ W \( O \) = \( - 1 \)^(c + b^top y_0) thin 2^(\| X \| + \| Y \| - "rank" D) . $

In the last case the sign is constant on the whole solution space. These
three tests are just elimination of the equations followed by reduction
of the affine expression $c + b^top y$ using the same pivots.

Summing the weights gives the number of even selections minus the number
of odd ones, proving Section 1. The number of linear systems is at most
$2^(N - \| X \| - \| Y \|)$. The work per system is polynomial in $2^k$.

#pagebreak()
== 3. Computing the outer data
<computing-the-outer-data>
For a vertex $v$ in the selected lower levels, let $l_v$ count chains
ending at $v$ modulo two. On the upper levels define $u_v$ by chains
starting there. Compute bottom up and top down respectively,

$ l_v = 1 + sum_(w subset.neq v) l_w \, #h(2em) u_v = 1 + sum_(w supset.neq v) u_w $

with unselected terms zero. The same right sides at a middle vertex give
$p_v \, q_v$. To obtain $c$, count upper-only chains including the empty
one, then chains with last lower vertex $v$. This gives

$ c = 1 + sum_w u_w + sum_v l_v (1 + sum_(w supset.neq v) u_w) . $

The $v$ and $w$ sums here run over lower and upper levels, respectively.
If the recurrence at a vertex would give zero, its selection is
irrelevant to all future parity data. Skip that choice with multiplicity
two.

=== Six one-bits
<six-one-bits>
At $k = 6$ the middle levels are 2 and 3. The outside selection consists
of singletons, complements of singletons and complements of pairs. Write
$L \, M$ for the index sets of chosen singletons and chosen complements
of singletons. Up to relabeling we need only $\| M \|$, $\| L inter M \|$
and $\| L \\ M \|$. Their multiplicity is the product of the three
successive binomial choices.

A complementary pair indexed by ${ i \, j }$ has upper chain count
$1 + \[ i in M \] + \[ j in M \]$ when selected. Therefore pairs
crossing the cut $M$ contribute only a power of two. Enumerate subsets
of the other pairs. This leaves 488,192 systems in total.

The program gives $f \( 15 \) = 7424$,
$f \( 31 \) = 523108352 = 2^17 dot.op 13 dot.op 307$, and

$ f \( 63 \) = 2290502554263486464 = 2^36 dot.op 11 dot.op 1031 dot.op 2939 . $

These agree with the corrected values in the original discussion. In
particular the factor at 31 is 13. The method is exact for every $n$,
though the number of systems remains large when $k$ grows.
