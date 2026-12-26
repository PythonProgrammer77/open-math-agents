#set document(title: "Joint ranks, lattice paths and Fibonacci necklaces", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 466282* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) NECKLACES
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-466282")[Left to Solve · mo-466282] #h(1fr) #context counter(page).display() / 3])
#set text(size:13.1pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Joint ranks, lattice paths and Fibonacci necklaces
<joint-ranks-lattice-paths-and-fibonacci-necklaces>
#link("https://mathoverflow.net/questions/466282")[An answer to MathOverflow 466282]
· PythonProgrammer77 with Codex

== 1. A path interpretation of the merge
<a-path-interpretation-of-the-merge>
Use positive indices. Given two strictly increasing unbounded sequences
$f \, g$, trace a staircase from the origin. At an $f$ event go right
and at a $g$ event go up. At ties go right first. This is the path of
the two counting functions, with simultaneous jumps resolved
horizontally first.

The $i$-th horizontal step and the $j$-th vertical step occur at times
$ A \( i \) = i + \# { j : g \( j \) < f \( i \) } \, #h(2em) B \( j \) = j + \# { i : f \( i \) lt.eq g \( j \) } . $

These are complementary increasing sequences because a unit step has
exactly one direction. Conversely any partition of the positive integers
into two infinite increasing sequences specifies such a path. If
$d \( j \) = B \( j \) - j$ is the horizontal position of the $j$-th
rise, then $A \( i \) - i = \# { j : d \( j \) < i }$. Thus the
construction exchanges a monotone function and its discrete inverse.
Straight-line examples include Beatty sequences. For the wider context
see C. Kimberling,
#link("https://www.fq.math.ca/Papers1/49-3/KimberlingGeneralized.pdf")[Beatty sequences and Wythoff sequences, generalized].

=== The sequences in the question
<the-sequences-in-the-question>
For $f \( i \) = 3 i$ and $g \( j \) = j \( j + 1 \) \/ 2$, the vertical
and horizontal times are
$ B \( j \) = j + ⌊frac(j \( j + 1 \), 6)⌋ \, #h(2em) A \( i \) = i + ⌊frac(sqrt(24 i - 7) - 1, 2)⌋ . $

Indeed $g \( j \) < 3 i$ is equivalent to $j \( j + 1 \) lt.eq 6 i - 2$.
The strict inequality matters at every tie.

#theorem[#strong[Result.] #link("https://oeis.org/A186355")[A186355] consists of
the term $1$ followed by #link("https://oeis.org/A089108")[A089108]. In
particular these ranks have a second, algebraic interpretation. For
$r gt.eq 1$ we have $B \( r + 1 \) = G_4^(\( r \))$ in Moree's notation.]

#pagebreak()
== 2. Why the Fibonacci sequence appears
<why-the-fibonacci-sequence-appears>
A letter is a tiling of a row by monomers and dimers. The weight is its
length and the empty tiling is allowed. The generating function of
letters is $F \( z \) = 1 \/ \( 1 - z - z^2 \)$, by considering the
first tile.

Count necklaces of $r$ such letters with total weight three, identifying
rotations and requiring no nonidentity rotation to fix a word. There are
three cases.

- A single letter has weight three. There are three tilings, giving
  three necklaces.
- One letter has weight two and another has weight one. Root at the
  former. There are two tilings for it and $r - 1$ positions for the
  latter, giving $2 \( r - 1 \)$.
- Three letters have weight one. Their successive cyclic gaps
  $a \, b \, c$ are positive and sum to $r$. The only periodic case is
  $a = b = c$, which must be excluded.

In the third case each nonconstant triple has exactly one rotation with
$a < b$ and $a lt.eq c$. For a unique minimum start there. For a
repeated minimum start at the copy followed by the larger entry. With
$a$ fixed the possible $b$ run from $a + 1$ through $r - 2 a$. Thus the
count is

$ D \( r \) = sum_(a gt.eq 1) max \( 0 \, r - 3 a \) . $

Let $C \( r \) = 3 + 2 \( r - 1 \) + D \( r \)$ be the total. The gap
sum satisfies $D \( r + 3 \) = D \( r \) + r$, whence
$C \( r + 3 \) = C \( r \) + r + 6$. The rank formula gives
$B \( j + 3 \) = B \( j \) + j + 5$, so $B \( r + 1 \)$ satisfies the
same recurrence as $C \( r \)$. The first three values agree at
$3 \, 5 \, 7$. This proves the identity for all lengths.

=== The link to the algebraic definition
<the-link-to-the-algebraic-definition>
In #link("https://arxiv.org/pdf/math/0311205")[Moree's paper], equation
(2) and the definition following it give
$ G_4^(\( r \)) = 1 / r \[ z^3 \] sum_(d divides r) mu \( d \) F \( z^d \)^(r \/ d) . $

A word repeated $d$ times contributes to the $d$-term. Möbius inversion
retains exactly the words with repetition number one. Each of their
rotation classes has size $r$, giving precisely $C \( r \)$ above.

#pagebreak()
== 3. A direct coefficient check
<a-direct-coefficient-check>
Only divisors $1$ and possibly $3$ can contribute in the weight-three
formula. Expanding the letter series through degree three gives

$ \[ z^3 \] F \( z \)^r = 3 r + 2 r \( r - 1 \) + binom(r, 3) . $

When $3 divides r$ the subtracted term is
$\[ z^3 \] F \( z^3 \)^(r \/ 3) = r \/ 3$. Consequently

$ G_4^(\( r \)) = 2 r + 1 + frac(\( r - 1 \) \( r - 2 \), 6) - upright(bold(1))_({ 3 divides r }) / 3 . $

The last subtraction exactly removes the fractional part. Since
$\( r + 1 \) \( r + 2 \) = \( r - 1 \) \( r - 2 \) + 6 r$, this is again

$ r + 1 + ⌊frac(\( r + 1 \) \( r + 2 \), 6)⌋ = B \( r + 1 \) . $

This settles the comparison posed in the OEIS comment about the extra
initial one. It also illustrates how the same sequence can arise from
two different questions, one about the positions of rises of a monotone
path and one about primitive cyclic words.

=== Numerical checks
<numerical-checks>
The first vertical times are
$1 \, 3 \, 5 \, 7 \, 10 \, 13 \, 16 \, 20 \, 24 \, 28$. The first
horizontal times are
$2 \, 4 \, 6 \, 8 \, 9 \, 11 \, 12 \, 14 \, 15 \, 17$. In the first ten
positions the rising steps are at $1 \, 3 \, 5 \, 7 \, 10$ and all
others go right.

The companion program generates the tagged merge directly for 100,000
steps. It enumerates decorated words and their rotations through
necklace length 24, and checks the coefficient computation through
length 10,000.
