#set document(title: "Counting sequences of multisets up to relabeling", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 392387* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) ENUMERATION
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-392387")[Left to Solve · mo-392387] #h(1fr) #context counter(page).display() / 3])
#set text(size:13.45pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Counting sequences of multisets up to relabeling
<counting-sequences-of-multisets-up-to-relabeling>
#link("https://mathoverflow.net/questions/392387")[An answer to MathOverflow 392387]
· PythonProgrammer77 with Codex

== 1. A structure on the finite set itself
<a-structure-on-the-finite-set-itself>
On an $n$-element set $X$, take a finite word of multisets of $X$,
allowing the empty word. Write $v_i \( a \)$ for the multiplicity of $a$
in position $i$, starting at zero. Impose two rules.

+ Each multiplicity $v_i \( a \)$ is at most $n + 1 + i$.
+ No earlier multiset is contained in a later one. Thus if $i < j$, some
  $a in X$ has $v_i \( a \) > v_j \( a \)$.

A morphism is a bijection of carriers preserving every multiset in
order. Bijections transport words by relabeling. This gives a groupoid
and a faithful forgetful functor to finite sets. The isomorphism classes
of size $n$ are precisely the orbits under simultaneous permutation of
the $n$ coordinates.

#theorem[#strong[Theorem.] Their number $C \( n \)$ is finite and computable. It
satisfies $C \( n \) gt.eq A \( n \, n \) + 1$, where $A$ is the usual
two-argument Ackermann function. Thus $C$ eventually exceeds every
primitive recursive function, answering the alternative in the question.]

The objects are controlled bad sequences in the setting of Dickson's
lemma. For independent mathematical uses and length bounds see D.
Figueira, S. Figueira, S. Schmitz and Ph. Schnoebelen,
#link("https://arxiv.org/abs/1007.2989")[Ackermannian and primitive-recursive bounds with Dickson's lemma].
We count all words up to relabeling, so a long word yields many
different objects.

=== Why only finitely many?
<why-only-finitely-many>
The tree of allowed prefixes is finitely branching by rule 1. An
infinite branch would contradict Dickson's lemma. Indeed, in any
infinite sequence of natural numbers either some value occurs infinitely
often or one can extract a strictly increasing subsequence. Successively
taking infinite nondecreasing subsequences for all $n$ coordinates
produces a comparable pair, violating rule 2. An infinite finitely
branching tree would have an infinite branch by repeatedly choosing a
child with infinitely many descendants. Hence the whole tree is finite.

#pagebreak()
== 2. Producing many isomorphism classes
<producing-many-isomorphism-classes>
Use the convention

$ A \( 0 \, m \) = m + 1 \, #h(2em) A \( d + 1 \, 0 \) = A \( d \, 1 \) \, $

$ A \( d + 1 \, m + 1 \) = A \( d \, A \( d + 1 \, m \) \) . $

Call $s$ the initial bound when rule 1 reads $v_i \( a \) lt.eq s + i$.
We prove that for $d gt.eq 1$ and $m gt.eq 0$ there is a legal word in
$d$ coordinates, with initial bound $m + 1$, of length at least
$A \( d \, m \)$. Increasing the initial bound always preserves
legality.

=== The concatenation step
<the-concatenation-step>
Take a word of length $L$ on $d + 1$ coordinates with initial bound $s$.
Increase its first coordinate everywhere by one. Append a word in $d$
coordinates with initial bound $s + 1 + L$, inserting a zero as its
first coordinate. The result is legal with initial bound $s + 1$. Within
each block the inequalities witnessing rule 2 survive, and across blocks
the first coordinate witnesses the strict drop.

=== Induction on the dimension and then on the argument
<induction-on-the-dimension-and-then-on-the-argument>
In one dimension take $m + 1 \, m \, dots.h \, 0$, of length
$m + 2 = A \( 1 \, m \)$.

Suppose the claim holds in dimension $d$. In dimension $d + 1$, for
$m = 0$ start with a single zero vector at bound zero. Apply the
concatenation step with the dimension-$d$ word for argument one. The
initial bound becomes one, and the appended block alone has length at
least $A \( d \, 1 \)$.

For the successor step use the word just obtained for argument $m$ as
the first block. Its length $L$ is at least $q = A \( d + 1 \, m \)$.
The second block can use the dimension-$d$ construction for argument
$q$, since $q + 1 lt.eq m + 2 + L$. This gives at least
$A \( d \, q \) = A \( d + 1 \, m + 1 \)$ letters and proves the
induction.

Taking $d = m = n gt.eq 1$, the prefixes including the empty word are
pairwise nonisomorphic because their lengths differ. When $n = 0$ there
are exactly two words. This proves the bound in every size.

#pagebreak()
== 3. Computing the count
<computing-the-count>
Enumerate the finite prefix tree from Section 1. Store each word as a
matrix and sort its columns lexicographically. Equality of the sorted
matrices is exactly isomorphism. Counting the distinct matrices computes
$C \( n \)$ without supplying a stopping bound or any precomputed values
of $A$.

There is also an enumeration using fewer coordinates. Let
$L \( k \, s \, j \)$ count labeled legal words of length $j$ on $k$
coordinates with initial bound $s$. Let $c \( n \, k \)$ count
permutations of $n$ letters with $k$ cycles. The number $C_j \( n \)$ of
isomorphism classes of length $j$ is

$ C_j \( n \) = frac(1, n !) sum_(k = 0)^n c \( n \, k \) L \( k \, n + 1 \, j \) . $

Indeed, a permutation fixes a word exactly when every row is constant on
each cycle. Collapsing equal coordinates preserves both rules. The
initial bound still depends on the original $n$. Averaging fixed point
counts proves the formula.

=== First values and checks
<first-values-and-checks>
For one color we count decreasing subsequences of $2 \, 1 \, 0$, giving
$C \( 1 \) = 8$. For two colors, the counts at lengths zero through four
are

$ 1 \, quad 10 \, quad 105 \, quad 1186 \, quad 13038 . $

For three colors, lengths zero through two give $1 \, 35 \, 3420$. The
code checks these finite lists by both methods. Even small inputs can
produce very large trees.

=== Growth
<growth>
For every primitive recursive unary function $f$, some fixed $r$
satisfies $f \( n \) < A \( r \, n \)$ for all $n$. See the
#link("https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Computability/Ackermann.lean")[formal majorization theorem in Mathlib].
For $n gt.eq r$, monotonicity in the first argument gives
$f \( n \) < A \( n \, n \) < C \( n \)$. The accompanying proof checks
this conclusion for the quotient by all relabelings.
