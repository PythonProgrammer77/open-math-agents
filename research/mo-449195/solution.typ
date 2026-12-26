#set document(title: "Twisted swaps from axial reflections", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 449195* #h(1fr) ALGEBRA #h(0.7em) / #h(0.7em) SYMMETRY
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-449195")[Left to Solve · mo-449195] #h(1fr) #context counter(page).display() / 2])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Twisted swaps from axial reflections
<twisted-swaps-from-axial-reflections>
#link("https://mathoverflow.net/questions/449195")[An answer to MathOverflow 449195]
· PythonProgrammer77 with Codex

== 1. A geometric occurrence
<a-geometric-occurrence>
Let $E$ be a set with an involution $a mapsto macron(a)$. Begin with a
finite set without fixed points. Give each antipodal pair its own
coordinate axis. The elements of $E$ are now the vertices
$plus.minus e_i$ of a cross-polytope, with the involution acting by
negation.

For a unit vector $a$ use the symmetry of the sphere at $a$,
$ s_a \( x \) = 2 chevron.l a \, x chevron.r a - x . $

#theorem[#strong[Answer.] Exchange the two vertices and reflect each in the axis
of the other. The resulting map
$ \( a \, b \) mapsto \( s_a \( b \) \, s_b \( a \) \) $ is exactly the
proposed twisted adjacent transposition.]

Indeed $s_a$ fixes the line through $a$ pointwise and negates its
orthogonal complement. Vertices on the same axis simply exchange places.
Vertices on different axes exchange places and both signs reverse. These
maps come from the diagonal sign changes in the symmetry group of the
cross-polytope.

To include fixed points, use one axis per involution orbit and identify
the two ends of each axis representing a singleton. The action descends
because $s_a = s_(- a)$ and $s_a \( - x \) = - s_a \( x \)$. For any
infinite set one can use the same construction on finitely supported
vectors with the orbits as coordinate indices. Every word involves only
finitely many axes.

=== An occurrence in algebra
<an-occurrence-in-algebra>
Write $L_a \( b \) = s_a \( b \)$ on this quotient set. The maps $L_a$
are commuting involutions, and $L_(L_a \( b \)) = L_b$. The operation
$a compose b = L_a \( b \)$ is a 2-reductive rack. In particular, the
two identities give left distributivity directly. The associated
involutive Yang--Baxter map $\( L_a b \, L_(L_a b)^(- 1) a \)$ reduces
to $\( L_a b \, L_b a \)$.

#pagebreak()
== 2. The standard construction and explicit conjugacy
<the-standard-construction-and-explicit-conjugacy>
For a literature reference, see Jedlička, Pilitowska and
Zamojska-Dzienio,
#link("https://arxiv.org/pdf/1901.01471")[The construction of multipermutation solutions of the Yang--Baxter equation of level 2],
Definitions 3.4--3.5 and Theorem 3.6.

With at least two involution orbits, assign each orbit $j$ a group
$A_j$, trivial for a singleton and cyclic of order two for a pair. In
the paper's construction the translation constants in column $j$ are
zero on the diagonal and the nonzero element of $A_j$ off the diagonal
when $\| A_j \| = 2$. In a trivial column every constant is zero. These
constants generate their respective column groups. The operation on
$b in A_j$ by an element of $A_i$ adds precisely that constant. This
reproduces $L_a$. For a single orbit the swap is ordinary.

=== The prefix that matters
<the-prefix-that-matters>
There is an explicit answer to the untwisting suggestion in the original
comments. For a word $x$ define
$ m_i = \# { j < i : x_j in.not { x_i \, macron(x)_i } } \, #h(2em) U \( x \)_i = "bar"^(thin m_i) \( x_i \) . $

Compare each preceding letter to the #strong[current] letter. For
example in $\( a \, a \, b \)$ with $b$ on a different axis, the
exponent on $b$ is two.

The map $U$ is an involution since it preserves every orbit label. For
adjacent letters $a \, b$ let $P$ be the product of the $L$ maps for the
preceding letters. Before the twisted swap their transformed entries are
$P a \, P L_a b$. Afterwards they are

$ P L_a b \, #h(2em) P L_(L_a b) L_b a = P a . $

The tail is unchanged because the product contributed by the pair is
unchanged. Thus $U$ simultaneously conjugates all twisted adjacent
exchanges to the usual transpositions. This proves the claimed action
and gives a concrete equivariant bijection with ordinary words.
