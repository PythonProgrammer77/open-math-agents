#set document(title: "Counting self-avoiding walks in three rows", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 352675* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) LATTICE WALKS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-352675")[Left to Solve · mo-352675] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.6pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Counting self-avoiding walks in three rows
<counting-self-avoiding-walks-in-three-rows>
#link("https://mathoverflow.net/questions/352675")[An answer to MathOverflow 352675]
· PythonProgrammer77 with Codex

== 1. A recurrence of order five
<a-recurrence-of-order-five>
Let $A_n$ count walks starting at $\( 0 \, 0 \)$ in
${ 0 \, dots.h \, n } times { 0 \, 1 \, 2 }$, with unit horizontal or
vertical steps and no vertex visited twice. Every endpoint is allowed.
Include the zero-step walk. To exclude it, subtract one from each
answer.

#theorem[#strong[Theorem.] The ordinary generating function is
$ sum_(n gt.eq 0) A_n z^n = frac(3 - 2 z^2, \( 1 - z \) \( 1 - 2 z - z^2 \) \( 1 - 3 z - z^2 \)) . $]

Equivalently, start with $3 \, 18 \, 79 \, 309 \, 1137$ at indices zero
through four and use

$ A_(n + 5) = 6 A_(n + 4) - 9 A_(n + 3) - A_(n + 2) + 4 A_(n + 1) + A_n . $

The next terms are $4037 \, 14014 \, 47929 \, 162268$. In particular the
exponential growth factor per column is $\( 3 + sqrt(13) \) \/ 2$, from
the unique pole of smallest modulus.

=== Representing a path
<representing-a-path>
Attach an artificial leaf $S$ to the prescribed starting vertex and
another leaf $T$ to the chosen endpoint. The zero-step walk then has two
leaf edges at a single vertex. Viewed as an undirected graph the
selected edges form one simple path from $S$ to $T$. Conversely each
such path is oriented uniquely by the start.

Scan columns from left to right. At a cut, retain the half-edges going
to the right, labeled by their rows $0 \, 1 \, 2$. Also retain $S$ and,
once used, $T$. Every unfinished component is a path between two of
these tags. Its two tags are paired. The geometry inside previous
columns no longer matters for future decisions.

Start with pair $0 S$, viewing the artificial start edge as an incoming
half-edge. Accept only the single pair $S T$ after $n + 1$ columns. Once
this pair occurs, all remaining columns are empty.

#pagebreak()
== 2. The finite calculation
<the-finite-calculation>
For each column choose a subset of its two vertical edges, a subset of
the three outgoing half-edges and, if $T$ is still unused, either no
endpoint or one of the three vertices for $T$. Join these to the
incoming pairing, contracting old paths to single edges. Apply the
following tests.

- Each current vertex has degree zero or two, counting artificial edges.
- Reject any cycle, including two parallel edges after contraction.
- Pair the ends of the surviving paths. Reject $S T$ together with any
  other pair, since a completed path cannot absorb that component.

These rules are exhaustive. Every path prescribes exactly one sequence
of local choices. Conversely the degree rule and cycle rejection give
disjoint paths, and acceptance forces just one. A component can leave a
column and return to it later in the walk, so this also counts walks
with leftward steps.

=== The twelve states
<the-twelve-states>
In the order used by the code, write a vertical bar between pairs. The
states are

$ 0 S \, med S T \, med 0 S \| 1 T \, med 0 S \| 2 T \, med 1 S \, med 1 S \| 2 T \, med 0 S \| 12 \, $
$ 2 S \, med 0 T \| 1 S \, med 0 T \| 2 S \, med 1 T \| 2 S \, med 01 \| 2 S . $

The local choices above give at most $4 dot.op 8 dot.op 4$ trials per
state. The #link("table.txt")[full transition table] lists each row,
with $3 \, 4$ denoting $S \, T$. For instance $0 S$ has three ways to
finish immediately, one per endpoint row. Without placing $T$ it can
continue from any one row, or from row zero with rows one and two
paired. With $T$ placed but still separate the possibilities are
$0 S \| 1 T$ twice, $0 S \| 2 T$ twice and $1 S \| 2 T$ once.

For a column budget $j$, let each state's value be the number of ways to
complete it. At budget zero only $S T$ has value one. Thus the initial
vector is supported at its second entry. Adding a column multiplies the
completion vector by the transition matrix. The following reduction
gives a small calculation independent of the desired strip length.

#pagebreak()
== 3. From twelve states to a scalar formula
<from-twelve-states-to-a-scalar-formula>
The initial vector and all its iterates have the form

$ \( a \, g \, c \, d \, b \, c \, f \, a \, c \, d \, c \, f \)^top . $

Indeed the initial reduced vector $\( a \, b \, c \, d \, f \, g \)$ is
$\( 0 \, 0 \, 0 \, 0 \, 0 \, 1 \)$. Enumerating the local choices in
Section 2 and collecting equal entries gives the following update $T$.

$ a' & = 2 a + b + 3 c + 2 d + f + 3 g \,\
b' & = 2 a + b + 2 c + 2 d + 3 g \,\
c' & = c + d + g \,\
d' & = 2 c + d + g \,\
f' & = a + c + d + f + g \,\
g' & = g . $

The answer $A_n$ is the first entry after $n + 1$ updates. The extra
update accounts for the column at zero.

=== A polynomial identity
<a-polynomial-identity>
For any initial reduced vector $v$, let $e$ select its first entry.
Direct substitution in the six linear rules gives

$ e \( T^5 - 6 T^4 + 9 T^3 + T^2 - 4 T - I \) = 0 . $

Applying this to $T^(n + 1) v$ gives the claimed recurrence. The first
five updates give the five stated starting values. Multiplying the
generating series by $1 - 6 z + 9 z^2 + z^3 - 4 z^4 - z^5$ now leaves
$3 - 2 z^2$, proving the formula.

=== Checks
<checks>
The companion program generates the pairing states and their transitions
directly. It compares the resulting counts with a separate depth-first
search for $0 lt.eq n lt.eq 7$ and with the scalar recurrence through
$n = 100$. The Lean file gives all twelve transition rows explicitly and
checks the compression, recurrence and starting values.
