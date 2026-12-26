#set document(title: "A local bijection for the two tableau comajor indices", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 385374* #h(1fr) ALGEBRAIC COMBINATORICS #h(0.7em) / #h(0.7em) YOUNG TABLEAUX
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-385374")[Left to Solve · mo-385374] #h(1fr) #context counter(page).display() / 2])
#set text(size:12.65pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:16.4pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
#set table(stroke:0.4pt + rgb("#9bafb8"),fill: (x,y) => if y == 0 {rgb("#ddefec")} else if calc.even(y) {rgb("#f1f5f7")}, inset:(x:10pt,y:4.5pt))
= A local bijection for the two tableau comajor indices
<a-local-bijection-for-the-two-tableau-comajor-indices>
#link("https://mathoverflow.net/questions/385374")[Sam Hopkins's MathOverflow question 385374]
· PythonProgrammer77 with Codex

== 1. The map
<the-map>
Let $T$ be a standard Young tableau of shape
$lambda = \( lambda_1 \, dots.h \, lambda_h \)$ in English notation,
with $n$ cells. A Schur descent at $i$ means that $i + 1$ is lower than
$i$. A natural descent means that $i + 1$ is higher. Each contributes
$n - i$ to its respective comajor index.

#theorem[#strong[Theorem.] The following fixed sequence of comparisons gives a
bijection $phi.alt$ of the standard tableaux of shape $lambda$
satisfying

$ upright(c o m a j)_N \( phi.alt \( T \) \) = upright(c o m a j)_S \( T \) - sum_(r = 1)^h \( r - 1 \) lambda_r . $

]
#strong[Rule.] For each $k = 2 \, 3 \, dots.h \, h - 1$, visit rows
$h \, h - 1 \, dots.h \, k + 1$ in that order. Visit the cells of each
such row from left to right. For each visited cell $v$, scan rows
$k - 1 \, k - 2 \, dots.h \, 1$ in that order, each from right to left.
At each scanned cell $u$, #strong[swap the entries of $u$ and $v$ if
they differ by exactly one]. Use their current entries at every
comparison.

There are no comparisons when $h lt.eq 2$. The inverse reads the same
sequence backward. The map uses only the input tableau and a schedule
determined by its shape.

#strong[Why each swap is legal.] The two cells are at least two rows
apart. They share no horizontal or vertical adjacency. Interchanging
consecutive integers changes their mutual order only, so it preserves
each required inequality. Every comparison is therefore an involution on
standard tableaux.

#strong[Example.] In shape $\( 3 \, 2 \, 1 \)$, compare the bottom cell
to the top row from right to left. The first comparison swaps 5 with 4.
The remaining comparisons do nothing.

#let boxrow(x) = stack(dir:ltr,spacing:0pt,
  ..x.map(i=>box(width:24pt,height:24pt,fill:if i==4 or i==5 {rgb("#ccede8")}else{rgb("#f1f5fa")},
    stroke:0.48pt+ink,align(center+horizon,text(weight:"bold",fill:if i==4 or i==5 {sea}else{ink},str(i))))))
#let shape(top,bottom) = grid(columns:(auto,),align:left,row-gutter:0pt,boxrow((1,2,top)),boxrow((3,6)),boxrow((bottom,)))
#align(center,grid(columns:(auto,auto,auto),gutter:20pt,align:horizon,
  shape(4,5),text(fill:sea,size:20pt)[⟶],shape(5,4)))
The Schur descents of the input are $2 \, 4$ and the only natural
descent of the output is $4$. Thus the two comajor indices are $6$ and
$2$, with difference $b \( 3 \, 2 \, 1 \) = 4$.

#pagebreak()
#set text(size:12.9pt)
== 2. Proof of the comajor identity
<proof-of-the-comajor-identity>
Order the cells in a list $L$. Read the cells of the tableau in entry
order, from 1 through $n$. Count a descent when the next cell comes
earlier in $L$, with weight $n - i$ as before. Within each row keep the
cells in left-to-right order. If the row blocks of $L$ run from bottom
to top, we get Schur comajor. If they run from top to bottom, we get
natural comajor.

#strong[Exchange adjacent cells of the list.] When two cells at least
two rows apart are adjacent in $L$, exchange their places in $L$ and
apply the comparison rule to the tableau. This preserves the entire
descent set. If the entries are nonconsecutive, no tested pair changes
order. If they are consecutive, their exchange in both lists preserves
the sequence of list positions read in entry order.

#strong[Move the first cell of the list to the end.] Keep the tableau
fixed. If that cell holds $j > 1$, its preceding comparison at $j - 1$
loses a descent and its following comparison at $j$ gains one. For
$j = n$ the latter contribution is zero. The net loss is always
$\( n - j + 1 \) - \( n - j \) = 1$.

#strong[Combine the operations.] Start with rows $h \, dots.h \, 1$ and
use stages $k = 1 \, dots.h \, h - 1$. Before stage $k$ the row blocks
are

$ \( 1 \, dots.h \, k - 1 \) quad \( h \, h - 1 \, dots.h \, k + 1 \) quad \( k \) . $

Exchange the first two blocks by moving each cell of the second block,
in list order, leftward across the first block in reverse list order.
Their row gaps are at least two. These are exactly the comparisons on
page one, with an empty first block at $k = 1$.

Now move the entire new first block to the end, one first cell at a
time. These cells are below row $k$, so none holds 1. The cost falls by
$sum_(r > k) lambda_r$. The list is now
$1 \, dots.h \, k \, h \, dots.h \, k + 1$, as needed for the next
stage. The final order is natural. Each row $r$ has moved to the end
$r - 1$ times, proving the theorem.

#horizontalrule
#set text(size:10.8pt)

#strong[Bonus question.] Schützenberger evacuation in Stanley's
convention reverses Schur descents, sending $i$ to $n - i$, so it takes
Schur comajor to Schur major. Indeed, reverse-complementing a
permutation reverses its descent positions and evacuates both tableaux
under RSK. Use the recording tableau, whose descents are those of the
permutation. See
#link("https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p18/pdf#page=6")[Pon and Wang, Remark 2.12],
where this convention is called dual evacuation.
