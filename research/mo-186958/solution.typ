#set document(title: "A determinant for one extra tableau box", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 186958* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) TABLEAUX
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-186958")[Left to Solve · mo-186958] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= A determinant for one extra tableau box
<a-determinant-for-one-extra-tableau-box>
#link("https://mathoverflow.net/questions/186958")[An answer to MathOverflow 186958]
· PythonProgrammer77 with Codex

== 1. Counting by the label in the added box
<counting-by-the-label-in-the-added-box>
Let $lambda = \( lambda_1 \, dots.h \, lambda_n \)$ have $N$ boxes. Fix
a row $r$ and append one box that must follow the final original box of
that row. No column inequality is imposed on the new box. Write $A_m$
for the number of these tableaux with label $m + 1$ in the new box.

Put $b_i = n - i$, $L_i = lambda_i + b_i$ and $q = L_r$. Define the
polynomial matrix
$ M_(i j) \( z \) = sum_(h = u_(i j))^(L_i) frac(z^(h - b_j), \( L_i - h \) ! thin \( h - b_j \) !) \, #h(2em) u_(i j) = cases(delim: "{", max \( b_j \, q \) & i lt.eq r \,, b_j & i > r .) $

#theorem[#strong[Theorem.] For all partitions and rows the full distribution
satisfies
$ A_m = m ! \( N - m \) ! thin \[ z^m \] det M \( z \) \, #h(2em) 0 lt.eq m lt.eq N . $]

Summing gives the answer. For the staircase take
$L_i = 2 \( n - i \) + 1$. For example at
$lambda = \( 4 \, 3 \, 2 \, 1 \)$ and $r = 2$, labels
$7 \, 8 \, 9 \, 10 \, 11$ have counts $40 \, 154 \, 336 \, 552 \, 768$.
The total is $1850$.

=== Cut at the extra label
<cut-at-the-extra-label>
The original boxes already filled when the new label is placed form a
Young diagram $mu subset.eq lambda$ with $\| mu \| = m$. The sole extra
requirement is $mu_r = lambda_r$. The two sides of the cut can be filled
independently using the labels before and after the new one. Thus, with
$f$ counting standard tableaux of the indicated straight or skew shape,

$ A_m = sum_(mu subset.eq lambda \, med \| mu \| = m\
mu_r = lambda_r) f^mu f^(lambda \/ mu) . $

The determinant evaluates all these sums together without listing
subdiagrams.

#pagebreak()
== 2. Proof of the determinant
<proof-of-the-determinant>
For a subdiagram put $h_i = mu_i + b_i$. Use $1 \/ j ! = 0$ for negative
integers $j$. The skew tableau determinant gives

$ frac(f^mu, m !) = det [frac(1, \( h_i - b_j \) !)] \, #h(2em) frac(f^(lambda \/ mu), \( N - m \) !) = det [frac(1, \( L_i - h_j \) !)] . $

For completeness, tableaux correspond to paths incrementing a single
coordinate at each step, keeping the shifted coordinates strictly
decreasing. Multiply the determinant by the factorial of the path
length. Expanding gives a signed sum of unrestricted multinomial path
counts from permuted starting coordinates to the fixed terminal vector.
At the first equality of two coordinates exchange their histories up to
that time. This reverses sign and pairs all paths with a collision.
Strictly decreasing terminal coordinates force any surviving path to
have the original starting order. This proves both formulas.

=== A restricted matrix product
<a-restricted-matrix-product>
Use intermediate indices $0 lt.eq h lt.eq L_1$. The two matrices of the
product have entries

$ U_(i h) = frac(upright(bold(1))_({ i > r med upright("or") med h gt.eq q }), \( L_i - h \) !) \, #h(2em) V_(h j) = frac(z^(h - b_j), \( h - b_j \) !) $

where $V_(h j) = 0$ for $h < b_j$. Clearly $M = U V$. Expand by
Cauchy--Binet with selected indices in decreasing order
$h_1 > dots.h.c > h_n$. Such indices satisfy $h_i gt.eq b_i$. A nonzero
minor of $U$ requires $h_i lt.eq L_i$, since otherwise its first $i$
columns are supported on fewer than $i$ rows. Thus the selected indices
define a subdiagram.

Only the top $r$ rows can use $h gt.eq q$, and they can use nothing
smaller. Hence a contributing choice must have exactly $r$ indices at
least $q$. Equivalently $h_r = L_r$, which says $mu_r = lambda_r$.

#pagebreak()
== 3. Recovering the two tableau factors
<recovering-the-two-tableau-factors>
For such a choice, the unrestricted minor $\[ 1 \/ \( L_i - h_j \) ! \]$
already has a zero block in rows $i > r$ and columns $j lt.eq r$.
Deleting its upper-right block leaves the determinant unchanged by block
triangularity. This deletion implements exactly the restriction defining
$U$.

Every nonzero term of the selected $V$ determinant has the common power

$ sum_i h_i - sum_j b_j = \| mu \| . $

After removing that power we recover the other factorial determinant.
Multiplying the two minors and extracting the coefficient of $z^m$
proves the formula.

=== Exact evaluation in polynomial time
<exact-evaluation-in-polynomial-time>
Every nonzero product from the determinant of $M$ has degree at most
$sum_i L_i - sum_i b_i = N$. Multiply row $i$ by $L_i !$ to make all
entries integral. Indeed the scaled coefficients are

$ frac(L_i !, \( L_i - h \) ! \( h - b_j \) !) = binom(L_i, h) frac(h !, \( h - b_j \) !) . $

Evaluate the scaled determinant at $0 \, 1 \, dots.h \, N$ and
interpolate. Divide out the row factors after multiplying each
coefficient by the two factorials in the theorem. This uses polynomially
many arithmetic operations in $N$. The bit lengths are also polynomial
by the factorial bound on the entries, the determinant expansion bound
on all minors and ordinary finite-difference interpolation. The supplied
program uses fraction-free elimination.

=== A second expression for the total
<a-second-expression-for-the-total>
The beta integral gives
$sum_m A_m = \( N + 1 \) ! integral_0^1 \( 1 - t \)^N det M \( t \/ \( 1 - t \) \) thin d t$.
The integrand extends polynomially to the endpoint. The coefficient
method avoids any numerical quadrature.

For staircases of sizes $3 \, 4 \, 5$ the totals by row are

- $35 \, 30 \, 35$
- $2310 \, 1850 \, 1850 \, 2310$
- $1153152 \, 888832 \, 833280 \, 888832 \, 1153152$

The symmetry follows from transposing the original staircase, which
sends the distinguished box at the end of row $r$ to the end of row
$n + 1 - r$.
