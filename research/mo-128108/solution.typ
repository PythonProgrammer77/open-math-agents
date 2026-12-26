#set document(title: "The commutator determinant as a Schubert divisor pullback", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 128108* #h(1fr) ALGEBRAIC GEOMETRY #h(0.7em) / #h(0.7em) REPRESENTATION THEORY
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-128108")[Left to Solve · mo-128108] #h(1fr) #context counter(page).display() / 4])
#set text(size:12.4pt,fill:ink)
#set par(leading:0.59em,spacing:0.99em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= The commutator determinant as a Schubert divisor pullback
<the-commutator-determinant-as-a-schubert-divisor-pullback>
An answer to
#link("https://mathoverflow.net/questions/128108")[J. M. Landsberg's question on MathOverflow]
\
PythonProgrammer77 with Codex · 25 December 2026

== 1. A fixed incidence condition
<a-fixed-incidence-condition>
Let $V$ have dimension $n gt.eq 2$ over $bb(C)$, put
$L = "End" \( V \)$, and take $E in "Gr" \( k \, frak(s l) \( V \) \)$
with $k = 2 q$. In a basis $X_1 \, dots.h \, X_k$ of $E$, let $B_E$ have
blocks $\[ X_i \, X_j \] = X_i X_j - X_j X_i$. Adjoin the identity to
form $F = bb(C) I ⊕ E$. Write $F^perp$ for its annihilator in $L$
under $"tr" \( Z Y \)$.

In $W = L ⊗ V$, let $tau$ exchange the two vector factors,
leaving the covector in place. Thus
$tau \( \( x ⊗ phi.alt \) ⊗ v \) = \( v ⊗ phi.alt \) ⊗ x$.
Define two subspaces of $W ⊕ W$ by

$ P_E = \( F ⊗ V \) ⊕ \( F^perp ⊗ V \) \, #h(2em) Gamma = { \( T \, tau T \) : T in W } . $

#theorem[#strong[Theorem.] The corank of $B_E$ equals $dim \( P_E ∩ Gamma \)$.
The determinant of $B_E$ cuts out the pullback under $E mapsto P_E$ of
the Schubert divisor of $n^3$-planes meeting the fixed graph $Gamma$
nontrivially. This holds with multiplicities.]

Both planes have dimension $n^3$ by perfection of the trace pairing. The
map to the Grassmannian is algebraic since sum with the identity line,
annihilator and tensor product here give subbundles of constant rank.
All constructions commute with the natural $"GL" \( V \)$-action.

#strong[Proof.] On the target Grassmannian the Schubert equation is the
determinant of the projection of the moving plane to
$\( W ⊕ W \) \/ Gamma$. Indeed, this is the Plücker coordinate
obtained by wedging a basis of the moving plane with a fixed basis of
$Gamma$, up to a constant.

Identify the quotient with $W$ using $\( T \, U \) mapsto tau T - U$.
The restriction to $P_E$ is minus the identity on the second summand
into $F^perp ⊗ V$. Eliminating that summand leaves the square
map

$ M_F : F ⊗ V arrow.r F^(∗) ⊗ V \, #h(2em) T mapsto tau T med "mod" med \( F^perp ⊗ V \) . $

The identification uses the trace pairing. For $Y \, Z in F$,
contraction of $tau \( Z ⊗ v \)$ against $Y$ gives $Z Y v$,
as one sees first for $Z = x ⊗ phi.alt$. Thus in the frame
$I \, X_1 \, dots.h \, X_k$ the matrix is

$ M_F = mat(delim: "(", I, \( X_j \)_j; \( X_i \)_i, \( X_j X_i \)_(i j)) . $

The Schur complement of $I$ has blocks $X_j X_i - X_i X_j$. Consequently
$det M_F = \( - 1 \)^(k n) det B_E$. Invertible block operations
preserve nullity and change local equations only by units. This proves
both claims. In particular, a kernel vector $\( v_j \)$ corresponds to
$\( T \, tau T \)$ with

$ T = sum_j X_j ⊗ v_j - I ⊗ sum_j X_j v_j . $

#pagebreak()
#set text(size:12.7pt)
== 2. The split Casimir and the two-plane case
<the-split-casimir-and-the-two-plane-case>
The graph description has a version entirely inside
$frak(g) ⊗ V$, where $frak(g) = frak(s l) \( V \)$. Choose
trace-dual bases $A_r \, A^r$ of $frak(g)$ and use the split Casimir for
the adjoint and defining representations,

$ Omega = sum_r "ad" \( A_r \) ⊗ A^r . $

Pairing the first factor of $Omega \( X ⊗ v \)$ with
$Y in frak(g)$ gives

$ sum_r "tr" \( Y \[ A_r \, X \] \) A^r v = \[ X \, Y \] v . $

Indeed, cyclicity changes the trace to $"tr" \( \[ X \, Y \] A_r \)$.
Restricting the input to $E ⊗ V$ and pairing the output with
$E$ therefore gives $- B_E$. A kernel tensor is one that $Omega$ carries
into $E^(perp_(frak(g))) ⊗ V$, using the trace orthogonal in
$frak(g)$.

#strong[The action on the summands.] Write
$c \( X ⊗ v \) = X v$ and
$t \( X ⊗ v \) = "tr" \( X \) v$ on $W$. The contraction
calculation in Section 1 gives

$ Omega \( T \) = tau \( T - I ⊗ c \( T \) \) #h(2em) \( T in frak(g) ⊗ V \) . $

In fact $t tau = c$ and $c tau = t$, so the right side has trace zero
and pairs with $Y$ as above. On $ker t ∩ ker c$ the operator is just
the flip. On the copy of $V$ given by

$ J \( v \) = tau \( I ⊗ v \) - n^(- 1) I ⊗ v $

it acts by $- n$, by direct substitution. Since
$c J = \( n - n^(- 1) \) "id"_V$, these subspaces split
$ker t = frak(g) ⊗ V$. Thus $Omega$ is invertible and the
corank is also

$ dim \( Omega \( E ⊗ V \) ∩ \( E^(perp_(frak(g))) ⊗ V \) \) . $

#strong[Two-planes.] For $k = 2$ put $C = \[ X_1 \, X_2 \]$. The
off-diagonal blocks are $C \, - C$, so the determinant is
$\( det C \)^2$ and the corank is $2 dim ker C$. The bracket is linear
on $⋀^2 frak(g)$. In Plücker coordinates we therefore get twice
the divisor obtained by pulling back the ordinary determinant polynomial
along this linear map. This description includes the abelian planes,
where the bracket itself vanishes.

For $n = 2$ this has a concrete interpretation in the projective plane
$bb(P) \( frak(s l)_2 \)$. The nilpotent conic has equation
$"tr" \( Z^2 \) = 0$. The line $bb(P) \( E \)$ has pole $\[ C \]$ for
this conic since $C$ is trace-orthogonal to both generators. Here
$C eq.not 0$ because the centralizer of a nonscalar two-by-two matrix is
spanned by it and $I$ (use a cyclic vector). Every bivector in dimension
three is decomposable, so the bracket is a linear isomorphism here. The
line is tangent exactly when its pole lies on the conic. Thus the
equation defines the #strong[dual conic with multiplicity two],
supported on the curve of tangent lines.

#pagebreak()
#set text(size:11.9pt)
== 3. Nonvanishing by interpolation
<nonvanishing-by-interpolation>
We prove that $det B_E$ is nonzero for some $E$ in every admissible
positive even dimension $k lt.eq n^2 - 1$. Set $m = k + 1 = dim F$. We
first handle all odd $3 lt.eq m lt.eq n^2$ except $m = n^2 - 2$.

#strong[A symmetric diagram.] Take the largest odd $t lt.eq sqrt(m)$ and
write $m = t^2 + 2 s$. Then $s lt.eq t \( n - t \)$. Indeed, if $n = t$
then $s = 0$, and if $n = t + 1$ then $m lt.eq n^2 - 1$ by parity. For
$n gt.eq t + 2$, the inequality $m < \( t + 2 \)^2$ gives
$s lt.eq 2 t + 1$. This suffices unless $n = t + 2$ and $s = 2 t + 1$,
exactly the excluded size.

Start with a $t times t$ square at the upper left of an $n times n$
grid. Fill $s$ more cells in the $t times \( n - t \)$ rectangle to its
right, row by row from the top, and reflect these additions across the
diagonal. The result is a symmetric set $D$ of $m$ cells with indices
starting at zero. If $\( a \, b \) in D$, then every $\( i \, j \)$ with
$0 lt.eq i lt.eq a$ and $0 lt.eq j lt.eq b$ belongs to $D$.

#block(below:9pt,above:8pt,width:100%,fill:rgb("#f1f6f7"),inset:(x:11pt,y:9pt))[
#grid(columns: (auto,1fr),column-gutter:15pt,align:(center+horizon,left+horizon),
  grid(columns: (10.8pt,)*5, rows: (10.8pt,)*5, gutter:1.3pt,
   ..range(25).map(i=>{
      let a = calc.quo(i,5)
      let b = calc.rem(i,5)
      let color = if a < 3 and b < 3 {ink} else if a < 2 {sea} else if b < 2 {rgb("#58afb0")} else {rgb("#d8e2e7")}
      rect(width:10.8pt,height:10.8pt,radius:0.7pt,fill:color,stroke:none)
    })),
  [#set text(size:10.9pt)
  *Example for $n=5$ and $m=17$.* Take $t=3$ and $s=4$. The dark square contains nine cells. The four cells on the right and their reflections below give row lengths $5,5,3,2,2$. The top left cell represents $I$. Removing it gives a basis of a $16$-plane $E$.])]

#strong[From matrices to scalar entries.] Let $zeta$ be a primitive root
of unity of order $n$. With cyclic subscripts put

$ S e_i = e_(i + 1) \, #h(2em) R e_i = zeta^i e_i \, #h(2em) U_(a b) = S^a R^b . $

The $n^2$ matrices $U_(a b)$ form a basis of $L$. Different shifts have
disjoint supports, and on each shift the powers of $R$ give a
Vandermonde basis. Only $U_00 = I$ has nonzero trace. Take $F$ spanned
by the matrices indexed by $D$, and $E$ by all of these except $I$.

Since $R S = zeta S R$, the block in row $\( a \, b \)$ and column
$\( c \, d \)$ of $M_F$ is

$ U_(c d) U_(a b) = zeta^(a d - b c) U_(a b) U_(c d) . $

Multiply each block row on the left by $U_(a b)^(- 1)$ and each block
column on the right by $U_(c d)^(- 1)$. What remains is the scalar
matrix $\( zeta^(a d - b c) \)$ tensored with $I$.

#strong[Interpolation.] Transpose the cell labels of the columns, which
permutes $D$. We now have the evaluation matrix of $x^e y^f$,
$\( e \, f \) in D$, at the points $\( zeta^a \, zeta^(- b) \)$,
$\( a \, b \) in D$. Replace these monomials by

$ product_(i = 0)^(e - 1) \( x - zeta^i \) product_(j = 0)^(f - 1) \( y - zeta^(- j) \) . $

In any ordering extending the coordinatewise order, the basis change is
unitriangular because the diagram is closed downwards. Evaluation gives
a triangular matrix with nonzero diagonal, since a value vanishes unless
$a gt.eq e$ and $b gt.eq f$ and the nodes are distinct in each
coordinate. This proves invertibility.

#pagebreak()
#set text(size:13.1pt)
== 4. The remaining size and the divisor class
<the-remaining-size-and-the-divisor-class>
#strong[Two missing cells.] Suppose $m = n^2 - 2$, which here requires
odd $n gt.eq 3$. For any subspace $H subset L$, define $M_H$ by the same
flip and quotient as in Section 1. Since $tau$ is an involution and
$\( H^perp \)^perp = H$, it exchanges $ker M_H$ and $ker M_(H^perp)$. We
may therefore work with a two-plane.

Keep the cyclic shift $S$ and let $H$ be spanned by $S$ and the diagonal
matrix $A$ with entries $a_i = i - r$, where $0 lt.eq i < n$ and
$r = \( n - 1 \) \/ 2$. Both generators are traceless, so $F = H^perp$
contains $I$ and has the required dimension. Take
$E = F ∩ frak(s l) \( V \)$. In this frame of $H$,

$ M_H = mat(delim: "(", S^2, A S; S A, A^2) . $

The Schur complement of $S^2$ is $A^2 - S A S^(- 2) A S$. It is diagonal
with entries $a_i^2 - a_(i - 1) a_(i + 1)$, using cyclic subscripts. For
an interior index this is $a_i^2 - \( a_i - 1 \) \( a_i + 1 \) = 1$. At
either endpoint the value is $r^2 - r \( 1 - r \) = r \( 2 r - 1 \)$.
All are nonzero. Thus $M_H$ and $M_F$ are invertible, which finishes the
construction.

#strong[Class and boundaries.] A frame change $X'_i = sum_j P_(i j) X_j$
sends $B_E$ to
$\( P ⊗ I \) B_E \( P^(upright(T)) ⊗ I \)$. The
determinant changes by $\( det P \)^(2 n)$, so it gives a section of
$\( det cal(S)^(∗) \)^(2 n) = cal(O) \( 2 n \)$ for the tautological
bundle $cal(S)$ on the Grassmannian.

If $0 < k < n^2 - 1$, take a Grassmannian line through a nonvanishing
example by varying $E$ between fixed subspaces of dimensions $k - 1$ and
$k + 1$. Its Plücker image is a line, on which the section has positive
degree, hence has a zero over $bb(C)$. Thus the zero scheme is a
nonempty proper effective Cartier divisor of class $2 n$ times the
Plücker hyperplane class.

For $k = n^2 - 1$ the only point has $F = L$ and $M_F$ is the flip under
the trace identification, so there is no zero. For $k = 0$ the empty
determinant is $1$. These conventions also cover $n = 1$, where only the
zero plane occurs.

#horizontalrule
#set text(size:10.8pt)

#strong[Source and scope.] The
#link("https://mathoverflow.net/questions/128108")[original question]
specifies the literal block matrix used here. See also
#link("https://arxiv.org/pdf/1209.1664v2#page=3")[Landsberg, equation (2.2)]
for related tensor background. The argument is independent of any
identification with a Koszul flattening.

#strong[Verification.] The accompanying Lean file checks the graph
criterion, dimensions, kernel isomorphism, determinant identities and
change of frame. The geometric interpretation of the local equations,
Casimir analysis and general nonvanishing proof are given in ordinary
mathematics. As a separate check, the accompanying Python script
compares the original and augmented determinants for all 136 admissible
pairs $\( n \, k \)$ with $k > 0$ and $2 lt.eq n lt.eq 9$ over the field
of 2521 elements.
