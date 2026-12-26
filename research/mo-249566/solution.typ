#set document(title: "Concavity of a coupled radical system", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 249566* #h(1fr) ANALYSIS #h(0.7em) / #h(0.7em) CONVEXITY
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-249566")[Left to Solve · mo-249566] #h(1fr) #context counter(page).display() / 4])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= Concavity of a coupled radical system
<concavity-of-a-coupled-radical-system>
#link("https://mathoverflow.net/questions/249566")[An answer to MathOverflow 249566]
· PythonProgrammer77 with Codex

== 1. A criterion for all dimensions
<a-criterion-for-all-dimensions>
Put $B = A^top gt.eq 0$, so the equations are
$f_i^2 = x_i^2 \( B f \)_i$. Work on $x > 0$. Every row of $B$ must be
nonzero to have a strictly positive solution. Assume this throughout.

#theorem[#strong[Theorem.] For each $j$, log-concavity and quasiconcavity of
$f_j$ are equivalent. The test below characterizes both. In dimension
two it reduces to one scalar inequality, with a diagonal exception. With
zero diagonal, all components pass through dimension three. Failure is
possible from dimension four onward.]

For fixed $B \, j$, look for positive vectors $x \, y \, u \, v \, w$
and $0 < lambda < 1$. Set $z = lambda x + \( 1 - lambda \) y$. Ask
whether the following polynomial inequalities are feasible, using
coordinatewise products and squares.

$ u^2 lt.eq x^2 B u \, quad v^2 lt.eq y^2 B v \, quad w^2 gt.eq z^2 B w \, quad w_j < min \( u_j \, v_j \) . $

#strong[Pass exactly when infeasible.] This is a test on the entries of
$B$ alone. It uses neither an evaluation of the unknown solution
function nor derivatives. It is decidable by real quantifier elimination
for rational or real algebraic inputs. Section 2 gives a smaller matrix
test.

#strong[Proof.] In logarithmic coordinates the map
$s mapsto log x + 1 / 2 log \( B e^s \)$ is a contraction of constant
$1 \/ 2$ in the sup norm. Indeed a change of at most $t$ in each
coordinate changes every positive weighted sum by factors between
$e^(- t)$ and $e^t$. This proves existence and uniqueness of $f > 0$.
The positive square-root iteration is order preserving and converges to
$f$. Iterating from the trial vectors gives $u lt.eq f \( x \)$,
$v lt.eq f \( y \)$ and $w gt.eq f \( z \)$. Conversely any failure of
quasiconcavity supplies the three trial vectors by taking the exact
solutions.

Uniqueness gives $f \( t x \) = t^2 f \( x \)$ for $t > 0$. Put
$g = sqrt(f_j)$. Quasiconcavity makes ${ g gt.eq 1 }$ convex. Combining
$x \/ g \( x \)$ and $y \/ g \( y \)$ with weights proportional to
$g \( x \) \, g \( y \)$ gives
$g \( x + y \) gt.eq g \( x \) + g \( y \)$. Thus $g$ is concave by
homogeneity. Then $log f_j = 2 log g$ is concave. Log-concavity implies
quasiconcavity directly.

#pagebreak()
#set text(size:12.85pt)
== 2. A test by positive semidefinite matrices
<a-test-by-positive-semidefinite-matrices>
Let $s$ vary over all positive vectors, with no equation imposed on it.
Define

$ P_(i k) = frac(B_(i k) s_k, \( B s \)_i) \, #h(2em) R = \( I - P \/ 2 \)^(- 1) \, #h(2em) mu_i = R_(j i) . $

Here $P$ is row-stochastic, so $R$ exists by the geometric series and
$mu_j gt.eq 1$. For each $s$ and each vector $h$ with $h_j = 0$, put
$m = P h$. The exact condition is

$ Q_j \( h \) = sum_i mu_i \( 3 m_i^2 - 4 h_i m_i \) med gt.eq med 0 . $

Equivalently, with $D = "diag" \( mu \)$, delete row and column $j$ from
the symmetric matrix

$ 3 P^top D P - 2 \( D P + P^top D \) $

and require the remaining matrix to be positive semidefinite for every
$s > 0$. This is a rational test with just $n - 1$ independent positive
parameters since one may set $s_j = 1$. It also works for arbitrary zero
patterns.

#strong[Derivation.] Invert the equations. The map
$X_i \( s \) = s_i \/ sqrt(\( B s \)_i)$ is the inverse of $f$ by
existence and uniqueness. Along the straight path
$s_i \( t \) = s_i \( 1 + t h_i \)$, direct differentiation at zero
gives

$ X'_i \/ X_i = h_i - m_i \/ 2 \, #h(2em) X''_i \/ X_i = - h_i m_i + 3 m_i^2 \/ 4 . $

In particular its derivative is invertible, so $f$ is smooth. Now take
the straight input path $x \( t \) = X \( s \) + t X' \( 0 \)$ and let
$F \( t \) = f \( x \( t \) \)$. The first derivatives satisfy
$F'_i \( 0 \) = s_i h_i$. The second derivative of $X \( F \( t \) \)$
vanishes. With $k_i = F''_i \( 0 \) \/ s_i$ this yields

$ \( I - P \/ 2 \) k = h m - 3 / 4 m^2 \, #h(2em) k_j = - Q_j \( h \) \/ 4 . $

For $h_j = 0$, the second derivative of $sqrt(F_j \( t \))$ has the sign
of $k_j$. These directions suffice. The Hessian of $g = sqrt(f_j)$
annihilates the radial vector by degree-one homogeneity, and that vector
corresponds to $h_i = 2$ for every $i$. Subtracting a radial component
arranges $h_j = 0$ without changing the Hessian quadratic form. This
proves necessity and sufficiency.

#pagebreak()
#set text(size:12.2pt)
== 3. The sharp two-dimensional threshold
<the-sharp-two-dimensional-threshold>
Write $B = mat(delim: "(", d, e; c, b)$. Both components have the
desired property precisely when

$ B upright(" is diagonal") #h(2em) upright("or") #h(2em) 2 d b lt.eq 3 e c . $

For component one write $P = mat(delim: "(", p, 1 - p; q, 1 - q)$. From
$mu \( I - P \/ 2 \) = \( 1 \, 0 \)$ we have
$mu_2 \/ mu_1 = \( 1 - p \) \/ \( 1 + q \)$. Take $h = \( 0 \, 1 \)$. If
$e = 0$ this component always passes. Otherwise dividing the test by
$mu_1 \( 1 - p \) > 0$ gives

$ \( 1 - q \) \( 1 + 3 q \) lt.eq 3 \( 1 - p \) \( 1 + q \) . $

Suppose $c \, b > 0$. As $s_1 \/ s_2$ varies, $q$ runs through
$\( 0 \, 1 \)$. Put $rho = d b \/ \( e c \)$. Substitution gives
$\( 1 - q \) \/ \( 1 - p \) = 1 + \( rho - 1 \) q$. The condition
becomes

$ \( rho - 1 \) q \( 1 + 3 q \) lt.eq 2 #h(2em) \( 0 < q < 1 \) . $

This holds exactly when $rho lt.eq 3 \/ 2$, by taking $q$ up to one. If
$b = 0$, then $q = 1$ and the test holds automatically. If $c = 0$, then
$q = 0$ and $1 lt.eq 3 \( 1 - p \)$ holds uniformly precisely for
$d = 0$. Interchange indices for the other component to get the stated
criterion.

== 4. Zero diagonal in dimension three
<zero-diagonal-in-dimension-three>
By permutation symmetry it suffices to take $j = 1$. Write

$ P = mat(delim: "(", 0, a, 1 - a; 1 - u, 0, u; 1 - v, v, 0) \, #h(2em) 0 lt.eq a \, u \, v lt.eq 1 . $

Set $D_0 = 4 - u v$, $r = 2 a + \( 1 - a \) v$,
$s' = 2 \( 1 - a \) + a u$. The second and third entries of
$mu \( I - P \/ 2 \) = \( 1 \, 0 \, 0 \)$ give
$mu_2 \/ mu_1 = r \/ D_0 \, med mu_3 \/ mu_1 = s' \/ D_0$. The quadratic
form $D_0 Q_1 \/ mu_1$ in $\( h_2 \, h_3 \)$ has matrix
$mat(delim: "(", X, Z; Z, Y)$ with

$ X = 3 \( a^2 D_0 + s' v^2 \) \, #h(2em) Y = 3 \( \( 1 - a \)^2 D_0 + r u^2 \) \, $

$ Z = 3 a \( 1 - a \) D_0 - 2 \( r u + s' v \) . $

Both diagonal entries are nonnegative. We give a short certificate for
the determinant on the whole unit cube.

#pagebreak()
#set text(size:13pt)
== 5. A polynomial certificate and the first failure
<a-polynomial-certificate-and-the-first-failure>
Let $E \( t \)$ be the column with entries $t^i \( 1 - t \)^(3 - i)$ for
$0 lt.eq i lt.eq 3$, in increasing order. Put
$C_i \( u \, v \) = E \( u \)^top M_i E \( v \)$, where

$ M_0 = mat(delim: "(", 0, 0, 56, 56; 0, 0, 152, 134; 0, 0, 132, 114; 0, 0, 36, 36) \, #h(2em) M_1 = mat(delim: "(", 0, 96, 176, 80; 0, 304, 540, 236; 0, 304, 532, 237; 0, 96, 168, 90) . $

Expanding the two sides gives the identity

$ X Y - Z^2 = E \( a \)^top vec(C_0 \( u \, v \), C_1 \( u \, v \), C_1 \( v \, u \), C_0 \( v \, u \)) . $

Every term on the right is nonnegative. This completes dimension three,
including all boundary cases.

#strong[Dimension four.] Take $\( B f \)_i$ in order to be
$f_2 + f_3 \, f_1 \, f_4 \, f_3$. This is a zero-diagonal matrix. For
$x = \( c \, 4 \, t \, t \)$ with $c = 1 \/ sqrt(4 + t^2)$ the solution
is $\( 1 \, 4 \, t^2 \, t^2 \)$. Use the two endpoints

$ \( c \, t \) = \( 12 \/ 25 \, 7 \/ 12 \) \, #h(2em) \( c \, t \) = \( 15 \/ 34 \, 16 \/ 15 \) . $

At their midpoint $c = 783 \/ 1700 \, med t = 33 \/ 40$, the vector
$w = \( 999 \/ 1000 \, 4 \, t^2 \, t^2 \)$ is an upper solution. Indeed
$c^2 \( 4 + t^2 \) = 4591423521 \/ 4624000000 < \( 999 \/ 1000 \)^2$ and
the remaining three inequalities follow immediately. Thus $f_1$ dips
below one between equal endpoint values. Extra equations depending only
on the first component extend the example to every larger dimension.

#strong[Formal verification.] Lean checks the general polynomial
criterion for quasiconcavity given a positive solution function, the
scalar threshold inequality, the nonnegative determinant certificate and
the rational failure witness. The contraction proof, equivalence with
log-concavity, differential calculation and matrix reductions are given
here in prose.
