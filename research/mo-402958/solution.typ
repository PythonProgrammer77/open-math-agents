#set document(title: "When the normalized inverse trace has a limit", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 402958* #h(1fr) PROBABILITY #h(0.7em) / #h(0.7em) RANDOM MATRICES
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-402958")[Left to Solve · mo-402958] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.9pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= When the normalized inverse trace has a limit
<when-the-normalized-inverse-trace-has-a-limit>
#link("https://mathoverflow.net/questions/402958")[An answer to MathOverflow 402958]
· PythonProgrammer77 with Codex

== 1. A scalar equation and two different limits
<a-scalar-equation-and-two-different-limits>
Fix $a > 0$. Let $W$ have $m$ independent centered Gaussian rows with
positive definite covariance $Sigma_d$ of trace one. Write $t_j$ for the
eigenvalues of $d Sigma_d$, $H_d = d^(- 1) sum_j delta_(t_j)$,
$rho_d = m \/ d arrow.r rho > 0$, and set

$ X_d = 1 / d "tr" \( a I_m + W W^top \)^(- 1) . $

#theorem[#strong[Answer.] The assumptions in the question do not force
convergence. In every dimension take the unique positive $s_d$
satisfying
$ F_d \( s_d \) = rho_d \, #h(2em) F_d \( x \) = a x + integral frac(t x, 1 + t x) thin d H_d \( t \) . $
Then $X_d - s_d arrow.r 0$ almost surely and in fourth mean as
$d arrow.r oo$. If $H_d$ converges weakly to $H$, replace $H_d \, rho_d$
by $H \, rho$ to obtain the limit $s$. No density for $H$ is required.]

The equation is the companion form of the Silverstein equation, with
normalization by $d$. See E. Dobriban,
#link("https://faculty.wharton.upenn.edu/wp-content/uploads/2015/10/Dobriban-Efficient-computation-of-limit-spectra-of-sample-covariance-matrices-2015-RMTA.pdf")[Efficient computation of limit spectra of sample covariance matrices].
Here is a direct proof including the case of oscillating spectra.

=== A counterexample under the original norm bound
<a-counterexample-under-the-original-norm-bound>
Set $m = d$ and $a = 1 \/ 2$. In odd dimensions take all $t_j = 1$. In
even dimensions take half $1 \/ 2$ and half $3 \/ 2$. In both cases
$"tr" Sigma_d = 1$ and $parallel Sigma_d parallel lt.eq 3 \/ \( 2 d \)$.
The odd-dimensional equation has solution one. The even-dimensional
function has $F_d \( 1 \) = 29 \/ 30$, so its solution is strictly
larger, about $1.0459$. The random trace therefore has two different
subsequential limits.

#pagebreak()
== 2. Removing a column
<removing-a-column>
By rotating the columns, write
$W W^top = sum_j \( t_j \/ d \) g_j g_j^top$ for independent standard
Gaussian vectors in $bb(R)^m$. Denote the inverse defining $X_d$ by $Q$.
Let $Q_j$ be the analogous inverse omitting column $j$, and set

$ Y_j = d^(- 1) g_j^top Q_j g_j \, #h(2em) Z_j = Y_j - d^(- 1) "tr" Q_j . $

The rank-one inverse formula gives
$ d^(- 1) g_j^top Q g_j = frac(Y_j, 1 + t_j Y_j) \, #h(2em) 0 lt.eq "tr" \( Q_j - Q \) lt.eq 1 \/ a . $

Indeed the difference is positive semidefinite of rank at most one and
bounded above by $Q_j lt.eq I \/ a$. Taking traces in
$I = a Q + W W^top Q$ yields the exact identity

$ rho_d = a X_d + sum_j t_j / d frac(Y_j, 1 + t_j Y_j) . $

On the nonnegative axis $x \/ \( 1 + t x \)$ is increasing and
1-Lipschitz for $t gt.eq 0$. This follows by subtracting two fractions.
Thus $F_d$ grows at least as fast as its linear term. It increases
continuously from zero to infinity, proving existence and uniqueness.
The same facts hold for $H$, by bounded convergence for the integral.

=== A deterministic error estimate
<a-deterministic-error-estimate>
The weights $w_j = t_j \/ d$ sum to one. Subtract the trace identity
from $F_d \( X_d \)$ and use the two scalar estimates to get

$ a \| X_d - s_d \| lt.eq \| F_d \( X_d \) - rho_d \| lt.eq sum_j w_j \| Y_j - X_d \| lt.eq sum_j w_j \| Z_j \| + frac(1, a d) . $

This estimate separates the random fluctuations from the scalar
equation. It requires no independence between the different $Z_j$.

#pagebreak()
== 3. A summable fourth moment bound
<a-summable-fourth-moment-bound>
Condition on $Q_j$, which is independent of $g_j$. Diagonalize $Q_j$
with eigenvalues $0 < mu_i lt.eq 1 \/ a$. Conditionally $d Z_j$ has the
distribution of $sum_i mu_i \( xi_i^2 - 1 \)$ for independent standard
normal variables $xi_i$. Each centered square has second moment 2 and
fourth moment 60. Expanding gives

$ d^4 thin bb(E) \[ Z_j^4 divides Q_j \] = 12 (sum_i mu_i^2)^2 + 48 sum_i mu_i^4 lt.eq 60 m^2 \/ a^4 . $

The same estimate holds unconditionally. Jensen's inequality for the
weights and $\( u + v \)^4 lt.eq 8 \( u^4 + v^4 \)$ give the explicit
bound

$ bb(E) \| X_d - s_d \|^4 lt.eq frac(8 \( 60 m^2 + 1 \), a^8 d^4) . $

This is $O \( d^(- 2) \)$. Markov's inequality and the first
Borel--Cantelli lemma yield almost sure convergence of the difference to
zero, with one matrix per dimension on any common probability space. The
bound itself gives fourth-mean convergence.

=== Passing to a spectral limit
<passing-to-a-spectral-limit>
For the limiting root $s$, the integrand $t s \/ \( 1 + t s \)$ is
continuous and bounded on $\[ 0 \, oo \)$. Therefore
$F_d \( s \) arrow.r rho$ if $H_d$ converges weakly to $H$. The lower
slope bound gives

$ \| s_d - s \| lt.eq a^(- 1) \| F_d \( s \) - rho_d \| arrow.r 0 \, $

completing the proof. For example, if $H = delta_1$, the equation
reduces to $a s^2 + \( a + 1 - rho \) s - rho = 0$, with the positive
root selected.

The proof of the deterministic approximation used only the trace
normalization and bounded aspect ratio. The operator norm hypothesis in
the question additionally puts all population spectra in a common
compact interval, so subsequential spectral limits always exist.
