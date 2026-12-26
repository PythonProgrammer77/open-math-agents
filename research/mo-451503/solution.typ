#set document(title: "A ball cut by a receding corner", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 451503* #h(1fr) ANALYSIS #h(0.7em) / #h(0.7em) ASYMPTOTIC VOLUME
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-451503")[Left to Solve · mo-451503] #h(1fr) #context counter(page).display() / 3])
#set text(size:13.25pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= A ball cut by a receding corner
<a-ball-cut-by-a-receding-corner>
#link("https://mathoverflow.net/questions/451503")[An answer to MathOverflow 451503]
· PythonProgrammer77 with Codex

== 1. The volume including its constant
<the-volume-including-its-constant>
Fix $0 < c < 1$. Let $V_n$ denote the volume of the intersection of the
Euclidean unit ball with $\[ c \/ sqrt(n) \, 1 \]^n$. For $s > 0$ define

$ Z \( s \) = integral_c^oo e^(- s x^2) thin d x \, #h(2em) f_s \( x \) = e^(- s x^2) upright(bold(1))_({ x gt.eq c }) \/ Z \( s \) . $

Choose the unique $lambda > 0$ such that $X$ with density $f_lambda$ has
$bb(E) X^2 = 1$. Put $v = "Var" \( X^2 \)$ and
$B = e^lambda Z \( lambda \)$.

#theorem[#strong[Theorem.] For fixed $c$ the asymptotic equivalent is
$ V_n tilde.op frac(\( B \/ sqrt(n) \)^n, lambda sqrt(2 pi v n)) . $]

This identifies the multiplicative constant left open in the
Gaussian-tail estimate in the original discussion. Indeed with
$t = sqrt(2 s)$ and $overline(Phi)$ the standard normal upper tail,
$e^s Z \( s \) = sqrt(2 pi) thin e^(t^2 \/ 2) overline(Phi) \( c t \) \/ t$.
The minimizing $s$ is exactly $lambda$.

=== Why the parameter is well defined
<why-the-parameter-is-well-defined>
Differentiating under the integral, the derivative of
$log \( e^s Z \( s \) \)$ is $1 - bb(E)_s X^2$ and its second derivative
is $"Var"_s \( X^2 \) > 0$. Differentiation is justified on compact
positive $s$ intervals by Gaussian domination. The objective tends to
infinity at zero by monotone convergence. At infinity it also tends to
infinity, by integrating on any fixed interval inside $\( c \, 1 \)$.
Hence the minimizer exists and is unique.

To compute moments put $m_j = bb(E) X^(2 j)$. Integration by parts gives
$m_0 = 1$ and

$ 2 lambda m_j = \( 2 j - 1 \) m_(j - 1) + c^(2 j - 1) e^(- lambda c^2) \/ Z \( lambda \) . $

Solve $m_1 = 1$ and take $v = m_2 - 1$.

#pagebreak()
== 2. Exact integral and limiting constant
<exact-integral-and-limiting-constant>
Scale each coordinate by $sqrt(n)$. The upper coordinate limits are
automatic inside the ball of radius $sqrt(n)$. Put $Y = X^2 - 1$, write
$S_n$ for a sum of $n$ independent copies and let
$phi.alt \( t \) = bb(E) e^(i t Y)$. The change of density gives exactly

$ V_n = \( B \/ sqrt(n) \)^n bb(E) \[ e^(lambda S_n) upright(bold(1))_({ S_n lt.eq 0 }) \] . $

The density of $Y$ is proportional to
$e^(- lambda \( y + 1 \)) \/ sqrt(y + 1)$ for $y gt.eq c^2 - 1$ and zero
elsewhere. Since $c > 0$, it has bounded variation, so integration by
parts yields $phi.alt \( t \) = O \( 1 \/ \| t \| \)$ at infinity. For
$n gt.eq 2$, Fourier inversion of the density followed by integration on
the negative half-line gives

$ frac(V_n, \( B \/ sqrt(n) \)^n) = frac(1, 2 pi sqrt(n)) integral_(bb(R)) frac(phi.alt \( u \/ sqrt(n) \)^n, lambda - i u \/ sqrt(n)) thin d u . $

Fubini applies since $phi.alt^n$ is integrable and the exponential
weight is integrable on that half-line. The integral is real by
symmetry.

=== A bound for the whole integral
<a-bound-for-the-whole-integral>
For some $0 < b lt.eq 1$,
$\| phi.alt \( t \) \|^2 \( 1 + b t^2 \) lt.eq 1$ everywhere. Near zero
this follows from $\| phi.alt \( t \) \|^2 = 1 - v t^2 + o \( t^2 \)$.
On compact sets away from zero use $\| phi.alt \( t \) \| < 1$, since
$Y$ has a density positive on an interval. At infinity use the decay
above.

Bernoulli's inequality with $floor.l n \/ 2 floor.r gt.eq n \/ 3$ now
bounds the numerator in absolute value by $\( 1 + b u^2 \/ 3 \)^(- 1)$.
The denominator has modulus at least $lambda$. Since $bb(E) Y = 0$ and
$bb(E) Y^2 = v$, the numerator converges to $e^(- v u^2 \/ 2)$.
Dominated convergence and the Gaussian integral give the equivalent in
Section 1.

#pagebreak()
== 3. The first relative correction
<the-first-relative-correction>
Write $kappa_3 = bb(E) Y^3$ and $kappa_4 = bb(E) Y^4 - 3 v^2$. The ratio
of $V_n$ to the displayed equivalent is

$ 1 + C / n + O_c \( n^(- 2) \) \, #h(2em) C = - frac(1, lambda^2 v) + frac(kappa_3, 2 lambda v^2) + frac(kappa_4, 8 v^2) - frac(5 kappa_3^2, 24 v^3) . $

To see this, expand the integrand in Section 2 for
$\| u \| lt.eq n^(1 \/ 16)$. The logarithm is analytic near zero by the
exponential tail. We have

$ n log phi.alt \( u \/ sqrt(n) \) = - v u^2 \/ 2 - frac(i kappa_3 u^3, 6 sqrt(n)) + frac(kappa_4 u^4, 24 n) + frac(i kappa_5 u^5, 120 n^(3 \/ 2)) + O_c \( u^6 \/ n^2 \) \, $

where $kappa_5$ is the fifth cumulant. Exponentiate and expand the
denominator by the geometric series. After factoring out
$e^(- v u^2 \/ 2) \/ lambda$, the terms in $n^(- 1 \/ 2)$ and
$n^(- 3 \/ 2)$ are imaginary and odd. The coefficient of $1 \/ n$ is

$ - u^2 / lambda^2 + frac(kappa_3 u^4, 6 lambda) + frac(kappa_4 u^4, 24) - frac(kappa_3^2 u^6, 72) . $

The Taylor remainder after the cubic order in $n^(- 1 \/ 2)$ is bounded
by $O_c \( \( 1 + \| u \|^12 \) \/ n^2 \)$ after the same factorization,
since $\| u \|^3 \/ sqrt(n)$ is uniformly small there. Outside this
interval up to $\| u \| lt.eq epsilon.alt sqrt(n)$, the original
numerator is bounded by $e^(- v u^2 \/ 4)$ for sufficiently small fixed
$epsilon.alt$. Farther out, its integral is at most
$sqrt(n) thin r^(n - 2) integral \| phi.alt \|^2$ with
$r = sup_(\| t \| gt.eq epsilon.alt) \| phi.alt \( t \) \| < 1$. Thus
one can integrate the expansion over the full line with the claimed
error. The Gaussian moments of orders two, four and six are
$1 \/ v \, 3 \/ v^2 \, 15 \/ v^3$, giving $C$.

At $c = 1 \/ 2$ the correction is about $- 0.171709$. Numerical
integration at $n = 1024$ gives $- 0.171676$ for
$n \( upright("ratio") - 1 \)$.
