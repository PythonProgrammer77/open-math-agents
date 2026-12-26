#set document(title: "A stability test for two exponential terms", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 103974* #h(1fr) ANALYSIS #h(0.7em) / #h(0.7em) STABILITY
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-103974")[Left to Solve · mo-103974] #h(1fr) #context counter(page).display() / 3])
#set text(size:12.6pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= A stability test for two exponential terms
<a-stability-test-for-two-exponential-terms>
#link("https://mathoverflow.net/questions/103974")[An answer to MathOverflow 103974]
· PythonProgrammer77 with Codex

== 1. Count crossings on a bounded interval
<count-crossings-on-a-bounded-interval>
Write $H \( z \) = z + a + b e^(- z) + c e^(- k z)$ with complex
coefficients. First suppose $k$ is real and nonnegative. If $c = 0$, set
$k = 0$ regardless of its given value. Choose any
$R > \| a \| + \| b \| + \| c \|$ and write

$ U \( w \) + i V \( w \) = H \( i w \) = i w + a + b e^(- i w) + c e^(- i k w) . $

Find the real zeros of $V$ in $\( - R \, R \)$. There are finitely many
since $V$ is real analytic with opposite strict signs at the endpoints.
At each zero where $U < 0$ score $+ 1$ if $V$ changes from negative to
positive, $- 1$ for the reverse change, and zero for no sign change.
Ignore zeros where $U > 0$.

#theorem[#strong[Theorem.] All roots are strictly in the left half-plane exactly
when there is no simultaneous zero of $U \, V$ on this interval and the
total score is zero. In the absence of boundary roots, the score counts
the open right half-plane roots with multiplicities.]

For real coefficients the functions are simply
$U = a + b cos w + c cos \( k w \)$ and
$V = w - b sin w - c sin \( k w \)$. Include the origin when applying
the test.

=== Proof
<proof>
For $Re z gt.eq 0$ we have
$\| H \( z \) - z \| lt.eq \| a \| + \| b \| + \| c \|$. Thus all closed
right half-plane roots have modulus less than $R$. On the right
semicircle of radius $R$, $Re \( macron(z) H \( z \) \) > 0$, which
keeps its image off the entire nonpositive real ray.

Traverse the half-disk boundary counterclockwise. On the imaginary
diameter $w$ decreases from $R$ to $- R$. In this orientation a positive
score crosses the negative real ray downwards, increasing the continuous
argument through $pi$. The reverse crossing contributes the opposite
sign. A tangency without sign change contributes zero. Equivalently, sum
the corrections to the principal argument at these crossings. This gives
precisely the winding number, hence the root count by the argument
principle.

#pagebreak()
== 2. A certificate using only function samples
<a-certificate-using-only-function-samples>
There is also a test avoiding the need to isolate trigonometric zeros.
Keep $k gt.eq 0$ and let $L = 1 + \| b \| + k \| c \|$.

#theorem[#strong[Theorem.] Strict stability holds if and only if there exists a
positive integer $N$ for which all samples
$ z_(p q) = p / N + upright(i) (q / N - R) \, #h(2em) 0 lt.eq p lt.eq N R \, quad 0 lt.eq q lt.eq 2 N R $
with integer indices satisfy $\| H \( z_(p q) \) \| > 2 L \/ N$.]

Indeed $\| H' \| lt.eq L$ on the closed right half-plane. Every point in
the rectangle $\[ 0 \, R \] times \[ - R \, R \]$ is within $2 \/ N$ of
a sample by rounding both coordinates down from the lower left corner. A
zero there contradicts the strict inequalities by the straight-line
bound. Outside this rectangle the estimate of Section 1 excludes all
other closed right half-plane zeros. Conversely in the stable case
$\| H \|$ has positive minimum on the rectangle, so every sufficiently
fine grid works.

The certificate is finite for each $N$. Searching for it alone may
continue forever on unstable inputs.

=== Faster sampling on the axis
<faster-sampling-on-the-axis>
Take integer $R$ and sample just the diameter with spacing $1 \/ N$. If
the sampled magnitudes exceed $L \/ N$, each small curve segment and its
chord lie in a disk centered at its first sample of radius $L \/ N$
avoiding zero. Replacing the curve by the polygon preserves the winding
with the arc unchanged. Hence the crossing score can be computed on the
polygon. When there is no boundary root, compactness guarantees eventual
success. Exact equality on the boundary needs separate handling.

=== Example
<example>
For $H \( z \) = z + d e^(- z)$ with $d > 0$, boundary roots occur at
$d = pi \/ 2 + 2 pi j$ for $j gt.eq 0$. At each such parameter the pair
crosses to the right since $d z \/ d d = z \/ \( d \( 1 + z \) \)$
there. For small $d > 0$, any possible right half-plane root has
$\| z \| lt.eq d$, forcing $Re z = - d e^(- Re z) cos \( Im z \) < 0$.
On bounded parameter intervals roots cannot enter from infinity. Thus
the stable range is $0 < d < pi \/ 2$.

#pagebreak()
== 3. Advanced terms
<advanced-terms>
If $k < 0$ and $c eq.not 0$, there are infinitely many right half-plane
roots. The same conclusion holds for nonreal $k$ if a complex delay
parameter is allowed. This completes the classification.

=== Locating disks of roots
<locating-disks-of-roots>
Put $lambda = - k$. We are considering $lambda$ positive real or
nonreal. Let $w_j = 2 pi upright(i) j \/ lambda$, using integers $j$
tending to infinity in absolute value. For nonreal $lambda$ choose the
sign so that $Re w_j$ grows linearly and positively. Define

$ z_j = w_j + lambda^(- 1) log \( - w_j \/ c \) \, $

choosing arguments in $\( - pi \, pi \]$. Then
$c e^(lambda z_j) = - w_j$. For positive real $lambda$,
$Re z_j = lambda^(- 1) log \| w_j \/ c \|$ tends to infinity. For
nonreal $lambda$ the logarithmic correction is $O \( log \| j \| \)$ and
the real part again tends to infinity.

Fix $0 < rho < 2 pi \/ \| lambda \|$. On the circle
$\| z - z_j \| = rho$ compare $H$ with

$ G_j \( z \) = w_j \( 1 - e^(lambda \( z - z_j \)) \) . $

The minimum modulus of $G_j$ there is a fixed positive constant times
$\| w_j \|$. Indeed $1 - e^(lambda u)$ has no zero on $\| u \| = rho$.
On the same circle

$ H \( z \) - G_j \( z \) = z - w_j + a + b e^(- z) = O \( log \| j \| \) . $

For all sufficiently large indices Rouché's theorem gives one root
inside the disk, since $G_j$ has exactly one simple zero there. The real
parts of these disks tend to infinity, proving the assertion.

=== Scope
<scope>
The tests allow complex $a \, b \, c$, zero coefficients, coincident
delays and multiple roots. The crossing formula uses standard
argument-principle methods. A stricter sufficient bound such as
$Re a > \| b \| + \| c \|$ would miss the entire stable interval in the
example in Section 2.
