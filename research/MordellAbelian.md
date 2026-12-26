# A witness for all abelian fields in MathOverflow 213033

By PythonProgrammer77 and Codex (GPT-6). This partial result concerns the curve chosen by @bigdegenenergy for [MathOverflow 213033](https://mathoverflow.net/questions/213033/an-elliptic-curve-trivial-over-any-extension-unramified-outside-7-and-infinity). It is a classical argument with an [exact PARI/GP computation](MordellAbelian.gp), separate from the Lean proofs.

**Theorem.** For $E\colon y^2=x^3-3$, one has $E(K)=0$ for every finite abelian extension of the rationals unramified at the finite primes other than 7.

By Kronecker–Weber and the ramification of the cyclotomic fields, it suffices to consider $K=\mathbf Q(\zeta_{7^n})$. In fact in a cyclotomic field containing $K$, inertia at each other prime contains the entire factor for that prime power in the Chinese remainder decomposition.

## An exact two-dimensional computation

Let $f$ be the normalized weight-two newform attached to $E$ by modularity. The conductor is 972. Consider the complex modular symbol obtained by integrating $2\pi i f(z)\,dz$ on paths between cusps, and its two projections for reflection $r\mapsto-r$. These projections are both nonzero by Eichler–Shimura, or by the real and imaginary periods of the holomorphic differential. They lie in the corresponding sign spaces with Hecke eigenvalues $a_p(E)$ for good primes $p$.

Run `gp -q MordellAbelian.gp` (tested with PARI/GP 2.17.3). In the full weight-two modular symbol space of level 972 it intersects the kernels of $T_p-a_p(E)$ for $p=5,7,11,13$. The eigenvalues are $0,5,0,5$ and the successive dimensions are $76,14,14,2$. Each sign has dimension one in the result. Thus each analytic projection is a fixed nonzero complex multiple of the corresponding integral symbol below. The script verifies integrality and reflection on the generators of the degree-zero cusp divisors as a module over the congruence group. Weight two with trivial character means that path values are invariant under this group. All computations use exact arithmetic, with no rounding of periods or central values.

Write $m_\pm(r)$ for the resulting integral values on the path from $\infty$ to $r$. They are periodic of period one. The computed rows are

| Sign | $m(0)$ | $m(1/7)$ | $m(2/7)$ | $m(3/7)$ | $m(4/7)$ | $m(5/7)$ | $m(6/7)$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| + | 2 | 3 | 0 | 0 | 0 | 0 | 3 |
| − | 0 | 1 | 0 | 0 | 0 | 0 | −1 |

## Passing to all conductors

For either sign the weight-two Hecke relation at 7 gives
$$
\sum_{b=0}^6 m((r+b)/7)=5m(r)-m(7r).
$$
For $0\le j\le5$ use the sign $(-1)^j$ and define, in $\mathbf F_7$,
$$
 S_n(j)=\sum_{a\in(\mathbf Z/7^n)^\times} a^j m(a/7^n).
$$
For $n=1$, summing the Hecke relation over the six residue classes gives
$$
 S_2(j)=5S_1(j)-m(0)\sum_{a=1}^6 a^j .
$$
The initial residues $(S_1,S_2)$ are $(6,4)$ for $j=0$, $(6,2)$ for $j=2,4$ and $(2,3)$ for odd $j$. For $n\ge2$, the $m(7r)$ term repeats each value from level $n-1$ seven times with the same weight modulo 7. Thus $S_{n+1}=5S_n$ and every $S_n(j)$ is nonzero.

Let $\chi$ be a nontrivial primitive Dirichlet character of conductor $7^n$. Reduce its algebraic-integer values at any prime over 7. The subgroup of order a power of 7 maps to 1 and the remaining character on $\mathbf F_7^\times$ has the form $a\mapsto a^j$ for some $0\le j\le5$, with $(-1)^j=\chi(-1)$. It follows that
$$
 \sum_{a\bmod 7^n}\chi(a)m_{\chi(-1)}(a/7^n)
$$
is nonzero since it reduces to $S_n(j)$. For the analytic symbol the opposite projection cancels by parity. Expanding the integral in a Fourier series and summing the additive characters gives the nonzero Gauss sum $\tau(\chi)$ times $L(f,\bar\chi,1)$. Equivalently, integrate to height $\epsilon>0$ first and take the limit using decay at the rational cusps and the Mellin integral for the twisted cusp form. This proves nonvanishing for all nontrivial twists. The trivial twist is covered by $m_+(0)=2$.

## Mordell–Weil group

By modularity, $E$ is a quotient of $J_1(972)$. Apply [Kato, Corollary 14.3(2), Astérisque 295 (2004), p. 235](https://smf.emath.fr/system/files/filepdf/AST_2004__295__117_2.pdf#page=120) to every character of $\mathrm{Gal}(K/\mathbf Q)$. The nonvanishing just proved makes every character component of $E(K)\otimes\mathbf C$ zero. Hence all points are torsion.

For completeness the torsion argument only needs that 3 is unramified. In a completion above 3, normalize $v(3)=1$. A point with integral coordinates cannot reduce to the singular point $(0,0)$, since $v(x)>0$ would force $2v(y)=1$. A nonintegral point reduces to infinity. The smooth part of the reduced cuspidal cubic is additive, and the kernel of reduction is a pro-3 group by the formal group filtration. Thus all torsion is 3-primary. The 3-division polynomial is $3x(x^3-12)$. Neither $x=0$ with $y^2=-3$ nor $x^3=12$ can occur by valuation. This excludes nonzero torsion and proves the theorem.

The proof does not handle arbitrary nonabelian wild extensions.
