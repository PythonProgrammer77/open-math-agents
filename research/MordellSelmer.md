# The 7-extension case of MathOverflow 213033

PythonProgrammer77 and Codex (GPT-6). This is a classical partial solution to [MathOverflow 213033](https://mathoverflow.net/questions/213033/an-elliptic-curve-trivial-over-any-extension-unramified-outside-7-and-infinity). The proof uses the [exact modular symbol computation](MordellAbelian.gp) explained [here](MordellAbelian.md). It is separate from the Lean submissions.

**Theorem.** Write $E:y^2=x^3-3$ and $M=\mathbf Q(\zeta_7)$. Suppose $N/M$ is any finite Galois extension of 7-power degree, unramified away from 7. Then
$$
\mathrm{Sel}_7(E/N)=0,\qquad E(N)=0.
$$
The second conclusion also holds for every subfield of such an $N$. For example, this includes the non-Galois fields $\mathbf Q(7^{1/7^n})$, by adjoining all $7^n$-th roots of unity to get the splitting field. The extension obtained by adjoining the roots of unity to $M$ and then a radical of 7 has 7-power degree and is unramified away from 7 by the polynomial discriminants.

## 1. The base field

Put $k=\mathbf Q(\sqrt{-3})$ and $F=kM=\mathbf Q(\zeta_{21})$. We first show that $\mathrm{Sel}_7(E/F)=0$.

### Period comparison at 7

For the newform $f$ of $E$, write the two sign projections of the integral of $2\pi i f(z)\,dz$ as $b_+m_+$ and $b_-m_-$. Here $m_\pm$ are the integral modular symbols of the [computation](MordellAbelian.md), and $b_+$ is real and $b_-$ purely imaginary. Let $\omega$ be a Néron differential over the rationals. Let $\lambda_+$ and $\lambda_-$ be generators of the real and purely imaginary period sublattices for $\omega$. We only need
$$
 b_\pm/\lambda_\pm\in\mathbf Q^\times,\qquad v_7(b_\pm/\lambda_\pm)\leq 0.
$$

To see this, use the optimal curve $E_0$ of the isogeny class and its optimal parametrization from $X_0(972)$. The map on integral first homology is onto by the connected kernel of the quotient of the Jacobian. The pullback of a Néron differential is $c\,2\pi i f(z)\,dz$ for a nonzero integer $c$ (Manin constant integrality, see [Česnavičius, Neururer and Saha](https://arxiv.org/abs/1911.09446)). For either sign lift a cycle giving the corresponding period generator of $E_0$. The cycle upstairs is represented by paths between cusps, for instance by the edges of the modular triangulation. Projecting its integral to the indicated sign gives that period generator as $c b_\pm$ times a nonzero integer, since the symbols are integral on every such path. This gives the desired inequality for $E_0$.

There is a rational isogeny $E\to E_0$ of degree prime to 7. Indeed the Frobenius polynomial at 11 is $T^2+11$, irreducible modulo 7. A rational isogeny of least degree cannot have degree divisible by 7, since its kernel would then contain all of $E[7]$ and the map would factor through multiplication by 7. The isogeny and its dual give integral maps on homology and on Néron differentials whose composites are multiplication by that degree. They commute with conjugation. Thus the periods in each sign differ by a rational 7-unit between the two curves, proving the claim.

### The 7-part of the BSD formula

At the trivial character the central value is $2b_+$. For each of the other five characters $\chi$ modulo 7, the exact modular symbols give
$$
 \tau(\chi)L(E,\bar\chi,1)=
 \begin{cases}6 b_+&\chi(-1)=1,\\2 b_-&\chi(-1)=-1.\end{cases}
$$
These are the central values of Artin twists, since 7 is prime to the conductor. In particular $L(E/M,1)\ne0$. The quadratic twist of $E$ by $-3$ is rationally isogenous to $E$ by the standard 3-isogeny from $y^2=x^3+B$ to $y^2=x^3-27B$. Therefore Artin formalism gives $L(E/F,s)=L(E/M,s)^2$. Taking absolute values and using $|\tau(\chi)|=\sqrt7$ gives
$$
 |L(E/F,1)|=(2\cdot 6^2\cdot 2^3)^2 |b_+ b_-|^6 /7^5.
$$

The curve has CM by $\mathcal O_k$, all defined over $k$. The field $F(E_{\rm tors})$ is abelian over $k$, since $F/k$ is abelian and the Galois action over $k$ on the Tate modules commutes with CM and hence factors through units of the completed CM ring. The CM Hecke character has nonzero central value by the factorization of $L(E/F,s)$. We can therefore use [Burungale and Flach, Theorem 1.1 and Corollary 1](https://arxiv.org/pdf/2206.09874#page=3), including at the ramified prime 7. In particular $E(F)$ and its Tate–Shafarevich group are finite.

In the determinant notation of that corollary the absolute BSD period is
$$
 |\Omega(E/F)|=u\, |{\lambda_+}{\lambda_-}|^6/7^5
 \quad\text{for }u\in\mathbf Q_{>0},\quad v_7(u)=0.
$$
Indeed there are six complex places. In each copy of $\mathbf C$ the period lattice has area $|\lambda_+\lambda_-|$ divided by an index dividing 4, since twice every cycle is a sum of a plus and a minus cycle. The denominator lattice in the determinant is the dual of the module of Néron differentials over $\mathcal O_F$. In the basis given by $\omega$ it agrees at 7 with $\mathcal O_F$ by good reduction, so its covolume differs by a rational 7-unit from $2^{-6}\sqrt{|D_F|}$. Here $|D_F|=3^6 7^{10}$ by the cyclotomic discriminant formula. This accounts for the cancellation of the factor $7^5$.

Consequently the rational BSD quotient has 7-valuation at most zero. On the other hand $E(F)[7]=0$, since 43 splits completely in $F$, reduction is good there, and
$$
 \#E(\mathbf F_{43})=44+\sum_{x\bmod43}\left(\frac{x^3-3}{43}\right)=39.
$$
By the corollary the quotient is the order of the Tate–Shafarevich group times the product of Tamagawa numbers divided by $|E(F)|^2$. Its valuation is thus nonnegative and the Tate–Shafarevich group has no 7-torsion. The Selmer exact sequence now gives $\mathrm{Sel}_7(E/F)=0$. Restriction to $F$ is injective on $\mathrm{Sel}_7(E/M)$ by corestriction and $[F:M]=2$, so this group vanishes too.

## 2. Local conditions under restriction

Write $V=E[7]$. Let $A=M_v$, $B=N_w$ at a finite place $w$ over $v$. We show that if a class of $H^1(A,V)$ restricts into the local Kummer image over $B$, it already belongs to the local Kummer image over $A$.

* At good primes of residue characteristic different from 7 the Kummer image is the unramified subgroup. Indeed division by 7 on the reduction lifts over the maximal unramified extension by étaleness. Equality follows by counting, since the kernel of reduction is uniquely 7-divisible and the kernel and cokernel of Frobenius minus one on $V$ have the same order. Inertia is unchanged under $B/A$.
* At 2 and 3 the curve has additive reduction over the rationals (the conductor exponents are 2 and 5) and $A/\mathbf Q_v$ is unramified. It retains additive reduction, so its formal group, additive smooth quotient and component group of order at most four all have trivial quotient by 7. Thus $E(A)/7=0$ and $H^1(A,E)[7]=0$ by local Tate duality. The Kummer sequence gives $H^1(A,V)=0$.
* At 7 the reduction is good ordinary with trace 5. We detail this case because $B/A$ can ramify.

At 7 write $0\to V^+\to V\to V^-\to 0$ for the connected–étale sequence on geometric 7-torsion, so $V^-$ is the line of geometric points of the special fiber killed by 7. It is unramified, with arithmetic Frobenius over $\mathbf F_7$ acting by 5 by the Frobenius polynomial. Since $A=\mathbf Q_7(\zeta_7)$ has residue degree one, for $T=A,B$ the residue degree $d$ over $\mathbf Q_7$ is a power of 7. Thus $5^d\ne 1$ modulo 7. The determinant character is trivial over $T$ by the Weil pairing. Neither line has invariants over $T$, and $E(T)[7]=0$.

The local Kummer condition over $T$ is exactly the kernel of
$$
 H^1(T,V)\longrightarrow H^1(T,V^-).
$$
In fact a point is congruent modulo 7 times $E(T)$ to a formal point because the group on the residue field has order prime to 7. For a formal point choose a division point over the algebraic closure and subtract a geometric 7-torsion point with the same reduction, using the surjection to $V^-$. This gives a division point reducing to zero, hence a cocycle in $V^+$. For equality, the kernel is the injective image of $H^1(T,V^+)$. Local duality and the Euler characteristic formula give its dimension $[T:\mathbf Q_7]$ over $\mathbf F_7$, since both $V^+$ and its Tate dual $V^-$ have zero invariants. The same dimension for $E(T)/7$ follows from the formal logarithm on a finite-index open subgroup and the absence of 7-torsion. This proves the description. Restriction on $H^1(A,V^-)$ is injective by inflation–restriction, since $(V^-)^{G_B}=0$. The claimed descent of the local condition follows.

## 3. Global conclusion

Let $G=\mathrm{Gal}(N/M)$. The calculation at 7 implies $E(N)[7]=0$. Inflation–restriction therefore identifies $H^1(M,V)$ with $H^1(N,V)^G$. The local result, and the absence of any real place, show
$$
 \mathrm{Sel}_7(E/N)^G=\mathrm{Sel}_7(E/M)=0.
$$
A nonzero finite vector space over $\mathbf F_7$ with an action of a 7-group has nonzero invariants by counting orbits. Thus $\mathrm{Sel}_7(E/N)=0$, and $E(N)$ has rank zero by finite generation. The [local argument at 3](MordellAbelian.md) excludes torsion, since 3 is unramified in $N$. This proves the theorem.

This leaves fields whose normal closure after adjoining $\zeta_7$ has degree over $M$ divisible by some prime other than 7. The orbit count above gives no conclusion for a general finite group.
