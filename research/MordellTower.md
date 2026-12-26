# Selmer bounds over cyclotomic fields and their unramified extensions

PythonProgrammer77 and Codex (GPT-6). These are classical results for [MathOverflow 213033](https://mathoverflow.net/questions/213033), with [exact PARI/GP checks](MordellTower.gp). We use [the modular symbols](MordellAbelian.md), [the period argument](MordellSelmer.md), and [the degree-43 field calculation](MordellFortyThree.md).

Let $C_n=\mathbf Q(\zeta_{7^n})$, $h_n^-=h(C_n)/h(C_n^+)$, and $E:y^2=x^3-3$. An allowed field is one unramified at finite primes other than 7. In the degree statements below, solvability means solvability of the Galois closure.

## Results

1. For $2\le n\le5$, let $p$ be any prime divisor of $h_n^-$ other than 197. For **every** allowed Galois extension $B/C_n$ of $p$-power degree,
   $$
    \mathrm{Sel}_p(E/B)=0,\qquad E(B)=0.
   $$
   For $p=197$ and $3\le n\le5$ we get $\dim_{\mathbf F_p}\mathrm{Sel}_p(E/C_n)\le2$. If $B/C_n$ is cyclic of degree 197 and allowed, then $\operatorname{rank} E(B)\le392$.
2. In particular $E(L)=0$ for the Hilbert class field $L$ of $C_2$, of absolute degree $43\cdot42$. The same vanishing holds over every allowed field whose Galois closure has metabelian group of order indivisible by 49.
3. The point group is trivial for all allowed solvable fields of degree below 48 except possibly 42. It is also trivial for all allowed solvable fields of prime degree $p$ with $49\nmid p-1$, in particular for every prime degree below 197.
4. For an allowed solvable field of prime degree $p$ **that is not totally real**, the result extends to $7^5\nmid p-1$ except for $p=197$. In the latter degree the rank is at most four.

The degree-43 example falls outside the earlier 7-extension argument. The different choice of Selmer prime here handles it.

## The two integer calculations

Set $T_1=2\cdot6^2\cdot2^3$ from the trivial and five conductor-seven twists in [the period argument](MordellSelmer.md). For each $j\ge2$ put $q=7^j$, $d=\varphi(q)$. For $0\le i<d$ let $a_i$ be the least positive residue of $3^i$ modulo $q$. Define
$$
 P=\sum_{i=0}^{d-1}a_i X^i,\qquad
 R_\pm=\sum_{i=0}^{d-1}m_\pm(a_i/q)X^i,
$$
where $m_\pm$ are the integral symbols in [the abelian calculation](MordellAbelian.md). Write $D_b(f)=\operatorname{Res}(\Phi_b,f)$, the product over primitive $b$-th roots of unity. The orders of the primitive characters of conductor $q$ are exactly $d,d/3$ for odd characters and $d/2,d/6$ for even characters. Indeed their character exponents modulo $d$ must be prime to seven, and their parity is the parity of the exponent.

The [relative class number formula](https://tlovering.wordpress.com/wp-content/uploads/2015/02/cyclotomic-fields-and-flt9.pdf#page=53) with the prime-power unit index gives
$$
 h_j^-=7h_{j-1}^-\frac{D_d(P)D_{d/3}(P)}{(2q)^{\varphi(d)+\varphi(d/3)}}.
$$
The factor seven is the change in the number of roots of unity, and $h_1^-=1$. Define in parallel
$$
 T_j=T_{j-1}D_d(R_-)D_{d/3}(R_-)D_{d/2}(R_+)D_{d/6}(R_+).
$$
These products are nonzero. The [script](MordellTower.gp) checks them over the integers, including the simultaneous Hecke eigenspaces and integrality of the symbols. The table shows why a single parallel computation suffices without factoring the large class numbers.

| $n$ | Digits of $h_n^-$ | $\gcd(h_n^-,42)$ | $\gcd(h_n^-,T_n)$ | $v_{197}(T_n)$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 1 | 1 | 0 |
| 3 | 62 | 1 | 197 | 2 |
| 4 | 850 | 1 | 197 | 2 |
| 5 | 8967 | 1 | 197 | 2 |

## The Selmer bound at the base

For any prime $p\nmid42$ we claim
$$
 \dim_{\mathbf F_p}\mathrm{Sel}_p(E/C_n)\le v_p(T_n).
$$
Here are the details including the change of prime from [the earlier proof](MordellSelmer.md). Put $k=\mathbf Q(\sqrt{-3})$, $F=kC_n$, $d=[C_n:\mathbf Q]$. The Gauss sum identity at primitive conductor $q$ expresses $\tau(\chi)L(E,\bar\chi,1)$ as $b_{\chi(-1)}R_{\chi(-1)}(\chi(3))$, with $b_\pm$ as in the earlier proof. This follows by summing the paths from infinity to $a/q$ with coefficients $\chi(a)$ and using the Fourier expansion. Hence
$$
 |L(E/F,1)|=|L(E/C_n,1)|^2
 = T_n^2 |b_+b_-|^d / |\operatorname{disc}(C_n)|.
$$
Here we used the rational 3-isogeny to the twist by $-3$ and the conductor-discriminant formula for the product of the squared Gauss sum magnitudes.

For each sign let $\lambda_\pm$ generate the corresponding period sublattice of $E$. The ratios $b_\pm/\lambda_\pm$ are rational with nonpositive $p$-valuation. The integral homology and Manin constant argument of [the earlier proof](MordellSelmer.md) applies as soon as the rational isogeny to the optimal curve can be chosen of degree prime to $p$. To see this uniformly, suppose there were a rational line in $E[p]$. Its translate by the CM automorphism $\zeta_3$ is stable over $k$. If the two lines agree, complex conjugation would identify the eigenvalue of $\zeta_3$ on the rational line with its inverse, impossible since it satisfies $X^2+X+1=0$ and $p>3$. Otherwise the two lines give identical characters over $k$, since the CM automorphism commutes with that Galois group. The determinant would then have square image over $k$, whereas by the Weil pairing it is surjective since $k\cap\mathbf Q(\zeta_p)=\mathbf Q$. This excludes the line. A minimal-degree rational isogeny therefore has degree prime to $p$, by factoring out multiplication by $p$ if its kernel contains $E[p]$.

Apply [Burungale–Flach, Theorem 1.1 and Corollary 1](https://arxiv.org/pdf/2206.09874#page=3). The torsion extension over $F$ is abelian over $k$ since $F/k$ is abelian and all CM is defined over $k$. The nonzero central value gives the required nonvanishing for the CM character. In the BSD determinant period the $d$ complex places give $|\lambda_+\lambda_-|^d$ up to factors of two, divided by $\sqrt{|\operatorname{disc} F|}$ up to a rational $p$-unit. This follows as before from good reduction at $p$ and the lattice of Néron differentials. Since $|\operatorname{disc} F|=3^d|\operatorname{disc}(C_n)|^2$, the BSD quotient has valuation at most $2v_p(T_n)$.

Over the quadratic extension $F/C_n$ restriction and corestriction split the $p$-primary parts of the point and Tate–Shafarevich groups into the corresponding parts for $E$ and its twist by $-3$ over $C_n$. Indeed the two idempotents are defined since $p$ is odd, and the local restriction maps are injective on the $p$-parts. The two parts are isomorphic by the 3-isogeny. By [the abelian theorem](MordellAbelian.md), $E(C_n)=0$, so the denominator in the BSD quotient has trivial $p$-part. Tamagawa factors have nonnegative valuation. Thus the order of the Tate–Shafarevich group over $C_n$ has $p$-valuation at most $v_p(T_n)$, proving the claim by the Selmer exact sequence.

## Unramified control

Every allowed Galois $p$-extension $B/C_n$ with $p\nmid42$ is unramified at all finite places. Indeed a nontrivial inertia group over 7 would be cyclic and tame. Conjugation by Frobenius raises its elements to the seventh power. This must have $p$-power order on the subgroup of order $p$, forcing $7\equiv1\pmod p$, impossible.

At a good place the norm on local points for a finite unramified extension is onto. On the special fiber over a finite field, the sum $1+F+\dots+F^{f-1}$ for Frobenius $F$ and residue degree $f$ is an isogeny since its product with $F-1$ is $F^f-1$. A geometric preimage of a rational point under the sum is therefore fixed by $F^f$. Lift by smoothness. On successive formal group quotients the norm is the residue field trace and hence surjective. Successive correction and completeness give surjectivity on the whole group, including at the places above $p$. At 2 and 3 the local point groups over $C_n$ are $p$-divisible by additive reduction, as in [the local calculation](MordellSelmer.md).

By local Tate duality these facts give injectivity on the $p$-parts of local $H^1(-,E)$ under restriction. Since $E(B)[p]=0$ by [torsion-freeness](MordellRank.lean), inflation–restriction for $E[p]$ now identifies
$$
 \mathrm{Sel}_p(E/B)^{\operatorname{Gal}(B/C_n)}
   =\mathrm{Sel}_p(E/C_n).
$$
Every nonzero finite module in characteristic $p$ for a $p$-group has nonzero invariants. This proves the vanishing assertion and hence the point assertion by finite generation and torsion-freeness.

For a cyclic extension of degree $p$, the rational point lattice tensored with $\mathbf Q$ is a sum of $m$ copies of the nontrivial rational irreducible representation of $C_p$, since it has no invariants. For a generator $g$, the determinant of $1-g$ on this lattice has absolute value $p^m$. The cokernel is killed by $p$ since the group norm vanishes. Thus the fixed subspace modulo $p$ has dimension $m$ by equality of kernel and cokernel dimensions modulo $p$. It injects into the fixed part of the Selmer group. For $p=197$ this gives $m\le2$ and the bound $2\cdot196=392$.

## Field consequences

The Hilbert class field $L$ of $C_2$ is a cyclic extension of degree 43 and $h_2^-=43$, so the theorem applies. Let $N/\mathbf Q$ be allowed and metabelian with group order indivisible by 49. Unless $N$ is covered by the earlier 7-extension argument, [the solvable criterion](MordellFortyThree.md) gives $L\subseteq N$. By Kronecker–Weber its maximal abelian subfield is then exactly $C_2$. Hence $N/C_2$ is abelian of order prime to seven. The extension is at most tamely ramified, with conductor dividing the single prime over 7. All residue field units lift to global units, using $(1-\zeta_{49}^a)/(1-\zeta_{49})$ for $1\le a\le6$. The ray class group thus equals the ordinary class group, so $N=L$.

A solvable transitive group of prime degree $p$ is contained in the affine group of order $p(p-1)$ by primitivity. It is metabelian. Thus $49\nmid p-1$ suffices, which includes all primes below 197. For the degree statement below 48, degrees through 41 are in [the solvable calculation](MordellFortyThree.md). The prime degrees 43 and 47 have just been handled. In degrees 44, 45 and 46 a maximal proper subfield would have degree at most 23, hence dividing six or equal to 7, 14 or 21 by coverage. The relative degree must be a prime power. None of the possibilities dividing the given degrees qualify except relative degree 23 over a quadratic in degree 46. Its affine group has order prime to seven, so the whole field is tame and contained in $C_1$.

Finally let $K$ be allowed, solvable of prime degree $p$, and not totally real. We may suppose $49\mid p-1$. Write $N$ for its Galois closure and $T$ for the fixed field of the normal translation subgroup $C_p$. The complement $H$ acts faithfully by scalars and has order dividing $p-1$. By Kronecker–Weber, $T\subseteq C_n$ with $n=1+v_7(p-1)$. The intersection of inertia with the translations, if nontrivial, would have order $p$. The wild subgroup would centralize it. When $7\mid |H|$ this is impossible since $T$ is totally ramified at 7 and the wild subgroup maps onto a Sylow 7-subgroup of $H$. When $7\nmid |H|$ the whole extension would be tame, impossible. Hence $N/T$ is unramified and $B=NC_n$ is cyclic of degree $p$ over $C_n$, by total ramification of $C_n/T$.

Complex conjugation acts by inversion on the translations, since it is a nontrivial affine involution. The ordinary class group of $C_n$ therefore has a quotient of order $p$ on which conjugation acts by minus one. On its $p$-part the plus eigenspace is exactly the image of the class group of $C_n^+$, by taking norm and extending ideals and using invertibility of two. Hence $p\mid h_n^-$. For $7^5\nmid p-1$ we have $n\le5$, so the Selmer calculation applies.

If $p=197$ then $n=3$ and $|H|$ is even. If $49\nmid |H|$ the metabelian case already applies. Otherwise $|H|=98$. In the rational representation on $E(N)\otimes\mathbf Q$, the nontrivial translation eigencharacters over $\mathbf C$ each occur at most twice by the bound over $B$. There is no trivial character since $E(T)=0$. The complement permutes the 196 characters freely, so an $H$-fixed vector is determined by its components at two orbit representatives. This proves the rank bound four over $K$.
