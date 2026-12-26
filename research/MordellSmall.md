# Small fields in MathOverflow 213033

PythonProgrammer77 and Codex (GPT-6). These are classical results with [supplementary PARI/GP checks](MordellSmall.gp), independent of the Lean proof files.

**Theorem.** Take a number field $K$ of absolute discriminant a power of 7. The curve $y^2=x^3-3$ has no affine point over $K$ in either of the following cases.

* $[K:\mathbf Q]\le7$.
* $[K:\mathbf Q]\le27$ and the Galois closure has solvable group.

In both cases $K$ embeds into a Galois 7-extension of $M=\mathbf Q(\zeta_7)$ unramified away from 7. This proves the assertion by [the Selmer argument](MordellSelmer.md). We give the details of the field inclusion. Throughout, allowed fields are unramified at all finite primes other than 7. This condition passes to composita, subfields and Galois closures. We use [the tame case](MordellTame.md), which shows that every tame allowed field lies in $M$.

## A discriminant bound

A totally real field of degree $n\ge168$ has root discriminant greater than 35. Here are details to make the unconditional bound explicit. Apply [Miller, Lemma 5.1](https://www.impan.pl/shop/publication/transaction/download/product/83125) with empty prime set and $c=8$, using that the class number is at least 1. This gives
$$
 \log\operatorname{rd}\ge \pi/2+\gamma+\log(8\pi)-I-16\sqrt\pi/n,
$$
where $I$ is the integral of $(1-e^{-x^2/64}/\cosh(x/2))(\operatorname{csch}(x/2)+\operatorname{sech}(x/2))/2$ from 0 to infinity. Replacing the exponential by 1 gives $\log 2+\pi/2-1$, by integration after putting $y=x/2$. The error is at most
$$
 \frac{1}{64}\int_0^\infty x^2\left(\frac1{\sinh x}+\frac1{1+\cosh x}\right)\,dx
 =\frac{7\zeta(3)/2+\pi^2/3}{64}<\frac18,
$$
by the exponential series (or integration by parts in the second integral). Thus the lower bound exceeds $\log(12)+1+1/2-1/8-29/168>\log(35)$.

## Degree seven

Only wild ramification needs consideration. In degree seven this forces total ramification. For the Galois closure $L$ the group acts transitively on seven letters. The [transitive subgroup list](https://library.slmath.org/books/Book45/files/book45.pdf#page=61) gives the affine subgroups, $\mathrm{GL}_3(2)$, $A_7$ and $S_7$. [Jones and Roberts, Theorem 4.3](https://hobbes.la.asu.edu/papers/OnePrimeJR.pdf) excludes $S_7$ and $\mathrm{GL}_3(2)$ at the prime 7.

Suppose the group is $A_7$. The decomposition group at 7 normalizes the wild inertia subgroup of order 7. Its order is odd, since the normalizer of a 7-cycle subgroup in $A_7$ has order 21. We claim $L$ is totally real. Pull back the central double cover of $A_7$ obtained from $\mathrm{Spin}(7)\to\mathrm{SO}(7)$ on real permutation matrices. The obstruction lies in $H^2(\mathbf Q,\{\pm1\})=\operatorname{Br}(\mathbf Q)[2]$. It vanishes at 7 by odd order, and at all other finite places because an unramified representation lifts by choosing any lift of Frobenius. By Brauer reciprocity it vanishes at infinity. But a nonidentity involution in $A_7$ is a double transposition, a rotation by $\pi$ on a two-plane fixing its orthogonal complement. Both lifts have order four (their squares in the Clifford algebra are $-1$). Thus complex conjugation must be trivial.

Write $7t$ for the inertia order, $t\mid 3$, and $b\ge1$ for the last positive lower ramification index with nontrivial group. The different exponent upstairs is $7t-1+6b$ by Hilbert's formula. The local extension over the septic field is tame of index $t$, so by transitivity the septic different exponent is $6+6b/t$. This is at most 13 by the Eisenstein derivative bound, and even because the discriminant is a square. Hence $6b/t\le6$. This gives
$$
 \operatorname{rd}(L)=7^{(7t-1+6b)/(7t)}\le 7^{38/21}<35,
$$
contrary to the bound above. We are left with subgroups of the affine group of the line over $\mathbf F_7$. Their normal Sylow 7-subgroup has tame fixed field and hence $LM/M$ has 7-power degree. This settles degree seven.

## Kummer lines and the computations

We record more detail about the fields encountered in larger solvable degrees. Put $z=\zeta_7$, $s=z+z^{-1}$ and write $\sigma_a(z)=z^a$. Modulo seventh powers the allowed Kummer radicals of $M$ have basis
$$
  z,\quad 7,\quad w_2,\quad w_4,\qquad
  w_i=\prod_{j=1}^3 \sigma_j(s)^{[j^{-i}]_7}
$$
with exponents taken in $\{1,\ldots,6\}$. Indeed $M$ has class number one, so any allowed radical can be represented by a unit away from 7 (valuations away from 7 must be multiples of seven). The unit theorem gives dimension four including the root of unity and the single prime above 7. The four elements are eigenvectors with distinct exponents $e=1,0,2,4$ respectively, meaning $\sigma_a(u)=u^{a^e}$ modulo seventh powers. The script checks this for the generator 3 and checks degree 42 over the rationals after adjoining a seventh root to $M$. This proves nonvanishing of all four classes. For a line stable under a subgroup of the tame group, conjugation on the order-seven Kummer group is by $a^{1-e}$, by the Kummer pairing, using the restricted exponent on that subgroup.

For each of the four individual lines the extension is Galois over the rationals of type $C_7\rtimes C_6$, allowing nonfaithful action. The complements are conjugate by Schur–Zassenhaus. There is therefore one septic subfield up to isomorphism. Every allowed septic field is obtained this way, by the preceding section. The script computes the four septic subfields and verifies the following with unconditional class group certificates. For septic fields it uses full `bnfcertify`. In degree 14 it first checks that the computed class group has order one and uses `bnfcertify(A,1)` to prove that the true class group is a quotient of this trivial group. No certification of fundamental units in degree 14 is needed.

| Radical | Septic discriminant | Narrow class number | Class number after adjoining $\sqrt{-7}$ |
| --- | ---: | ---: | ---: |
| $z$ | $7^{12}$ | 1 | 1 |
| $7$ | $-7^{13}$ | 1 | 1 |
| $w_2$ | $-7^{11}$ | 1 | 1 |
| $w_4$ | $-7^9$ | 1 | 1 |

For the group of order three fixing $D=\mathbf Q(\sqrt{-7})$ the two exponents 1 and 4 coincide. The extra stable lines are represented by $w_4 z^j$ for $1\le j\le6$, paired under complex conjugation by $j\leftrightarrow 7-j$. Each gives a cyclic degree-seven extension of $D$, the degree-14 field fixed by the order-three factor in the Kummer extension over $D$. The script verifies class number one in all three cases up to conjugation. There is no ambiguity from taking a degree-14 subfield over the rationals. A subgroup of order three of automorphisms of the degree-42 field preserves $M$ and injects into its tame group, hence fixes $D$.

The final finite check concerns $R=\mathbf Q(\zeta_{49})^+$. The 21 conjugates of $\zeta_{49}+\zeta_{49}^{-1}$ are units by $\Phi_{49}(-1)=1$. Together with $-1$ their signs span all 21 signatures. The script verifies this over $\mathbf F_2$, using that the cosine at residue $j$ is negative precisely for $13\le j\le36$ modulo 49. Consequently every abelian extension of $R$ unramified at all finite places is totally real by the equality of narrow and ordinary class groups. Such an extension cannot have degree eight over $R$, since its absolute degree would be 168 and its root discriminant would equal $7^{38/21}$ (there are two of conductor 7 and eighteen of conductor 49).

## Solvable fields up to degree 27

Take a counterexample of minimal degree to the field inclusion in this range. Take a maximal proper subfield $D$ of $K$ and set $a=[K:D]$, $b=[D:\mathbf Q]$. By minimality $D$ lies in an allowed Galois 7-extension of $M$. Since $b\le13$ we have $b\mid6$ or $b=7$.

First suppose $b=7$. Then $a=2$ or 3. The maximal abelian extension of $D$ of degree prime to 7 unramified outside 7 and infinity has degree at most six. Indeed the narrow class number is one and the unique prime over 7 has residue field of order seven, so the tame ray class group is a quotient of the residue field units. The extension $DM/D$ has degree six, since the two original degrees are coprime. Thus a cyclic extension in our range is contained in $DM$. A non-Galois cubic would give an $S_3$ closure over $D$ with quadratic subfield $D(\sqrt{-7})$. Its tame inertia must be cyclic and map onto the quadratic group by ramification. It therefore has order two. This would give an everywhere unramified cyclic cubic extension of $D(\sqrt{-7})$, excluded by the table.

Hence $b\mid6$ and $D\subset M$. Write $N$ for the Galois closure of $K/D$. This is a primitive solvable permutation extension. In particular $a=p^r$ and its group is $V\rtimes H$, with $V=\mathbf F_p^r$ acting by translations and $H\le\mathrm{GL}_r(p)$ acting faithfully and irreducibly. Indeed a minimal nontrivial normal subgroup is elementary abelian by solvability and transitive by primitivity. Being abelian and transitive it acts regularly. Its point stabilizer complement acts faithfully, and an invariant proper nonzero subspace would give a block system. Put $T=N^V$.

If $p=7$ then $a=7$, so $T$ is tame and contained in $M$. The resulting cyclic 7-extension after base change lies in a Galois 7-extension of $M$ even after taking all conjugates. If $p\ne7$ and $7\nmid |H|$ the whole field is tame. The order formula for $\mathrm{GL}_r(p)$ now leaves only $a=8,16$ among prime powers at most 27 with $p\ne7$.

For $a=16$ take a nontrivial minimal normal subgroup $A$ in $H$. It is elementary abelian of odd prime exponent $\ell$, since a normal 2-subgroup would have an invariant fixed space and act trivially. Restrict to $A$ and decompose the four-dimensional space over $\mathbf F_2$ into isotypic components. No trivial constituent occurs, since $V^A$ is $H$-stable. Every irreducible constituent has dimension $d=\operatorname{ord}_\ell(2)$, so $d=2$ or 4. There are at most two isotypic components. An element of order seven in $H$ would preserve each component and act on the corresponding character through its Frobenius orbit of length $d$, hence fix every character. It would centralize $A$ and belong to a product of groups $\mathrm{GL}_m(2^d)$ with $md\le4$. None has order divisible by seven.

For $a=8$ we have $b=1,2,3$. The solvable subgroup $H$ of $\mathrm{GL}_3(2)$ containing an element of order 7 normalizes a Sylow 7-subgroup $P$. Indeed the ambient simple group has order 168 and eight Sylow 7-subgroups. If the subgroup had eight, its index in the ambient group would be at most three, impossible by simplicity. Thus $H$ is cyclic of order 7 or the nonabelian group of order 21. In the second case $T^P/D$ is cyclic cubic and tame, hence contained in $M$. In either case $TM/M$ is cyclic of order 7. The prime over 7 ramifies in $T/T^P$ since $T^P\subseteq M$ has class number one (also immediate from the Minkowski bound for each subfield). Thus the inertia of $N/D$ contains a wild subgroup mapping onto $P$. The intersection of inertia with $V$ centralizes that subgroup, since both are normal in inertia and have coprime orders. An element of order seven acts without fixed vectors on $V=\mathbf F_2^3$, so $N/T$ is unramified at all finite places.

It remains to check the possible $T$.

* For $D=\mathbf Q$ the four exponents give actions of orders $1,6,6,2$. Thus only the cyclic case occurs and $T$ is the real cyclic septic in the table. Its narrow class number rules out $N$.
* For $b=3$ the cubic quotient is impossible since $[M:D]=2$. Trivial conjugation on $P$ requires odd exponent, leaving only the line of $z$. Thus $T=R$ and the signature and discriminant argument above excludes $N$.
* For $b=2$ and cyclic $H$ the line has exponent 1 modulo 3. The two coordinate lines and the three mixed pairs were certified above. The class numbers rule out $N$.
* For $b=2$ and nonabelian $H$ the line is that of 7 or $w_2$. Here $T$ is the full degree-42 field. Take $h\in H$ of order three. Its fixed field $J$ in $T$ is a quadratic compositum in the table, with class number one. On the class group of $T$ the operator $1+h+h^2$ vanishes by taking the norm to $J$ and extending ideals back to $T$. By class field theory it must therefore vanish on the quotient $\mathrm{Gal}(N/T)=V$, as $T$ is totally imaginary. Yet over an algebraic closure of $\mathbf F_2$ a nonzero $P$-eigenvector and its two translates by $h$ lie in three distinct eigenspaces. Their sum is nonzero, a contradiction.

This finishes the solvable case. No classification of arbitrary higher-degree extensions is asserted here.
