# A solvable obstruction in degree 43 for MathOverflow 213033

PythonProgrammer77 and Codex (GPT-6). This is a classical argument with a [PARI/GP certificate](MordellFortyThree.gp). It uses the notation, proofs and certificates of [Small fields](MordellSmall.md).

Write $M=\mathbf Q(\zeta_7)$, $C=\mathbf Q(\zeta_{49})$, $R=C^+$ and $L$ for the Hilbert class field of $C$. Call a number field allowed if it is unramified at all finite primes away from 7. Call it covered if it embeds into an allowed finite Galois extension of $M$ of 7-power degree. By the [Selmer calculation](MordellSelmer.md), the curve $E:y^2=x^3-3$ has no affine points over covered fields.

* Every allowed field of degree at most 41 with solvable Galois closure is covered.
* If an allowed Galois extension $N/\mathbf Q$ has solvable group $G$ with $49\nmid |G|$, it is covered if and only if $L\not\subseteq N$. In particular it is covered if $43\nmid |G|$. A nonzero point under these hypotheses on $G$ would force rank at least 42 over $N$.
* There exists an allowed solvable field of degree 43 that is outside this argument. Its Galois closure is $L$ with group $C_{43}\rtimes C_{42}$ acting faithfully on the 43 letters. This is an obstruction to the field inclusion. A separate Selmer calculation at 43, given in the companion note on cyclotomic fields, rules out points on $E$ even over $L$.

## Two class groups

First $R$ has class number one. Indeed, its Hilbert class field is totally real and has root discriminant $7^{38/21}<34$. The bound in [Small fields](MordellSmall.md) works already at degree 84 with a small adjustment. Take $c=7$ in [Miller, Lemma 5.1](https://www.impan.pl/shop/publication/transaction/download/product/83125). The identical integral estimate, with denominator 49 in place of 64, gives for $n\ge84$
$$
 \log\operatorname{rd}\ge\log(4\pi)+1+\gamma
 -\frac{7\zeta(3)/2+\pi^2/3}{49}-\frac{14\sqrt\pi}{n}
 >\log(12.4)+1.5-8/49-0.3>\log 34.
$$
Thus $h(R)\le3$. The group of order seven over $M^+$ would act trivially on any group of this size. The norm followed by extension of ideals acts by seven on this class group and also vanishes since $h(M^+)=1$, proving the claim.

The [relative class number formula, Proposition 9.12 and Theorem 9.15](https://tlovering.wordpress.com/wp-content/uploads/2015/02/cyclotomic-fields-and-flt9.pdf#page=53) now gives
$$
 h(C)=98\prod_{j=1}^{21}\left(-\frac1{98}\sum_{k=0}^{41}
 [3^k]_{49}\zeta_{42}^{k(2j-1)}\right)=43.
$$
Here 3 generates the unit group modulo 49, the brackets denote least positive residues, and the unit index equals one. For characters induced from conductor 7 the same sum gives the Bernoulli number after division by 49, by grouping lifts of each residue modulo 7 and using vanishing of the character sum. The script evaluates the product exactly in the cyclotomic quotient ring.

The action of $\operatorname{Gal}(C/\mathbf Q)$ on the class group is faithful. For each subgroup of prime order 2, 3 or 7 the fixed field has class number one. These fields are respectively $R$, the compositum of the cyclic septic and $\mathbf Q(\sqrt{-7})$ certified in [Small fields](MordellSmall.md), and $M$. A subgroup acting trivially would therefore both annihilate the class group by its norm sum and multiply it by its order. This is impossible. Class field theory and Schur–Zassenhaus give the asserted Galois group of $L/\mathbf Q$. A complement fixes a degree-43 field and has trivial core by faithfulness. As $L/C$ is everywhere unramified, this degree-43 field is allowed. Its degree rules out coverage.

## All solvable Galois groups with at most one factor of seven

An allowed Galois extension is covered exactly when its Sylow 7-subgroup is normal. Indeed, the fixed field in this case is tame and lies in $M$ by [the tame argument](MordellTame.md). Conversely the Galois group over the intersection with $M$ must be a 7-group.

Suppose an allowed solvable Galois field with $49\nmid |G|$ is not covered. Pass to one of its Galois subfields $B$ of least degree still having this property. A minimal nontrivial normal subgroup $V$ in $\operatorname{Gal}(B/\mathbf Q)$ is elementary abelian of exponent $\ell\ne 7$, since a normal subgroup of order seven would itself be Sylow. Write $T=B^V$, $H=\operatorname{Gal}(T/\mathbf Q)$. The group $H$ has a normal Sylow subgroup $P$ of order seven. It acts nontrivially on $V$, since otherwise its preimage would be a direct product of $V$ and a characteristic Sylow 7-subgroup. Thus $V^P=0$ by irreducibility under $H$.

The compositum $J=TM$ is cyclic of degree seven over $M$. It is totally ramified at 7 since $M$ has one prime there and class number one. In particular the inertia of $B/\mathbf Q$ maps onto $H$ and its wild subgroup maps onto $P$. The intersection of inertia with $V$ centralizes this wild subgroup, as both are normal in inertia with coprime orders. Hence the intersection is trivial. It follows that $B/T$ is unramified at all finite places, disjoint from $J/T$ by total ramification. Consequently $BJ/J$ gives an equivariant quotient $V$ of the ordinary class group of the totally imaginary field $J$. Here $\operatorname{Gal}(J/M)$ acts through $P$.

There are only four possible $J$, from the four eigenlines of [Small fields](MordellSmall.md). For the radicals 7 and $w_2$ the complement of order six acts faithfully on the order-seven group. Its fixed field is a septic of class number one. For $w_4$ use instead the subgroup of order two that acts by inversion. Its fixed field is the compositum of the septic with $M^+$, of degree 21. The script verifies both defining inclusions and certifies narrow class number one using full `bnfcertify`.

In each of these three cases let $U$ be the indicated acting subgroup. Its norm sum annihilates $V$ since the fixed field has class number one. Yet a nontrivial $P$-eigenvector over $\overline{\mathbf F}_\ell$ has translates by $U$ in distinct eigenspaces, so their sum is nonzero. This argument also works when $\ell$ divides $|U|$.

This leaves only $J=C$, so $BJ=L$ and $|V|=43$. Since $B$ and $J$ are disjoint and Galois over $T$, the subgroup $\operatorname{Gal}(J/T)$ acts trivially on $V$. Faithfulness forces $T=J$ and hence $B=L$. The converse follows from $43\mid [L:\mathbf Q]$.

Finally, apply the criterion to the fixed field of the kernel of the action on $E(N)$. If the point group is nontrivial, this field cannot be covered. The faithful image therefore has an element of order 43. The point group is finitely generated and torsion-free, by the [Lean rank argument](MordellRank.lean). A nonidentity rational matrix of order 43 has minimal polynomial divisible by $\Phi_{43}$, proving the bound.

## The degree bound

Assume that $K$ is a counterexample to coverage of least degree among the solvable cases of degree at most 41. By [Small fields](MordellSmall.md) its degree is at least 28. For a maximal proper subfield $D$ put $b=[D:\mathbf Q]$ and $a=[K:D]$. By minimality $D$ is covered, hence $b\mid6$ or $b=7,14$ since $b\le20$. The Galois closure of $K/D$ has a primitive solvable group $V\rtimes H$ with $a=p^r$, $V=\mathbf F_p^r$ and $H\le\mathrm{GL}_r(p)$ irreducible, as proved in the earlier note.

* For $b=1$, the prime powers in the range are $29,31,32,37,41$. The order of the affine group has at most one factor of 7 in each case and has no factor 43. The Galois criterion gives coverage.
* For $b=2,3,6$ the admissible $a$ are respectively $16,17,19$ or $11,13$ or $5$. All the groups have order prime to 7 except possibly for $a=16$, and that case was excluded by the four-dimensional irreducibility argument of [Small fields](MordellSmall.md). Tameness gives coverage.
* For $b=7$ we have $a=4,5$. The Galois closure over $\mathbf Q$ of $D$ has group contained in the affine group of order 42. Over this closure the remaining Galois group embeds in a product of subgroups of $S_a$, by considering all conjugates of $K$. Thus the full Galois group has only one factor of 7 and no factor 43. Again use the criterion.
* For $b=14$, necessarily $a=2$. The field $D$ contains $D_0=\mathbf Q(\sqrt{-7})$ since $[D:D\cap M]$ is a power of seven. Then $DM/M$ is cyclic of degree seven, as an index-seven subgroup in a finite 7-group is normal. It is totally ramified over 7. The Kummer line is stable under $\operatorname{Gal}(M/D_0)$ since $DM/D_0$ is Galois. Indeed the conjugates under this order-three action preserve $DM$ by lifting the action while fixing $D$, using disjointness over $D_0$. The table and three mixed-line certificates in [Small fields](MordellSmall.md) show $h(D)=1$. For a coordinate line the degree-14 field is the compositum of a septic and $D_0$, since complements of order three are conjugate. For a mixed line it is precisely the degree-14 field checked there, up to conjugation. There are no real places. A quadratic extension allowed over $D$ would be tame and its group a quotient of the ray class group modulo the unique prime over 7. This group is a quotient of $\mathbf F_7^\times/\{1,-1\}$ by the ray class exact sequence. Its order is odd, which excludes $K$.

This proves the bound. Degree 42 is left open by this calculation, in particular for quadratic extensions of nonnormal fields of degree 21.
