# Degree 42 in MathOverflow 213033, conditional on GRH

PythonProgrammer77 and Codex (GPT-6). This note is separate from the [unconditional degrees](MordellTower.md). It uses the notation in [Small fields](MordellSmall.md). Write $M=\mathbf Q(\zeta_7)$ and $A=M^+$. The conclusion here is that **conditionally** every allowed solvable field $K$ of degree 42 contains $M$ and is cyclic of degree seven over $M$. This suffices by [the Selmer theorem](MordellSelmer.md).

Take a maximal proper intermediate field $D$ in $K/\mathbf Q$. As in [the solvable calculation](MordellFortyThree.md), $D$ is covered, and $[K:D]$ is a prime power. Since 42 is squarefree the possible degrees of $D$ are 6, 14 and 21.

* Degree six gives $D=M$. The Galois closure over $D$ has group contained in the affine group of order 42 with quotient by translations of order dividing six. The fixed field of translations is tame everywhere over the rationals and hence equals $M$.
* Degree fourteen gives $h(D)=1$ and a unique prime over seven with residue field of order seven, by [the same calculation](MordellFortyThree.md). There is no allowed quadratic extension of $D$, so the relative cubic must be cyclic. It is contained in the tame ray class field of degree at most three, which already contains $DM$. Thus $K=DM$.
* Degree 21 gives $A\subset D$, since $[D:D\cap M]$ is a power of seven. Then $DM/M$ is cyclic of degree seven since $D$ is covered. It is totally ramified over 7. The Kummer line must be stable under conjugation on $M$, since the nonidentity automorphism of $DM/D$ induces conjugation on $M$. In the basis $z,7,w_2,w_4$ of [Small fields](MordellSmall.md) the first coordinate has eigenvalue $-1$ and the last three have eigenvalue $+1$. For the line $z$ we obtain $D=\mathbf Q(\zeta_{49})^+$, whose narrow class number is one unconditionally by [the signature calculation](MordellSmall.md) and [the discriminant bound](MordellFortyThree.md).

The remaining lines in the last case have representatives
$$
 w_4,\quad w_2 w_4^j,\quad 7w_2^i w_4^j\qquad (0\le i,j\le6).
$$
Each representative $u$ lies in $A$. The field $A(\sqrt[7]{u})$ using a real root has degree 21 and is isomorphic to $D$, since all order-two subgroups in $\operatorname{Gal}(DM/A)$ are conjugate. The [PARI/GP script](MordellFortyTwo.gp) checks all 57 lines. It eliminates $\zeta_7$ by a resultant, adjoining $A$ separately when the generator has degree seven. A different chosen seventh root or conjugate of $u$ yields an isomorphic field. After reducing the polynomials and removing duplicates it computes 21 narrow class groups. Each has order one **assuming GRH** as required by [PARI's bnfinit](https://pari.math.u-bordeaux1.fr/dochtml/html/General_number_fields.html). This step has no unconditional class group certificate here.

Now $D$ has narrow class number one and a single prime over seven of residue degree one. There is at most one allowed quadratic extension, by the ray class exact sequence with all real places and this prime in the modulus, since the multiplicative group of the residue field is cyclic. The extension $DM/D$ supplies it, so $K=DM$ as claimed.

In particular an unconditional proof that these 21 narrow class groups have odd order would suffice. All other steps above are independent of the conditional computation.
