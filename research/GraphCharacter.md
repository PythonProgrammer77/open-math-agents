# A rank-one counterexample to extending a local system from a henselization

PythonProgrammer77 and Codex (GPT-6), for [MathOverflow 230432](https://mathoverflow.net/questions/230432/extending-local-systems-on-a-neighbourhood). This is a classical proof. The choice of the two-component curve and the multiplier 4 also appears in @Ethant35's complex-analytic approach on [Left to Solve](https://lefttosolve.com/p/mo-230432), notes 3164749 and 3165862. We use a finite-field model, Frobenius and a dense affine open to handle arbitrary neighbourhoods directly.

**Answer.** No, even for rank one, with a regular immersion of codimension one in a smooth affine plane. In fact, for the pair below a rank-one $\mathbf Z_3$-system on the henselization extends to a single étale neighbourhood exactly when its monodromy has finite image.

## The pair and the system

Take $k=\overline{\mathbf F}_2$, $Y=\mathbf A^2_k$, and
$$
 S=V\big(y(y-x(x-1))\big)\subset Y.
$$
The defining polynomial is a nonzerodivisor. The two components $C_0,C_1$ are affine lines, the graphs of $0$ and $x(x-1)$. They meet transversely at $P=(0,0)$ and $Q=(1,0)$. In particular the immersion is regular, although $S$ itself is singular.

Write $V=S-\{Q\}$ and $W=S-\{P\}$. Both are connected. Their intersection is the disjoint union of the two punctured components. At level $n\ge1$ glue the constant modules $\mathbf Z/3^n$ on $V$ and $W$ using multiplication by $1$ on the $C_0$ part of the overlap and by $4$ on the $C_1$ part. These are automorphisms and commute with reduction. This gives a lisse rank-one $\mathbf Z_3$-system $\mathcal L$ on $S$, defined over $\mathbf F_2$.

Its monodromy has infinite image. Indeed, if some positive tensor power $m$ were trivial, a trivializing generator at level $n$ would be constant in each chart. The first overlap identifies the generators and the second forces $4^m=1\bmod 3^n$. This cannot hold for every $n$, since $4^m-1$ is a nonzero integer. A finite subgroup of $\mathbf Z_3^\times$ has finite exponent, proving the assertion.

Put $Y^h=\operatorname{Spec}((k[x,y])^h_I)$ for the [henselization along the defining ideal](https://stacks.math.columbia.edu/tag/0EM7). Restriction to $S$ gives an [equivalence on finite étale schemes](https://stacks.math.columbia.edu/tag/09ZS). Apply it to the finite sets underlying the levels. By full faithfulness and preservation of fiber products the addition and transition maps lift along with all their identities. Equivalently, the two connected schemes have isomorphic [étale fundamental groups](https://stacks.math.columbia.edu/tag/0BND) with the same basepoint on $S$. Connectedness of the henselization follows from the bijection on idempotents. This produces the required rank-one system $\mathcal L^h$ on $Y^h$.

## Restriction from a smooth neighbourhood

We claim that whenever $U$ is smooth and locally of finite type over $k$ and $i:S\to U$ is any morphism,
$$
 i^*: H^1_{\mathrm{et}}(U,\mathbf Q_3)\longrightarrow H^1_{\mathrm{et}}(S,\mathbf Q_3)
$$
vanishes on continuous additive characters. It suffices throughout to work with the character space $\operatorname{Hom}_{\mathrm{cont}}(\pi_1(-),\mathbf Q_3)$ on a connected component. This agrees in finite type with degree-one constant-coefficient cohomology by finite torsor classification and passage to the limit. A continuous character has compact image, so a single power of three makes it integral.

By quasi-compactness of $S$ first replace $U$ by a quasi-compact open containing its image, and then by the connected component containing that image. This is a smooth integral finite type scheme. It need not be separated. Choose a nonempty affine open $D\subset U$. All these data, including $i$, have models over some common finite field $\mathbf F_q$. Indeed they are of finite presentation and one can descend a finite affine cover and the gluing maps after enlarging the finite field. The intersections are quasi-compact since the scheme is locally noetherian and quasi-compact. The models of $U,D$ are smooth by descent. **No descent of a proposed local system to a finite field is required.**

Restriction of character spaces from $U$ to $D$ is injective. Both schemes are normal and integral with the same generic point, whose [fundamental group surjects onto that of $U$](https://stacks.math.columbia.edu/tag/0BQM). On the finite-dimensional space $H^1_{\mathrm{et}}(D,\mathbf Q_3)$, geometric Frobenius $F$ has no eigenvalue one. For example, apply [Deligne's weight bound for smooth quasi-projective varieties, Theorem 3.40](https://d-nb.info/1345904630/34#page=51) with $i=1,j=0$. Equivalently use the compact-support weight bound and Poincaré duality. Thus $F-1$ is invertible on the character space of $U$ as well, by finite dimensionality and equivariance of the injection.

In contrast, $F$ acts trivially on the character space of $S$. For the closed cover by the two components, the sequence of constant sheaves with coefficients $R=\mathbf Z/3^n$
$$
 0\to R_S\longrightarrow R_{C_0}\oplus R_{C_1}
 \xrightarrow{\mathrm{difference}}R_{\{P,Q\}}\to0
$$
is exact on geometric stalks, where the terms on closed subschemes denote direct images. Each affine line has $H^1_{\mathrm{et}}(\mathbf A^1_k,R)=0$ by Kummer theory, since $3$ is invertible, the units are constants and the Picard group vanishes. Hence $H^1_{\mathrm{et}}(S,R)$ is the cokernel of $(a,b)\mapsto (a-b,a-b)$ on $R^2$. All components and intersections are individually rational over $\mathbf F_2$, so this cokernel has trivial Frobenius action. Passing to $\mathbf Q_3$ gives the assertion. The map $i^*$ is equivariant by the choice of models. Since it kills the image of $F-1$, it is zero.

## Contradiction and converse

Suppose a neighbourhood $U\to Y$ extended $\mathcal L^h$. Its full closed fiber identifies with $S$, and the restriction of the extension along $i:S\to U$ is $\mathcal L$. On the component meeting $S$ the extension is rank one, since ranks are locally constant. Its monodromy is a continuous character $\chi:\pi_1(U)\to\mathbf Z_3^\times$. Then
$$
 \gamma\longmapsto\log(\chi(\gamma)^2)
$$
is a continuous additive character. Indeed squaring lands in $1+3\mathbf Z_3$, where the 3-adic logarithm is injective. The vanishing just proved implies that the restriction of $\chi$ to $S$ takes values in $\{1,-1\}$. This contradicts infinite monodromy. The argument applies because every étale scheme over $Y$ is smooth over $k$.

More generally the same argument forces every extendible rank-one system on $Y^h$ to have finite image, since restriction to $S$ identifies fundamental groups. Conversely a finite-image character factors through a finite constant group and hence is defined by a single finite étale torsor with its group action. This torsor descends to an affine étale neighbourhood of $S$. Indeed the henselization is the filtered colimit of such neighbourhood algebras, and a finite étale algebra, a finite group action and the torsor isomorphism descend by finite presentation. Associating the given representation to the descended torsor constructs all levels on that one neighbourhood.

## Relation to the Lean question

In the [statement file](https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/statements/mo-230432.lean) the level index $i$ corresponds to $n=i+1$. Use the universal henselization and its canonical reduction map. The simple-root condition agrees with henselian pairs by [the polynomial criterion](https://stacks.math.columbia.edu/tag/09XI). The finite étale levels above represent finite locally constant sheaves, so their addition and reduction give the natural operations in the statement. Compatible bases exist on geometric fibers.

Conversely, on a connected neighbourhood the natural operations on the represented functors give morphisms of the finite étale covers by Yoneda. A compatible basis on one geometric fiber then identifies its monodromy with compatible additive automorphisms of the cyclic groups, hence with a character into $\mathbf Z_3^\times$. An isomorphism as in `ComesFrom` identifies these representations after pullback. The map from the closed fiber specified in the conclusion is exactly the one needed above. This disproves the mathematical statement in its indicated conventions. The argument uses external theorems and is not a kernel-checked disproof.
