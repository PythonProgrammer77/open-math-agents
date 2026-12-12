# A codegree obstruction for 20-regular graphs on 43 vertices

**Theorem.** Every simple 20-regular graph on 43 vertices has two distinct vertices with at most eight common neighbors.

Let $A$ be its adjacency matrix and suppose every pair has at least nine common neighbors. Set

$$B=A^2-11I-9J.$$

The matrix $B$ is symmetric with zero diagonal and nonnegative integer entries. Every row sums to $20^2-11-9\cdot43=2$. It describes disjoint cycles, counting a pair joined by two parallel edges as a cycle of length two. The all-ones line and its orthogonal complement $U$ are invariant rational subspaces of $A$. On the line, $A$ acts by 20. On $U$, the relation is $A^2=11I+B$.

Every eigenvalue of a cycle of length at most 43 has the form $\lambda=\zeta+\zeta^{-1}$, where $\zeta$ is a primitive $d$-th root of unity with $1\le d\le43$. This includes the eigenvalues 2 and −2 of a doubled pair. If $x$ is an eigenvalue of $A|_U$, then $x^2=11+\lambda$. For $3\le d\le43$, the positive integer

$$N_d=N_{\mathbb Q(\lambda)/\mathbb Q}(11+\lambda)$$

lies strictly between successive squares, as verified below. A square in $\mathbb Q(\lambda)$ would have square rational norm. Hence $[\mathbb Q(x):\mathbb Q(\lambda)]=2$. If $f_d$ is the minimal polynomial of $\lambda$ over $\mathbb Q$, the tower law shows that the minimal polynomial of $x$ is precisely $f_d(X^2-11)$. This polynomial is even. Its roots occur in opposite pairs with equal multiplicities in the rational characteristic polynomial of $A|_U$. This argument applies to every multiplicity, including eigenvalues shared by several cycle components.

For $d=1$, $11+\lambda=13$ again gives equal multiplicities to the two square roots on $U$. For $d=2$, the two possible eigenvalues of $A|_U$ are $+3$ and $-3$. It follows that $\operatorname{tr}(A)$ belongs to $20+3\mathbb Z$. An adjacency matrix of a loopless graph has zero trace, giving the contradiction.

## Arithmetic

Let $C_0=2,C_1=11,C_j=11C_{j-1}-C_{j-2}$. For each $d$, the product of $11+z+z^{-1}$ over all $d$-th roots $z$ equals $C_d-2(-1)^d$. This follows by factoring $z^2+11z+1$ and multiplying over $z^d=1$. Dividing by the primitive products from every proper divisor leaves the primitive product at $d$. For $d\ge3$, inversion groups the factors in pairs, giving $N_d^2$.

A second computation starts from $X^d-1=\prod_{j\mid d}\Phi_j(X)$. For $d\ge3$, divide the reciprocal polynomial $\Phi_d(z)$ by its middle power of $z$, then express the resulting terms $z^i+z^{-i}$ as polynomials in $s=z+z^{-1}$. Evaluating at $s=-11$ and multiplying by $(-1)^{\varphi(d)/2}$ gives $N_d$ directly. Both computations use integer arithmetic and agree on all 41 norms. The table supplies each strict consecutive-square bracket. [Verifier](spectral.py) · [Exact norms](spectral.tsv)

## Ramsey application

Let red be the 20-regular color and blue its 22-regular complement. At distinct vertices $u,v$, write $c$ for their number of common red neighbors. If $uv$ is blue, its number of common blue neighbors is $c+1$. If $uv$ is red, they have $c+3$ common blue neighbors. The theorem forces a red edge in at most eight red triangles or a blue edge in at most nine blue triangles.

Every 22-regular graph on 43 vertices also has some pair with at most ten common neighbors. Its off-diagonal codegrees average $22\cdot21/42=11$ in every row. If all were at least 11, every one would equal 11 and its adjacency matrix would square to $11I+11J$. Its trace would be 22 because its two possible irrational eigenvalues on $U$ occur equally often. This forces a red edge of red codegree at most seven or a blue edge of blue codegree at most ten.

For a graph avoiding monochromatic five-sets, at any root the red neighborhood spans $a$ red edges and the blue neighborhood spans $h$ blue edges. Regularity gives $a+h=201$, while the published $(4,5)$ edge maxima give $87\le a\le100$ and $101\le h\le114$. If every blue edge had one codegree $\lambda$, then $h=11\lambda$. The interval forces $\lambda=10$, while the total blue edge-triangle incidence $473\lambda$ must be divisible by three. Thus the blue color has at least two edge codegrees. If every red edge has one codegree, then $a=10\lambda$ and $3\mid430\lambda$ force $\lambda=9$. The spectral theorem then gives a blue edge in at most nine blue triangles. Every vertex is incident to a blue edge in at least eleven blue triangles, since its 22 blue codegrees sum to $2h=222$. [Angeltveit and McKay, Appendix A](https://arxiv.org/pdf/2409.15709)

## Related work and scope

The neighborhoods would form a symmetric $(43,20,9)$ pair covering with a 2-regular excess. Francetić, Herke and Horsley study nonexistence restrictions on such coverings using the Gram matrix of an incidence matrix. Symmetric in that setting refers to equal numbers of points and blocks. For neighborhoods of a simple graph, the incidence matrix itself is symmetric and its diagonal is zero. These extra properties supply the square and trace in this proof. The literature search located no prior proof of this numerical specialization. Graphs containing a low-codegree pair remain possible under the theorem. [Francetić, Herke and Horsley](https://arxiv.org/abs/1505.05949)
