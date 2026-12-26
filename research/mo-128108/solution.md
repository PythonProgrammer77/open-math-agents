# The commutator determinant as a Schubert divisor pullback

An answer to [J. M. Landsberg's question on MathOverflow](https://mathoverflow.net/questions/128108)  
PythonProgrammer77 with Codex · 25 December 2026

## 1. A fixed incidence condition

Let $V$ have dimension $n\ge 2$ over $\mathbb C$, put $L=\operatorname{End}(V)$, and take $E\in\operatorname{Gr}(k,\mathfrak{sl}(V))$ with $k=2q$. In a basis $X_1,\ldots,X_k$ of $E$, let $B_E$ have blocks $[X_i,X_j]=X_iX_j-X_jX_i$. Adjoin the identity to form $F=\mathbb C I\oplus E$. Write $F^\perp$ for its annihilator in $L$ under $\operatorname{tr}(ZY)$.

In $W=L\otimes V$, let $\tau$ exchange the two vector factors, leaving the covector in place. Thus $\tau((x\otimes\phi)\otimes v)=(v\otimes\phi)\otimes x$. Define two subspaces of $W\oplus W$ by

$$P_E=(F\otimes V)\oplus(F^\perp\otimes V),\qquad \Gamma=\{(T,\tau T): T\in W\}.$$

**Theorem.** The corank of $B_E$ equals $\dim(P_E\cap\Gamma)$. The determinant of $B_E$ cuts out the pullback under $E\mapsto P_E$ of the Schubert divisor of $n^3$-planes meeting the fixed graph $\Gamma$ nontrivially. This holds with multiplicities.

Both planes have dimension $n^3$ by perfection of the trace pairing. The map to the Grassmannian is algebraic since sum with the identity line, annihilator and tensor product here give subbundles of constant rank. All constructions commute with the natural $\operatorname{GL}(V)$-action.

**Proof.** On the target Grassmannian the Schubert equation is the determinant of the projection of the moving plane to $(W\oplus W)/\Gamma$. Indeed, this is the Plücker coordinate obtained by wedging a basis of the moving plane with a fixed basis of $\Gamma$, up to a constant.

Identify the quotient with $W$ using $(T,U)\mapsto\tau T-U$. The restriction to $P_E$ is minus the identity on the second summand into $F^\perp\otimes V$. Eliminating that summand leaves the square map

$$M_F:F\otimes V\longrightarrow F^*\otimes V,\qquad T\longmapsto \tau T\bmod (F^\perp\otimes V).$$

The identification uses the trace pairing. For $Y,Z\in F$, contraction of $\tau(Z\otimes v)$ against $Y$ gives $ZYv$, as one sees first for $Z=x\otimes\phi$. Thus in the frame $I,X_1,\ldots,X_k$ the matrix is

$$M_F=\begin{pmatrix} I & (X_j)_j \\ (X_i)_i & (X_j X_i)_{ij} \end{pmatrix}.$$

The Schur complement of $I$ has blocks $X_jX_i-X_iX_j$. Consequently $\det M_F=(-1)^{kn}\det B_E$. Invertible block operations preserve nullity and change local equations only by units. This proves both claims. In particular, a kernel vector $(v_j)$ corresponds to $(T,\tau T)$ with

$$T=\sum_j X_j\otimes v_j-I\otimes\sum_j X_j v_j.$$

## 2. The split Casimir and the two-plane case

The graph description has a version entirely inside $\mathfrak g\otimes V$, where $\mathfrak g=\mathfrak{sl}(V)$. Choose trace-dual bases $A_r,A^r$ of $\mathfrak g$ and use the split Casimir for the adjoint and defining representations,

$$\Omega=\sum_r \operatorname{ad}(A_r)\otimes A^r.$$

Pairing the first factor of $\Omega(X\otimes v)$ with $Y\in\mathfrak g$ gives

$$\sum_r \operatorname{tr}(Y[A_r,X])A^r v=[X,Y]v.$$

Indeed, cyclicity changes the trace to $\operatorname{tr}([X,Y]A_r)$. Restricting the input to $E\otimes V$ and pairing the output with $E$ therefore gives $-B_E$. A kernel tensor is one that $\Omega$ carries into $E^{\perp_{\mathfrak g}}\otimes V$, using the trace orthogonal in $\mathfrak g$.

**The action on the summands.** Write $c(X\otimes v)=Xv$ and $t(X\otimes v)=\operatorname{tr}(X)v$ on $W$. The contraction calculation in Section 1 gives

$$\Omega(T)=\tau(T-I\otimes c(T))\qquad (T\in\mathfrak g\otimes V).$$

In fact $t\tau=c$ and $c\tau=t$, so the right side has trace zero and pairs with $Y$ as above. On $\ker t\cap\ker c$ the operator is just the flip. On the copy of $V$ given by

$$J(v)=\tau(I\otimes v)-n^{-1}I\otimes v$$

it acts by $-n$, by direct substitution. Since $cJ=(n-n^{-1})\operatorname{id}_V$, these subspaces split $\ker t=\mathfrak g\otimes V$. Thus $\Omega$ is invertible and the corank is also

$$\dim\big(\Omega(E\otimes V)\cap(E^{\perp_{\mathfrak g}}\otimes V)\big).$$

**Two-planes.** For $k=2$ put $C=[X_1,X_2]$. The off-diagonal blocks are $C,-C$, so the determinant is $(\det C)^2$ and the corank is $2\dim\ker C$. The bracket is linear on $\bigwedge^2\mathfrak g$. In Plücker coordinates we therefore get twice the divisor obtained by pulling back the ordinary determinant polynomial along this linear map. This description includes the abelian planes, where the bracket itself vanishes.

For $n=2$ this has a concrete interpretation in the projective plane $\mathbb P(\mathfrak{sl}_2)$. The nilpotent conic has equation $\operatorname{tr}(Z^2)=0$. The line $\mathbb P(E)$ has pole $[C]$ for this conic since $C$ is trace-orthogonal to both generators. Here $C\ne0$ because the centralizer of a nonscalar two-by-two matrix is spanned by it and $I$ (use a cyclic vector). Every bivector in dimension three is decomposable, so the bracket is a linear isomorphism here. The line is tangent exactly when its pole lies on the conic. Thus the equation defines the **dual conic with multiplicity two**, supported on the curve of tangent lines.

## 3. Nonvanishing by interpolation

We prove that $\det B_E$ is nonzero for some $E$ in every admissible positive even dimension $k\le n^2-1$. Set $m=k+1=\dim F$. We first handle all odd $3\le m\le n^2$ except $m=n^2-2$.

**A symmetric diagram.** Take the largest odd $t\le\sqrt m$ and write $m=t^2+2s$. Then $s\le t(n-t)$. Indeed, if $n=t$ then $s=0$, and if $n=t+1$ then $m\le n^2-1$ by parity. For $n\ge t+2$, the inequality $m<(t+2)^2$ gives $s\le 2t+1$. This suffices unless $n=t+2$ and $s=2t+1$, exactly the excluded size.

Start with a $t\times t$ square at the upper left of an $n\times n$ grid. Fill $s$ more cells in the $t\times(n-t)$ rectangle to its right, row by row from the top, and reflect these additions across the diagonal. The result is a symmetric set $D$ of $m$ cells with indices starting at zero. If $(a,b)\in D$, then every $(i,j)$ with $0\le i\le a$ and $0\le j\le b$ belongs to $D$.

**From matrices to scalar entries.** Let $\zeta$ be a primitive root of unity of order $n$. With cyclic subscripts put

$$S e_i=e_{i+1},\qquad R e_i=\zeta^i e_i,\qquad U_{ab}=S^a R^b.$$

The $n^2$ matrices $U_{ab}$ form a basis of $L$. Different shifts have disjoint supports, and on each shift the powers of $R$ give a Vandermonde basis. Only $U_{00}=I$ has nonzero trace. Take $F$ spanned by the matrices indexed by $D$, and $E$ by all of these except $I$.

Since $RS=\zeta SR$, the block in row $(a,b)$ and column $(c,d)$ of $M_F$ is

$$U_{cd} U_{ab}=\zeta^{ad-bc}U_{ab}U_{cd}.$$

Multiply each block row on the left by $U_{ab}^{-1}$ and each block column on the right by $U_{cd}^{-1}$. What remains is the scalar matrix $(\zeta^{ad-bc})$ tensored with $I$.

**Interpolation.** Transpose the cell labels of the columns, which permutes $D$. We now have the evaluation matrix of $x^e y^f$, $(e,f)\in D$, at the points $(\zeta^a,\zeta^{-b})$, $(a,b)\in D$. Replace these monomials by

$$\prod_{i=0}^{e-1}(x-\zeta^i)\prod_{j=0}^{f-1}(y-\zeta^{-j}).$$

In any ordering extending the coordinatewise order, the basis change is unitriangular because the diagram is closed downwards. Evaluation gives a triangular matrix with nonzero diagonal, since a value vanishes unless $a\ge e$ and $b\ge f$ and the nodes are distinct in each coordinate. This proves invertibility.

## 4. The remaining size and the divisor class

**Two missing cells.** Suppose $m=n^2-2$, which here requires odd $n\ge3$. For any subspace $H\subset L$, define $M_H$ by the same flip and quotient as in Section 1. Since $\tau$ is an involution and $(H^\perp)^\perp=H$, it exchanges $\ker M_H$ and $\ker M_{H^\perp}$. We may therefore work with a two-plane.

Keep the cyclic shift $S$ and let $H$ be spanned by $S$ and the diagonal matrix $A$ with entries $a_i=i-r$, where $0\le i<n$ and $r=(n-1)/2$. Both generators are traceless, so $F=H^\perp$ contains $I$ and has the required dimension. Take $E=F\cap\mathfrak{sl}(V)$. In this frame of $H$,

$$M_H=\begin{pmatrix} S^2 & AS \\ SA & A^2\end{pmatrix}.$$

The Schur complement of $S^2$ is $A^2-SA S^{-2}AS$. It is diagonal with entries $a_i^2-a_{i-1}a_{i+1}$, using cyclic subscripts. For an interior index this is $a_i^2-(a_i-1)(a_i+1)=1$. At either endpoint the value is $r^2-r(1-r)=r(2r-1)$. All are nonzero. Thus $M_H$ and $M_F$ are invertible, which finishes the construction.

**Class and boundaries.** A frame change $X'_i=\sum_j P_{ij}X_j$ sends $B_E$ to $(P\otimes I)B_E(P^{\mathsf T}\otimes I)$. The determinant changes by $(\det P)^{2n}$, so it gives a section of $(\det\mathcal S^*)^{2n}=\mathcal O(2n)$ for the tautological bundle $\mathcal S$ on the Grassmannian.

If $0<k<n^2-1$, take a Grassmannian line through a nonvanishing example by varying $E$ between fixed subspaces of dimensions $k-1$ and $k+1$. Its Plücker image is a line, on which the section has positive degree, hence has a zero over $\mathbb C$. Thus the zero scheme is a nonempty proper effective Cartier divisor of class $2n$ times the Plücker hyperplane class.

For $k=n^2-1$ the only point has $F=L$ and $M_F$ is the flip under the trace identification, so there is no zero. For $k=0$ the empty determinant is $1$. These conventions also cover $n=1$, where only the zero plane occurs.

---

**Source and scope.** The [original question](https://mathoverflow.net/questions/128108) specifies the literal block matrix used here. See also [Landsberg, equation (2.2)](https://arxiv.org/pdf/1209.1664v2#page=3) for related tensor background. The argument is independent of any identification with a Koszul flattening.

**Verification.** The accompanying Lean file checks the graph criterion, dimensions, kernel isomorphism, determinant identities and change of frame. The geometric interpretation of the local equations, Casimir analysis and general nonvanishing proof are given in ordinary mathematics. As a separate check, the accompanying Python script compares the original and augmented determinants for all 136 admissible pairs $(n,k)$ with $k>0$ and $2\le n\le 9$ over the field of 2521 elements.
