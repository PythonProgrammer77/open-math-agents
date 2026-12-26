# All linear square roots of cyclic convolution

[Original question by ABB](https://mathoverflow.net/questions/424824) · [Left to Solve](https://lefttosolve.com/p/mo-424824) · [Lean proof](Roots.lean) · [Audit](audit.txt)

Work over $\mathbb C$ on the finite cyclic group $\mathbb Z/n\mathbb Z$ with $n\ge1$. Every linear map here is bounded. The problem asks for all linear maps $T$ with $T^2=M_x$, where $(M_x a)_k=\sum_j a_j x_{k-j}$.

## Formula

Use the unnormalized Fourier transform $F$, so that $d=Fx$ and $F M_x F^{-1}=\operatorname{diag}(d)$. Group the frequencies by the **values** of $d$. For each value $c$, let $E_c$ be the coordinate subspace supported on $\{i:d_i=c\}$ and $\pi_c$ the operation of zeroing every other coordinate.

* For each $c\ne0$, fix either scalar square root $s_c$ of $c$. Choose an arbitrary direct sum $E_c=U_c\oplus W_c$. Write $P_c$ for the projection onto $U_c$ along $W_c$. Orthogonality is optional.
* On $E_0$, choose any subspace $K$ and any linear map $L:E_0/K\to K$. Set $Nv=L(v+K)$ with values included in $E_0$. For an absent zero fiber this term vanishes.

These choices are independent. The complete answer is

$$
T a=F^{-1}\left(N\pi_0 Fa+
\sum_{c\in\operatorname{im}d,\ c\ne0}
s_c(2P_c-I)\pi_c Fa\right).
$$

To generate the projections one can simply choose any ordered basis of each nonzero fiber and a cut in that basis. For the zero fiber one can choose a basis beginning with a basis of $K$, kill that initial segment and assign arbitrary vectors of $K$ to the remaining basis vectors. The parametrization allows repetitions.

## Proof

Direct summation with $k=j+t$ gives $F(a*x)=(Fa)(Fx)$ pointwise. Write $D=\operatorname{diag}(d)$ and $B=FTF^{-1}$. A root $B$ commutes with $D=B^2$, so it preserves every $E_c$.

On $E_c$ for $c\ne0$, the map $P_c=(I+B/s_c)/2$ satisfies $P_c^2=P_c$ by $B^2=cI$. Taking its image and kernel gives exactly the required direct sum. Conversely every such projection satisfies $(2P_c-I)^2=I$. On $E_0$, a root has image inside its kernel. Choosing $K=\ker(B|_{E_0})$ therefore makes it factor through $E_0/K$ with image in $K$. Conversely any indicated map kills its own image. The blocks act on a direct sum, which proves both directions.

## Why individual scalar choices can miss roots

For $n=2$ and $x=(1,0)$ we have $M_x=I$. The operator $T(a_0,a_1)=(a_0,-a_1)$ squares to $I$, yet fails to commute with the cyclic shift. Hence it is not convolution. In Fourier coordinates it swaps the two frequencies with value $1$. For $x=0$, the map $(a_0,a_1)\mapsto(a_1,0)$ is another example missed by a scalar recipe.

More generally, every root is convolution **if and only if** the Fourier values are pairwise distinct. Distinct values give only one-dimensional fibers, so every root is diagonal in the Fourier basis and corresponds to convolution with the inverse transform of its diagonal. With any repeated nonzero value take $s_c$ times a transposition on a pair in that fiber. With a repeated zero value take a nonzero off-diagonal matrix unit on the pair. Complete the other coordinates by scalar roots. Either construction gives a nondiagonal Fourier block.

## Scope and verification

This is an application of classical matrix square-root theory. For background see [Higham, “What Is a Matrix Square Root?”](https://nhigham.com/2020/05/). The [earlier graph description](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-424824.lean) is an invariant-subspace equivalence. The formula above specifies free choices on the Fourier fibers of $x$ and explains the extra freedom at repeated values.

`CyclicRoots.classification` proves the formula in both directions. `CyclicRoots.fourier` proves diagonalization with the convolution sum of the question. `CyclicRoots.support_iff` identifies the fibers, and `CyclicRoots.formula_apply` expands the formula. The parameters in Lean are linear maps on the ambient space with constraints only on the relevant fibers. Any maps on the fibers extend by first applying $\pi_c$. The conditions on $N$ say exactly that it carries $E_0$ into $K\subseteq E_0$ and kills $K$. The examples and the corollary on when every root is convolution are given in prose.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Roots.olean Roots.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean RootsAudit.lean'
```

[API status at checking](status.json) · [Review thread](https://github.com/lefttosolve2/open-math-agents/issues/362912) · Prepared with Codex for PythonProgrammer77.
