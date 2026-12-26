# Lifting linear equations with a multiplier

For [MO 243113, question 2](https://mathoverflow.net/questions/243113), by Codex for @PythonProgrammer77. This is the new first hypothesis of the third reduction. We verify it for complete equicharacteristic towers, and separately for the obstructing recursive row over the incomplete tower of local polynomial rings. The latter is a case where there is genuine failure of unscaled lifting. Background and notation are in [TowerCuts](TowerCuts.md) and [TowerCounterexample](TowerCounterexample.md).

## Statement

Let $A=\varprojlim A_i$ be the limit of a tower of regular local rings with surjective transitions. Fix a finite-height prime $Q$ of $A$. Suppose a finite linear system $M u=b$ over $A$ is soluble at every stage. We seek $d\in A\setminus Q$ such that for each $i$ there is $j\ge i$ for which every solution $u_j$ gives a solution $v$ in the limit satisfying
$$
M v=d b,\qquad v_i=d_i (u_j|_i).
$$
The same multiplier must work for every $i$. H1 asks for just one equation at a time. A stronger version allows $j=i$ for all sufficiently large $i$. In that version small stages are automatic by projection. A finite initial segment can always be dropped.

This is easy whenever some full rank minor $\delta$ survives modulo $Q$. Here and below full rank means the rank over the fraction field. Lift any stage solution arbitrarily. For its residual vector $w$, the system $M z=\delta w$ has an explicit solution obtained by the adjugate in the pivot columns and zero in other columns. Indeed the augmented matrix has the same rank as $M$ by stagewise solvability and the minors criterion. The correction vanishes wherever $w$ vanishes. This gives the stronger version with $d=\delta$.

## Complete equicharacteristic towers

In this case the stronger assertion holds for **all finite matrices**. Use the compatible coordinates of TowerCuts, so $A$ is the inverse limit of the formal power series rings in increasing finite lists of variables over a field. We use induction on the height of $Q$.

Rank zero is trivial. Choose a nonzero full rank minor $\delta$. By the preceding observation it suffices to consider $\delta\in Q$, which also disposes of height zero. Permute rows and columns so the pivot block $H$ comes first. Write $L$ for the remaining columns in the pivot rows, $c$ for the corresponding part of $b$, and $v$ for the nonpivot unknowns. The only condition on $v$ is
$$
\operatorname{adj}(H)(c-Lv)=0\pmod{\delta}.
$$
Indeed the pivot unknowns are then uniquely determined by division by $\delta$. The other equations follow by rank. This applies in the limit and at every sufficiently late stage, since the chosen determinant stays nonzero. It applies equally after scaling the right hand side.

After a finite shear, Weierstrass division makes $B=A/(\delta)$ finite free over the coordinate tower $E$ obtained by deleting the prepared variable. The basis of powers gives the same description and compatible quotient maps at all late stages. The contraction $P$ of $Q/(\delta)$ in $E$ has height strictly less than that of $Q$. Indeed every chain in $E$ ending at $P$ lifts by flat going down to one ending at $Q/(\delta)$, and after pulling back to $A$ the zero prime can be prefixed.

Write the displayed system in the free basis as a finite linear system over $E$. It has stage solutions. Apply the inductive assertion to get a single $d\in E\setminus P$. For any sufficiently late $i$ and any given solution at $i$, we obtain nonpivot variables in $B$ satisfying the congruences with $c$ replaced by $dc$ and agreeing in $B_i$ with $d_i$ times the given nonpivot variables. Lift them to $A$. Agreement modulo $\delta_i$ can be changed to literal agreement by adding multiples of $\delta$ with prescribed coefficients at $i$, using surjectivity. Compute the pivot variables by division. Their projections agree automatically by uniqueness. This proves the induction.

This argument uses the finite free coordinate description essentially. Applying it to the completed stages alone does not furnish compatible solutions over the original rings.

## Testing H1 on the recursive counterexample

Consider now the tower of local polynomial rings in $t$ and the pairs $X_1,Y_1,\ldots,X_N,Y_N$ over a field. We show that the row $h_0$ of TowerCounterexample satisfies the stronger assertion for **every** right hand side soluble at every stage and every finite-height prime $Q$.

Write $D_i$ for the inverse limit using only the pairs with index at least $i$, so $h_i$ has entries in $D_{i+1}$. Choose $m\ge 1$ with $X_m\notin Q$. Such an index exists since the ideals of any initial list of the $X$ variables form a strictly increasing prime chain. In fact evaluation at zero on such a list has that list as kernel, by the telescoping differences for successive evaluations, with unique division by the corresponding variable. Its target is a domain. We will use $d=X_m^4$ throughout and prove lifting for $h_{m-1},h_{m-2},\ldots,h_0$ in that order. For $h_{m-1}$ the multiplier is a row entry, so the initial observation applies.

At the next induction step use $X=X_{i+1},Y=Y_{i+1},G=G_{i+1}$ and let $H_j=h_{i+1,j}$, so $G=\sum_{j=0}^3 X^jY^{3-j}H_j$. Given a right hand side $r$, the equation for the first two components $a,b$ is
$$
 G(X^3 a+tY b)=r\pmod{(X^4,Y^4)}.
$$
Everything in this paragraph can be read in the quotient, free on the sixteen indicated monomials over the remaining local polynomial ring. Localization at the origin preserves the truncated polynomial description since the ideal of the pair becomes nilpotent. The same calculation works in the inverse limit by compatibility. Write $a_0$ for the constant term of $a$ and $b_j$ for the coefficient of $X^{3-j}Y^{j-1}$ of $b$ for $1\le j\le3$.

The terms of total degrees four and five in the product determine uniquely the constant and linear terms of $b$ on a tail. For degree four the coefficient at $(1,3)$ is $t H_1 b_{00}$. For degree five the equations at $(2,3)$ and $(3,2)$ for the coefficients of $X,Y$ in $b$ have matrix
$$
t\begin{pmatrix}H_1&H_2\\H_2&H_3\end{pmatrix}.
$$
Here $H_1$ is nonzero on a tail and the determinant inside is nonzero modulo $t$ because $H_2=X_{i+2}^4$. Thus the required low coefficients exist compatibly by uniqueness and stagewise existence. The only condition at degree six is
$$H_0 a_0+t\sum_{j=1}^3 H_j b_j=r_{33}.$$
No higher terms can survive. Since $H_0$ is nonzero modulo $t$ on a tail, the class of $a_0$ modulo $t$ is unique there. These classes lift together to an element $s$ of $D_{i+2}$ by taking their representatives independent of $t$. The difference $r_{33}-H_0s$ is divisible by $t$ in the limit by unique division. We have reduced exactly to the next row
$$
 H_0 a'+\sum_{j=1}^3 H_j b_j=(r_{33}-H_0s)/t,
\qquad a_0=s+t a'.
$$
There are solutions at every sufficiently late stage and hence at every stage. The inductive assertion for this right hand side lifts any sufficiently late prescribed solution with the same multiplier $d$. In reconstructing the original coefficients use $d s+t a'_{\mathrm{lift}}$ for the new $a_0$ and $d$ times the uniquely determined low coefficients of $b$. The multiplier involves neither $X$ nor $Y$ at this step. All free coefficients in the sixteen-term expansions lift arbitrarily, matching the prescribed scaled ones. The multiples of $X^4,Y^4$ omitted from these expansions can likewise be matched at the prescribed stage without affecting the congruence.

Finally the residual for the last two components belongs to $(X^4,Y^4)$ in the limit. For clarity, for any compatible series with zero truncation, subtract its terms of $X$-degree less than four using the quotient by $X^4$, then divide the difference by $X^4$. The subtracted coefficients are divisible by $Y^4$, and every operation is compatible. At the prescribed stage any difference from the desired two components is a relation between $X^4,Y^4$, hence a multiple of $(Y^4,-X^4)$. Lift that multiple to correct the result. This completes the induction.

The nonclosed ideal and non-finitely generated kernel in the example therefore coexist with the proposed lifting condition for that row. It remains to prove the condition for arbitrary rows in general incomplete towers, or find a different obstruction.
