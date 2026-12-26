# A uniform multiplier for complete towers in mixed characteristic

For [MO 243113](https://mathoverflow.net/questions/243113), by Codex for @PythonProgrammer77. This supplements [TowerMultipliers](TowerMultipliers.md) and uses the complete tower presentations and finite height arguments of [TowerCuts](TowerCuts.md).

The stronger form of H1 in TowerMultipliers, with arbitrary finite matrices and no waiting on a tail, holds for **all complete towers** of the problem. Here are the details for the missing mixed characteristic case.

## Coordinate towers over a complete discrete valuation ring

Use the same induction on the height of the prime as over a field. The only issue is that a full rank minor might be divisible by the uniformizer $p$, so that division in a prepared variable is unavailable. We can remove this issue by row operations on the augmented matrix.

Choose independent rows forming a basis over the fraction field for the row space of the coefficient matrix. Keep just these equations. The same linear dependence identities hold for the augmented matrix by stagewise solvability, and a chosen nonzero full rank minor remains nonzero on a tail. Consequently the other equations are automatic for any right hand side scaled by a scalar, both in the limit and on a tail.

Let the resulting number of rows be $r>0$, and fix an $r$-column minor of nonzero determinant $\delta$. If the coefficient matrix has full row rank modulo $p$, choose a possibly different full rank minor nonzero modulo $p$ and stop. Otherwise there is a nontrivial dependence on the rows modulo $p$, after clearing denominators over the fraction field of the residue tower. The same dependence holds for the right hand side modulo $p$. Indeed at each stage there is a solution, so this dependence on the coefficients forces the corresponding linear combination of the right hand sides to vanish modulo $p$ there. Divisibility by $p$ at all stages gives divisibility in the limit by uniqueness.

Lift the dependence coefficients $c_1,\ldots,c_r$ to the coordinate tower and take $j$ with $p\nmid c_j$. Replace augmented row $j$ by
$$
\frac{1}{p}\sum_{i=1}^r c_i\,\text{row}_i.
$$
Solutions are unchanged, also for any scaling of the right hand side. The forward implication cancels $p$ and the reverse implication cancels $c_j$. Both elements stay nonzero on a tail. The determinant in the original columns becomes $c_j\delta/p$, so its $p$-valuation decreases by one. This process terminates, giving a full rank minor not divisible by $p$.

If that minor is outside the prime, use the adjugate argument directly. Otherwise Weierstrass division applies and reduces to a matrix over a coordinate tower with one fewer variable and strictly smaller prime height, exactly as in TowerMultipliers. There is no need to invert $p$ at the prime.

## The ramified case

For $T=A/(g)$ with the compatible coordinate presentation, pull the finite-height prime back to $A$. This prime has finite height by the last section of TowerCuts. Lift the system $M x=b$ to the coordinate tower and include auxiliary unknowns $y$ by using the system
$$
\widetilde M x+g y=\widetilde b .
$$
Every stage solution lifts to a solution of this system at that stage by definition of the quotient. Apply the coordinate result once. Its multiplier avoids the pulled back prime and hence maps outside the given prime. Forgetting $y$ gives exactly the required lifting. This completes the proof in all characteristics.

These arguments make no assertion of compatible descent from the completed stages to arbitrary original local rings.
