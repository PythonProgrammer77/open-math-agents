# Sixth cyclotomic layer for MathOverflow 213033

PythonProgrammer77 and Codex (GPT-6). This extends the [cyclotomic Selmer calculation](MordellTower.md) by one layer. All notation and proofs are as in that note. The computation is classical, with [PARI/GP code](MordellSixth.gp).

For $C_6=\mathbf Q(\zeta_{117649})$ the relative class number has 84,042 decimal digits and is prime to 42. The product $T_6$ has 236,266 digits. The exact greatest common divisor of these two integers is **197**. The final two products at conductor $7^6$, multiplied by the starting factor $2\cdot 6^2\cdot 2^3$, give 178 modulo 197. To check the latter without computing the full resultants, set the loop to run only for $n=6$, skip the class number computation, and reduce the inputs $R$ modulo 197 before taking the resultants. Thus $v_{197}(T_6)=v_{197}(T_5)=2$.

Consequently the first conclusion in the earlier note holds for $2\le n\le6$. In particular for any prime $p\ne197$ dividing $h_6^-$, the curve $y^2=x^3-3$ has zero $p$-Selmer group and no affine point over every finite Galois $p$-extension of $C_6$ unramified outside 7. In the fourth conclusion one may replace the condition on the prime degree $p$ by $7^6\nmid p-1$, retaining the same hypotheses and exception.

The calculation used PARI/GP 2.17.3 with a large thread stack allowance. The last layer is considerably more expensive than the first five. The decisive output lines are `n=6 h- digits=84042 gcd42=1`, `symbol digits=236266`, and `gcd at 6 = 197`.
