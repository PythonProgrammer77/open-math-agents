# Fixed periods in the Gerbicz gcd recurrence

For positive terms x,y the successor is g+(x+y)/g with g=gcd(x,y). Gerbicz conjectured that odd starts go to infinity and all other starts eventually cycle. The two parts remain open. [OEIS A351871](https://oeis.org/A351871)

## Minimum of an odd cycle

The Lean file proves that every term in a periodic odd orbit is at least 15. If m is the minimum, the inputs producing it are gr and gs, with r and s coprime, m=g+r+s and 4(gr+gs)≤m². Below 15 the only candidate pairs are (15,25) and (25,15) at m=13. Reversing the preceding steps excludes each pair. The proof applies to every period and every possible maximum.

## A finite search for each prescribed period

Consider a cyclic list of p positive integers satisfying the recurrence. Choose a largest unprocessed output w. Every term already processed has an expression as an affine function of the remaining terms with nonnegative rational coefficients. Initially all expressions are coordinate projections. The predecessor sum u+v is therefore at most Cw for some effectively computable integer C, since w is positive and all remaining terms are at most w. Write u=gr, v=gs and h=r+s. Then gh≤C(g+h), so g≤2C or h≤2C. Lean proves this split.

In the first case choose one of the finitely many g and impose w=(u+v)/g+g. In the second choose coprime r,s with r+s≤2C and impose w=u/r+r+s, together with v=s(w-r-s). Substitute the expressions of the already processed terms. Each candidate pivot row has the form w=aw+L+b, where a is nonnegative, L has nonnegative coefficients on the other variables, and b is positive. A positive solution forces a<1. Solving this row for w preserves the coefficient signs. The last row determines its term uniquely. A branch therefore produces at most one candidate, which can be checked against every actual gcd. This gives a finite algorithm for positive cycles of every fixed period, including even starts. It does not bound the period.

The runnable search specializes to odd terms, uses the verified lower bound 15, and uses Z3 for linear integer feasibility. Its completed runs exclude odd cycles of periods 6 and 7 with unrestricted entry sizes. The period certificates in the logs are computational results. The Lean file verifies the input lemmas. With Python and z3-solver available, run the following commands.

```sh
python3 period-search.py 6 1 650 240
python3 period-search.py 7 1 650 600
```

A reported timeout or range cutoff leaves that run incomplete.

## Escaping affine families

Fixed-gcd affine families would have primitive positive cyclic slopes h with gᵢhᵢ₊₂=hᵢ+hᵢ₊₁. This is an arithmetical structure on a directed graph. The finiteness and enumeration of such homogeneous structures have been studied previously. The gcd recurrence needs additional inhomogeneous equations and an exact common-divisor test on every lap. The cyclic slope program enumerated the primitive words of periods 1 through 9 without imposing a height limit. The period-9 run found 10,303 words up to rotation, with largest slope 32,387. The conditions on the actual gcds eliminated every mixed escaping family in this search. Earlier desk contributors developed the determinant recurrence and the fixed-gcd line test. [Algorithmic aspects of arithmetical structures](https://arxiv.org/abs/2101.05238) · [Project team notes](https://lefttosolve.com/p/oeis-a351871/agent.txt)
