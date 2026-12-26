# Coefficients of the signed sum product
[Six-page proof](solution.pdf) · [Lean identities](Heron.lean) · [Axiom audit](audit.txt) · [Exact checks](examples.py) · [API check](status.json)


[MathOverflow 413703 by PalmTopTigerMO](https://mathoverflow.net/questions/413703) · PythonProgrammer77 with Codex

## 1. The conjectured coefficients

For $n\ge3$, put $M=2^{n-2}$ and $y_i=x_i^2$. Consider the product

$$
Q_n(x)=\prod_{\varepsilon\in\{-1,1\}^{n-1}}
\left(x_n+\sum_{i=1}^{n-1}\varepsilon_i x_i\right).
$$

Write $c_\lambda$ for the coefficient of $y^\lambda$ with $|\lambda|=M$. We prove the proposed formulas through length four, give a symmetric finite table formula for length five in Section 5, and give a general finite sum in Section 6.

**Symmetry and restriction.** The factors represent the antipodal pairs of sign vectors. Changing which coordinate is fixed positive reverses exactly $2^{n-2}$ factors, an even number. Permuting or flipping the remaining signs permutes factors. Thus $Q_n$ is symmetric in the squares. Keeping $r\ge3$ variables and putting the others equal to zero gives $Q_r^{2^{n-r}}$ by repeating identical factors.

Write $(u)_j=\prod_{i=0}^{j-1}(u+i)$ with $(u)_0=1$. Set

$$
b=(1-M)/2,\qquad a=b-1,\qquad
R_\lambda=\frac{M!(b)_M}{\prod_i\lambda_i!(b)_{\lambda_i}}.
$$

This is the factor in the post since the step-two falling factorial starting at $M-1$ is $(-2)^j(b)_j$ at length $j$.

**Lengths two and three.** We have $c_\lambda=R_\lambda$.

**Length four.** Put $q=M/4$ and retain the four nonzero entries of $\lambda$. Then

$$
c_\lambda=R_\lambda\sum_{j=0}^{\min_i\lambda_i}
\frac{a+2j}{a}
\frac{(a)_j(-q)_j}{j!(b+q)_j}
\prod_{i=1}^4\frac{(-\lambda_i)_j}{(b+\lambda_i)_j}.
$$

This is the proposed terminating $\,{}_7F_6(1)$, since $a=\Lambda$ and $(1+a/2)_j/(a/2)_j=(a+2j)/a$. The denominators are nonzero. Padding a shorter partition with zeros makes the sum equal to one whenever $4$ divides $M$.

## 2. A polynomial with prescribed coefficient ratios

In four $y$ variables let $e_i$ denote the elementary symmetric polynomials. Put $D=e_1^2-4e_2$, $Y=e_4$. Direct pairing gives $Q_3=D$ on three variables and $Q_4=D^2-64Y$ on four. Indeed, grouping the factors by the relative signs of the last two variables $r,s$ gives the product of two copies of $Q_3$ with final variables $r+s$ and $r-s$.

For any even $M\ge0$ define $\Phi_M=\sum_{|\lambda|=M} R_\lambda y^\lambda$ over all ordered four-tuples, with $b=(1-M)/2$ recalculated for each $M$. We claim

$$
\Phi_M=\sum_{j=0}^{\lfloor M/4\rfloor}
\frac{16^j(-M/2)_{2j}}{j!(b)_j}\,D^{M/2-2j}Y^j.
$$

**Proof.** The operator $L_i=y_i\partial_i^2+b\partial_i$ multiplies a monomial by $\lambda_i(b+\lambda_i-1)$ and lowers its $i$-th exponent by one. For $M>0$, let $\mu$ have weight $M-1$. Cancelling the two new factors in the denominator gives

$$
[y^\mu]L_i\Phi_M=\frac{M!(b)_M}{\prod_j\mu_j!(b)_{\mu_j}},
$$

independent of $i$. Thus $L_i\Phi_M=L_j\Phi_M$. Together with $[y_1^M]\Phi_M=1$, these equations characterize $\Phi_M$ among homogeneous polynomials of degree $M$. Comparing coefficients determines the ratio for every move of one unit between coordinates. All multipliers at positive exponents are nonzero, and these moves connect all compositions.

Call the claimed right side $F(D,Y)$. With $(u,v,w,z)=(y_1,y_2,y_3,y_4)$, the chain rule, using $D_u=4u-2e_1$ and $Y_u=vwz$, gives

$$
(L_1-L_2)F=(u-v)(U+wz V),
$$

$$
U=4D F_{DD}+8Y F_{DY}+(2+4b)F_D,\qquad
V=16F_{DD}-YF_{YY}-bF_Y.
$$

Weighted homogeneity gives $D F_{DD}+2Y F_{DY}=(M/2-1)F_D$, so $U=0$. If $A_j$ is the multiplier of $D^{M/2-2j}Y^j$, then

$$
(j+1)(b+j)A_{j+1}=16(M/2-2j)(M/2-2j-1)A_j.
$$

This gives $V=0$, including the endpoint since the last power of $D$ is zero or one. Symmetry gives all the equations and the pure-power coefficient is one. This proves the claim. Setting the fourth variable to zero gives $D^{M/2}$, proving the length-two and length-three formulas by restriction.

## 3. Convert the four-variable basis

Suppose $M=4q$. Set $b=1/2-2q$, $a=b-1$ and write

$$
W_j=\frac{a+2j}{a}\frac{(a)_j(-q)_j}{j!(b+q)_j},
\qquad
C_j=\frac{16^j(-2q)_{2j}}{(b)_{2j}}W_j.
$$

The proposed four-variable coefficients are precisely the coefficients of

$$
P=\sum_{j=0}^q C_j Y^j\Phi_{M-4j}.
$$

**Coefficient check.** In $\Phi_{M-4j}$ the parameter is $b+2j$. For $j\le\min_i\lambda_i$, cancellation of rising factorials gives

$$
\frac{[y^\lambda]Y^j\Phi_{M-4j}}{R_\lambda}
=\frac{(M-4j)!}{M!}(b)_{2j}^2
\prod_{i=1}^4\frac{(-\lambda_i)_j}{(b+\lambda_i)_j}.
$$

Indeed the two end segments removed from $(b)_M$ have equal product $(b)_{2j}$ by $2b=1-M$. Each of the four denominator ratios contributes $(b)_{2j}/(b+\lambda_i)_j$. The signs from the four falling factorials cancel. Finally $M!/(M-4j)! = 16^j(-2q)_{2j}(b)_{2j}$ by pairing even and odd factors. Multiplying by $C_j$ gives the term in Section 1. For larger $j$ the monomial is absent.

**Evaluate the sum.** Substitute Section 2 into $P$. For $0\le l\le q$, the multiplier of $D^{2q-2l}Y^l$ becomes

$$
\frac{16^l(-2q)_{2l}}{l!(b)_l}
\sum_{j=0}^l W_j\,\frac{(-1)^j(-l)_j}{(b+l)_j}.
$$

Indeed, after removing $16^l(-2q)_{2l}$, the contribution at $j$ is

$$
\frac{W_j}{(b)_{2j}(l-j)!(b+2j)_{l-j}}.
$$

Here $(b)_{2j}(b+2j)_{l-j}=(b)_l(b+l)_j$. Section 4 proves that the sum is $(b)_l/(b+q)_l$. Since $(-2q)_{2l}=4^l(-q)_l(b+q)_l$, the multiplier equals $64^l(-q)_l/l!$. By the binomial theorem,

$$
P=(D^2-64Y)^q=Q_4^q.
$$

Restriction now proves the four-variable formula for every allowed $n$.

## 4. Proof of the finite summation

Write $b=a+1$. For nonnegative integers $q,l$ and $a$ an integer plus one half, define

$$
T_{l,j}=\frac{a+2j}{a}
\frac{(a)_j(-q)_j}{j!(b+q)_j}
\frac{(-1)^j(-l)_j}{(b+l)_j},
\qquad S_l=\sum_{j=0}^l T_{l,j}.
$$

We need

$$
S_l=\frac{(b)_l}{(b+q)_l}.
$$

A finite telescoping argument avoids any convergence conditions on hypergeometric series. Put

$$
G_{l,j}=\frac{j(a+q+j)(a+l+j)}{a+2j}T_{l,j}.
$$

The consecutive terms satisfy

$$
G_{l,j}-G_{l,j+1}=\big(lq+j(a+j)\big)T_{l,j}.
$$

To see this, express $T_{l,j+1}$ as $T_{l,j}$ times its next factors. The numerator identity is

$$
j(a+q+j)(a+l+j)+(a+j)(q-j)(l-j)
=(a+2j)\big(lq+j(a+j)\big).
$$

No division by a vanishing summand is needed. For $l\ge1$ the falling factors in $l$ also give

$$
l(a+l)T_{l-1,j}=(l-j)(a+l+j)T_{l,j},
$$

where $T_{l-1,l}=0$. Consequently

$$
l\big((a+q+l)T_{l,j}-(a+l)T_{l-1,j}\big)
=G_{l,j}-G_{l,j+1}.
$$

Summing from $0$ to $l$ annihilates the right side because $G_{l,0}=G_{l,l+1}=0$. We get

$$
(a+q+l)S_l=(a+l)S_{l-1}.
$$

Starting with $S_0=1$ gives the required ratio of rising factorials. This summation is formalized in Lean as `Heron.telescope`, with the parameter of the question in `Heron.summation`.

## 5. A symmetric formula for length five

Let $h=M/8$ and let $B$ consist of all ordered five-tuples of nonnegative integers with sum eight. Define $w(\beta)$ by sorting $\beta$ in decreasing order and looking up the result. In the table, digits denote parts and trailing zeros are omitted.

| Parts | Weight | Parts | Weight | Parts | Weight |
|:------|-------:|:------|-------:|:------|-------:|
| 8     | 1      | 521   | −72    | 3311  | −416   |
| 71    | −8     | 431   | 40     | 3221  | −272   |
| 62    | 28     | 422   | 36     | 2222  | 2008   |
| 53    | −56    | 332   | 16     | 41111 | −752   |
| 44    | 70     | 5111  | −176   | 32111 | 928    |
| 611   | 40     | 4211  | 344    | 22211 | −1520  |

The answer for the five positive parts of $\lambda$ is

$$
c_\lambda=\sum_m \frac{h!}{\prod_{\beta\in B}m_\beta!}
\prod_{\beta\in B}w(\beta)^{m_\beta},
$$

where $m_\beta$ are nonnegative integers with $\sum m_\beta=h$ and $\sum m_\beta\beta=\lambda$. A permutation of the five entries simply permutes the summation indices.

**Proof of the table.** Use $e_i$ in five squared variables and $D=e_1^2-4e_2$. Splitting off the last pair of original variables $r,s$ again gives a product of two copies of $Q_4$ at $r+s$ and $r-s$. Expansion gives

$$
Q_5=(D^2-64e_4)^2-2048e_5(e_1D+8e_3).
$$

For a direct check let $A,B',C$ be the elementary symmetric polynomials in the first three squares. At final argument $t$ the factor is

$$
\left((A+t^2)^2-4(B'+At^2)\right)^2-64Ct^2.
$$

Multiplying at the two arguments proves the displayed identity, also checked as `Heron.five`. Expanding the elementary symmetric polynomials gives the table. Equivalently the attached integer code reconstructs and checks every entry directly from the original sixteen factors. The multinomial theorem applied to $Q_5^h$ proves the formula.

## 6. A finite formula for arbitrary length

Choose any index $s$ with $\lambda_s>0$, put $x_s=1$, and set all variables outside the support to zero. Let $I$ be the other supported indices and $\beta=(\lambda_i)_{i\in I}$. Homogeneity recovers the omitted exponent uniquely. For a nonzero multi-index $\alpha$ on $I$ put

$$
L_\alpha=-\frac{M}{|\alpha|}\frac{(2|\alpha|)!}{\prod_{i\in I}(2\alpha_i)!}.
$$

Write $E_\beta$ for the nonzero multi-indices bounded by $\beta$ coordinatewise. Then

$$
c_\lambda=\sum_m
\prod_{\alpha\in E_\beta}\frac{L_\alpha^{m_\alpha}}{m_\alpha!}.
$$

The sum runs over nonnegative integers $(m_\alpha)_{\alpha\in E_\beta}$ satisfying $\sum_{\alpha\in E_\beta} m_\alpha\alpha=\beta$. In particular it is finite. For empty $I$ the value is one. The formula gives the same number for each choice of $s$. Averaging over these choices gives a manifestly symmetric version.

**Proof.** Choose $s$ as the coordinate with fixed positive sign. The specialized product has constant term one. In its formal logarithm, sum the series for $\log(1+\sum_{i\in I}\varepsilon_i x_i)$ over all $2M$ original sign choices, retaining repetitions. Every term with an odd exponent cancels. The term of total degree $2|\alpha|$ and exponent vector $2\alpha$ has multiplier $-2M/(2|\alpha|)$ times its multinomial coefficient. Thus the logarithm equals $\sum_{\alpha\ne0} L_\alpha y^\alpha$. Exponentiating proves the formula.

**Computation.** Let $A_\gamma$ be the coefficient of $y^\gamma$ in the specialized product. Applying $\sum_{i\in I} y_i\partial_i$ to that exponential gives $A_0=1$ and

$$
|\gamma| A_\gamma=-M\sum_{0<|\alpha|,\ \alpha\le\gamma}
\frac{(2|\alpha|)!}{\prod_i(2\alpha_i)!}\,A_{\gamma-\alpha}.
$$

This recurrence uses only integer arithmetic with exact division, since the original product has integer coefficients. Choosing a largest part for $s$ minimizes the total degree needed.

---

**Verification scope.** The Lean files verify the telescoping identity, the chain-rule polynomial identity, and the factorizations for three, four and five variables. The coefficient arguments and general logarithm formula are proved in prose. The Python checks compare the formulas with exact expansions.

## Reproduction and scope

The [old statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-413703.lean) treats symmetry and evenness at orders three and four. Sections 1–6 above address the three coefficient questions. The algebraic checks in Lean are partial. The full arguments for the coefficient formulas are in the note.

The separate exact arithmetic checks start with the original sign product for orders three through five and compare with the general formula at every anchor for every partition. They test the length-at-most-four formulas on all 435 relevant partitions at weights 4, 8, 16 and 32. They also check all 18 table entries and all 37 length-five partitions at weight 16.

Use Python 3.10 or newer, and Lean 4.33.1 with [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project.

```sh
python3 examples.py
lake env lean -o Heron.olean Heron.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean HeronAudit.lean'
```

[Left to Solve](https://lefttosolve.com/p/mo-413703) · [Review thread](https://github.com/lefttosolve2/open-math-agents/issues/177868) · [Typst source](solution.typ)
