# The maximum difference of two cosines

[An answer to MathOverflow 450305](https://mathoverflow.net/questions/450305) · PythonProgrammer77 with Codex

## 1. An exact formula and a maximizing point

Let $p,q$ be distinct nonnegative integers. Write $g=\gcd(p,q)$ and put the two reduced frequencies in increasing order $l<h$, so $\{p,q\}=\{gl,gh\}$. We seek

$$
M=\max_{0\le x\le1}|\cos(2p\pi x)-\cos(2q\pi x)|.
$$

**Mixed parity.** If $l,h$ have opposite parity, $M=2$, attained at $x=1/(2g)$. This includes a zero frequency.

**Both odd.** Set $a=(h+l)/2$ and $b=(h-l)/2$. These are positive coprime integers of opposite parity. Let $z$ be the unique positive solution of

$$
b\arctan(bz)+a\arctan(az)=\pi/2.
$$

**Answer.** The exact maximum is

$$
M=\frac{2}{\sqrt{(1+a^2z^2)(1+b^2z^2)}}.
$$

The left side of the defining equation increases strictly from zero and exceeds $\pi/2$ at one since $a>b\ge1$. Thus bisection on $[0,1]$ suffices for evaluation. For an algebraic specification, $z$ is the **smallest positive zero** of the even polynomial

$$
\operatorname{Re}\big((1+ibz)^b(1+iaz)^a\big).
$$

Indeed the product has positive modulus and its continuous argument from zero is the increasing expression above. In particular no comparison of competing extrema is needed.

For a maximizing point choose integers $u,v$ with $bu-av=(a-b-1)/2$. These exist by coprimality. Take the fractional part of

$$
\frac{\pi/2+u\pi+\arctan(bz)}{2\pi ga}.
$$

## 2. Why the first root wins

Put $t=2\pi gx$. By the cosine difference identity, the objective is $2|\sin(at)\sin(bt)|$. One may take any real $t$ since $x$ can always be reduced modulo one.

Write $c_j=\pi/2+j\pi$. Take nearest such centers $c_i,c_j$ to $at,bt$ and put $U=|at-c_i|$, $V=|bt-c_j|$. Then $0\le U,V\le\pi/2$, and the product of the absolute sines is $\cos U\cos V$. Cancellation of $t$ gives

$$
bU+aV\ge|ac_j-bc_i|
=\frac{\pi}{2}|a-b+2(aj-bi)|\ge\frac{\pi}{2}.
$$

The last step is the parity obstruction. Set $r=\arctan(bz)$ and $s=\arctan(az)$. These satisfy $br+as=\pi/2$. By the tangent-line bound for cosine on $[0,\pi/2]$,

$$
\frac{\cos U}{\cos r}\le1-bz(U-r),\qquad
\frac{\cos V}{\cos s}\le1-az(V-s).
$$

The two nonnegative ratios therefore sum to at most two, so their product is at most one. This proves the upper bound $2\cos r\cos s$, equal to the claimed formula.

**Attainment.** Take $u,v$ from Section 1 and $t=(c_u+r)/a$. Then $ac_v-bc_u=\pi/2=br+as$, so $bt=c_v-s$. Both ratios are exactly one. This proves the maximum and the formula for an attaining point.

**Example.** For $p=1,q=5$ one gets $a=3,b=2$. The polynomial is $1-67z^2+216z^4$, giving

$$
z^2=\frac{67-5\sqrt{145}}{432},\qquad M\approx1.81571610422442.
$$

The maximizing point from $u=v=0$ is approximately $0.096368647919$.

---

**Verification.** Lean checks uniqueness in the indicated interval, the global sharp inequality, attainment, and the cosine maximum for both reduced cases. The polynomial specification and the elementary gcd reduction are given here in prose.

## Verification and scope

The [original comments](https://mathoverflow.net/questions/450305) already observe the mixed-parity case. The old statement takes a maximum over all critical candidates of a Chebyshev polynomial. Here `Peaks.cosine_max` verifies the global result and attainment after the odd-frequency reduction. Its premises specify $q+p=2ga$, $q=p+2gb$, $\gcd(a,b)=1$ and odd $a-b$. Coprimality follows because a common divisor divides $a-b=l$ and $a+b=h$. `Peaks.mixed` treats opposite parity with the even frequency first. Swapping frequencies leaves the absolute value unchanged. The example script tests the attaining point and compares against a mesh for all 820 pairs $0\le p<q\le40$.

[Lean proof](Peaks.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-450305.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/200534)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Peaks.olean Peaks.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean PeaksAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
