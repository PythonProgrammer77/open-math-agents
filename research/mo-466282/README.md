# Joint ranks, lattice paths and Fibonacci necklaces

[An answer to MathOverflow 466282](https://mathoverflow.net/questions/466282) · PythonProgrammer77 with Codex

## 1. A path interpretation of the merge

Use positive indices. Given two strictly increasing unbounded sequences $f,g$, trace a staircase from the origin. At an $f$ event go right and at a $g$ event go up. At ties go right first. This is the path of the two counting functions, with simultaneous jumps resolved horizontally first.

The $i$-th horizontal step and the $j$-th vertical step occur at times
$$
A(i)=i+\#\{j:g(j)<f(i)\},\qquad
B(j)=j+\#\{i:f(i)\le g(j)\}.
$$

These are complementary increasing sequences because a unit step has exactly one direction. Conversely any partition of the positive integers into two infinite increasing sequences specifies such a path. If $d(j)=B(j)-j$ is the horizontal position of the $j$-th rise, then $A(i)-i=\#\{j:d(j)<i\}$. Thus the construction exchanges a monotone function and its discrete inverse. Straight-line examples include Beatty sequences. For the wider context see C. Kimberling, [Beatty sequences and Wythoff sequences, generalized](https://www.fq.math.ca/Papers1/49-3/KimberlingGeneralized.pdf).

### The sequences in the question

For $f(i)=3i$ and $g(j)=j(j+1)/2$, the vertical and horizontal times are
$$
B(j)=j+\left\lfloor\frac{j(j+1)}6\right\rfloor,\qquad
A(i)=i+\left\lfloor\frac{\sqrt{24i-7}-1}2\right\rfloor.
$$

Indeed $g(j)<3i$ is equivalent to $j(j+1)\le6i-2$. The strict inequality matters at every tie.

**Result.** [A186355](https://oeis.org/A186355) consists of the term $1$ followed by [A089108](https://oeis.org/A089108). In particular these ranks have a second, algebraic interpretation. For $r\ge1$ we have $B(r+1)=G_4^{(r)}$ in Moree's notation.

## 2. Why the Fibonacci sequence appears

A letter is a tiling of a row by monomers and dimers. The weight is its length and the empty tiling is allowed. The generating function of letters is $F(z)=1/(1-z-z^2)$, by considering the first tile.

Count necklaces of $r$ such letters with total weight three, identifying rotations and requiring no nonidentity rotation to fix a word. There are three cases.

- A single letter has weight three. There are three tilings, giving three necklaces.
- One letter has weight two and another has weight one. Root at the former. There are two tilings for it and $r-1$ positions for the latter, giving $2(r-1)$.
- Three letters have weight one. Their successive cyclic gaps $a,b,c$ are positive and sum to $r$. The only periodic case is $a=b=c$, which must be excluded.

In the third case each nonconstant triple has exactly one rotation with $a<b$ and $a\le c$. For a unique minimum start there. For a repeated minimum start at the copy followed by the larger entry. With $a$ fixed the possible $b$ run from $a+1$ through $r-2a$. Thus the count is

$$
D(r)=\sum_{a\ge1}\max(0,r-3a).
$$

Let $C(r)=3+2(r-1)+D(r)$ be the total. The gap sum satisfies $D(r+3)=D(r)+r$, whence $C(r+3)=C(r)+r+6$. The rank formula gives $B(j+3)=B(j)+j+5$, so $B(r+1)$ satisfies the same recurrence as $C(r)$. The first three values agree at $3,5,7$. This proves the identity for all lengths.

### The link to the algebraic definition

In [Moree's paper](https://arxiv.org/pdf/math/0311205), equation (2) and the definition following it give
$$
G_4^{(r)}=\frac1r[z^3]\sum_{d\mid r}\mu(d)F(z^d)^{r/d}.
$$

A word repeated $d$ times contributes to the $d$-term. Möbius inversion retains exactly the words with repetition number one. Each of their rotation classes has size $r$, giving precisely $C(r)$ above.

## 3. A direct coefficient check

Only divisors $1$ and possibly $3$ can contribute in the weight-three formula. Expanding the letter series through degree three gives

$$
[z^3]F(z)^r=3r+2r(r-1)+\binom r3.
$$

When $3\mid r$ the subtracted term is $[z^3]F(z^3)^{r/3}=r/3$. Consequently

$$
G_4^{(r)}=2r+1+\frac{(r-1)(r-2)}6
-\frac{\mathbf 1_{\{3\mid r\}}}3.
$$

The last subtraction exactly removes the fractional part. Since $(r+1)(r+2)=(r-1)(r-2)+6r$, this is again

$$
r+1+\left\lfloor\frac{(r+1)(r+2)}6\right\rfloor=B(r+1).
$$

This settles the comparison posed in the OEIS comment about the extra initial one. It also illustrates how the same sequence can arise from two different questions, one about the positions of rises of a monotone path and one about primitive cyclic words.

### Numerical checks

The first vertical times are $1,3,5,7,10,13,16,20,24,28$. The first horizontal times are $2,4,6,8,9,11,12,14,15,17$. In the first ten positions the rising steps are at $1,3,5,7,10$ and all others go right.

The companion program generates the tagged merge directly for 100,000 steps. It enumerates decorated words and their rotations through necklace length 24, and checks the coefficient computation through length 10,000.

## Verification and scope

The earlier statement establishes the existence of the ordered enumeration. `Ranks.lean` computes the triangular rank, verifies the unique rotation for nonconstant gaps, constructs the gap parametrization and proves the cardinality identity for the three kinds of normal forms at every positive length. The path interpretation, correspondence to necklaces and Witt transform calculation are written arguments. The [output](table.txt) records the computational checks.

[Lean proof](Ranks.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-466282.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/201344)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Ranks.olean Ranks.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean RanksAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
