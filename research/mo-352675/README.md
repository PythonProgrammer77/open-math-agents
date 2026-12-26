# Counting self-avoiding walks in three rows

[An answer to MathOverflow 352675](https://mathoverflow.net/questions/352675) · PythonProgrammer77 with Codex

## 1. A recurrence of order five

Let $A_n$ count walks starting at $(0,0)$ in $\{0,\ldots,n\}\times\{0,1,2\}$, with unit horizontal or vertical steps and no vertex visited twice. Every endpoint is allowed. Include the zero-step walk. To exclude it, subtract one from each answer.

**Theorem.** The ordinary generating function is
$$
\sum_{n\ge0} A_n z^n=
\frac{3-2z^2}{(1-z)(1-2z-z^2)(1-3z-z^2)}.
$$

Equivalently, start with $3,18,79,309,1137$ at indices zero through four and use

$$
A_{n+5}=6A_{n+4}-9A_{n+3}-A_{n+2}+4A_{n+1}+A_n.
$$

The next terms are $4037,14014,47929,162268$. In particular the exponential growth factor per column is $(3+\sqrt{13})/2$, from the unique pole of smallest modulus.

### Representing a path

Attach an artificial leaf $S$ to the prescribed starting vertex and another leaf $T$ to the chosen endpoint. The zero-step walk then has two leaf edges at a single vertex. Viewed as an undirected graph the selected edges form one simple path from $S$ to $T$. Conversely each such path is oriented uniquely by the start.

Scan columns from left to right. At a cut, retain the half-edges going to the right, labeled by their rows $0,1,2$. Also retain $S$ and, once used, $T$. Every unfinished component is a path between two of these tags. Its two tags are paired. The geometry inside previous columns no longer matters for future decisions.

Start with pair $0S$, viewing the artificial start edge as an incoming half-edge. Accept only the single pair $ST$ after $n+1$ columns. Once this pair occurs, all remaining columns are empty.

## 2. The finite calculation

For each column choose a subset of its two vertical edges, a subset of the three outgoing half-edges and, if $T$ is still unused, either no endpoint or one of the three vertices for $T$. Join these to the incoming pairing, contracting old paths to single edges. Apply the following tests.

- Each current vertex has degree zero or two, counting artificial edges.
- Reject any cycle, including two parallel edges after contraction.
- Pair the ends of the surviving paths. Reject $ST$ together with any other pair, since a completed path cannot absorb that component.

These rules are exhaustive. Every path prescribes exactly one sequence of local choices. Conversely the degree rule and cycle rejection give disjoint paths, and acceptance forces just one. A component can leave a column and return to it later in the walk, so this also counts walks with leftward steps.

### The twelve states

In the order used by the code, write a vertical bar between pairs. The states are

$$
0S,\ ST,\ 0S|1T,\ 0S|2T,\ 1S,\ 1S|2T,\ 0S|12,
$$
$$
2S,\ 0T|1S,\ 0T|2S,\ 1T|2S,\ 01|2S.
$$

The local choices above give at most $4\cdot8\cdot4$ trials per state. The [full transition table](table.txt) lists each row, with $3,4$ denoting $S,T$. For instance $0S$ has three ways to finish immediately, one per endpoint row. Without placing $T$ it can continue from any one row, or from row zero with rows one and two paired. With $T$ placed but still separate the possibilities are $0S|1T$ twice, $0S|2T$ twice and $1S|2T$ once.

For a column budget $j$, let each state's value be the number of ways to complete it. At budget zero only $ST$ has value one. Thus the initial vector is supported at its second entry. Adding a column multiplies the completion vector by the transition matrix. The following reduction gives a small calculation independent of the desired strip length.

## 3. From twelve states to a scalar formula

The initial vector and all its iterates have the form

$$
(a,g,c,d,b,c,f,a,c,d,c,f)^\top.
$$

Indeed the initial reduced vector $(a,b,c,d,f,g)$ is $(0,0,0,0,0,1)$. Enumerating the local choices in Section 2 and collecting equal entries gives the following update $T$.

$$
\begin{aligned}
a'&=2a+b+3c+2d+f+3g,\\
b'&=2a+b+2c+2d+3g,\\
c'&=c+d+g,\\
d'&=2c+d+g,\\
f'&=a+c+d+f+g,\\
g'&=g.
\end{aligned}
$$

The answer $A_n$ is the first entry after $n+1$ updates. The extra update accounts for the column at zero.

### A polynomial identity

For any initial reduced vector $v$, let $e$ select its first entry. Direct substitution in the six linear rules gives

$$
e(T^5-6T^4+9T^3+T^2-4T-I)=0.
$$

Applying this to $T^{n+1}v$ gives the claimed recurrence. The first five updates give the five stated starting values. Multiplying the generating series by $1-6z+9z^2+z^3-4z^4-z^5$ now leaves $3-2z^2$, proving the formula.

### Checks

The companion program generates the pairing states and their transitions directly. It compares the resulting counts with a separate depth-first search for $0\le n\le7$ and with the scalar recurrence through $n=100$. The Lean file gives all twelve transition rows explicitly and checks the compression, recurrence and starting values.

## Verification and scope

The old target equates two exhaustive counts. Here `Strip.lean` proves the six-coordinate reduction, initial conditions and order-five recurrence from the twelve transfer rows. The bijection from walks to local choices and extraction of the generating function are written arguments. `examples.py` generates the transition matrix independently of the Lean file and tests the formula by explicit enumeration.

[Lean proof](Strip.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-352675.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/362936)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Strip.olean Strip.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean StripAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
