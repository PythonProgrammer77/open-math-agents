# Twisted swaps from axial reflections

[An answer to MathOverflow 449195](https://mathoverflow.net/questions/449195) · PythonProgrammer77 with Codex

## 1. A geometric occurrence

Let $E$ be a set with an involution $a\mapsto\bar a$. Begin with a finite set without fixed points. Give each antipodal pair its own coordinate axis. The elements of $E$ are now the vertices $\pm e_i$ of a cross-polytope, with the involution acting by negation.

For a unit vector $a$ use the symmetry of the sphere at $a$,
$$
s_a(x)=2\langle a,x\rangle a-x.
$$

**Answer.** Exchange the two vertices and reflect each in the axis of the other. The resulting map
$$
(a,b)\longmapsto (s_a(b),s_b(a))
$$
is exactly the proposed twisted adjacent transposition.

Indeed $s_a$ fixes the line through $a$ pointwise and negates its orthogonal complement. Vertices on the same axis simply exchange places. Vertices on different axes exchange places and both signs reverse. These maps come from the diagonal sign changes in the symmetry group of the cross-polytope.

To include fixed points, use one axis per involution orbit and identify the two ends of each axis representing a singleton. The action descends because $s_a=s_{-a}$ and $s_a(-x)=-s_a(x)$. For any infinite set one can use the same construction on finitely supported vectors with the orbits as coordinate indices. Every word involves only finitely many axes.

### An occurrence in algebra

Write $L_a(b)=s_a(b)$ on this quotient set. The maps $L_a$ are commuting involutions, and $L_{L_a(b)}=L_b$. The operation $a\circ b=L_a(b)$ is a 2-reductive rack. In particular, the two identities give left distributivity directly. The associated involutive Yang–Baxter map $(L_a b,L_{L_a b}^{-1}a)$ reduces to $(L_a b,L_b a)$.

## 2. The standard construction and explicit conjugacy

For a literature reference, see Jedlička, Pilitowska and Zamojska-Dzienio, [The construction of multipermutation solutions of the Yang–Baxter equation of level 2](https://arxiv.org/pdf/1901.01471), Definitions 3.4–3.5 and Theorem 3.6.

With at least two involution orbits, assign each orbit $j$ a group $A_j$, trivial for a singleton and cyclic of order two for a pair. In the paper's construction the translation constants in column $j$ are zero on the diagonal and the nonzero element of $A_j$ off the diagonal when $|A_j|=2$. In a trivial column every constant is zero. These constants generate their respective column groups. The operation on $b\in A_j$ by an element of $A_i$ adds precisely that constant. This reproduces $L_a$. For a single orbit the swap is ordinary.

### The prefix that matters

There is an explicit answer to the untwisting suggestion in the original comments. For a word $x$ define
$$
m_i=\#\{j<i:x_j\notin\{x_i,\bar x_i\}\},\qquad
U(x)_i=\operatorname{bar}^{\,m_i}(x_i).
$$

Compare each preceding letter to the **current** letter. For example in $(a,a,b)$ with $b$ on a different axis, the exponent on $b$ is two.

The map $U$ is an involution since it preserves every orbit label. For adjacent letters $a,b$ let $P$ be the product of the $L$ maps for the preceding letters. Before the twisted swap their transformed entries are $P a,P L_a b$. Afterwards they are

$$
P L_a b,\qquad P L_{L_a b}L_b a=P a.
$$

The tail is unchanged because the product contributed by the pair is unchanged. Thus $U$ simultaneously conjugates all twisted adjacent exchanges to the usual transpositions. This proves the claimed action and gives a concrete equivariant bijection with ordinary words.

## Verification and scope

The previous statement checks the Coxeter relations. `Axes.lean` proves the axial reflection formula, identification with the rule on an involutive set, length preservation, involutivity and conjugacy at every adjacent position. The quotient geometry and correspondence to the literature are written arguments. `examples.py` checks 92,775 individual exchanges on words through length six.

[Lean proof](Axes.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-449195.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/137959)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Axes.olean Axes.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean AxesAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
