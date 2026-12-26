# A fixed spectral-norm threshold encodes 3-SAT

[Original question, MO 218180](https://mathoverflow.net/questions/218180)

**Result.** Even with $A=I$ and every $M_i$ diagonal, deciding whether any vertex gives spectral norm strictly below **3** is NP-complete. The reduction separates values at most 2 from value 4. Both requested search problems are NP-hard. The same gap rules out a polynomial-time algorithm returning a vertex within a factor strictly less than two of the minimum unless P = NP.

## The matrices

Use a 3-CNF formula with three distinct variables in each clause. This form of [3-SAT](https://theory.stanford.edu/~trevisan/notes/complexitynotes01.pdf) suffices. Remove tautologies and repetitions. Expand a two-literal clause $C$ into $(C\vee z)\wedge(C\vee\neg z)$ with a fresh variable. Apply this padding twice for a one-literal clause. An empty clause can be replaced by all eight clauses on three fresh variables. These changes preserve satisfiability and cost polynomial time.

For $v$ variables and $m$ resulting clauses, choose $n=\max(1,v,\lceil m/2\rceil)$, adding dummy coordinates as needed. Use $2n$ by $2n$ matrices. Let $A=I$. A positive literal on variable $i$ has sign $\varepsilon=1$ and a negative literal has sign $-1$. For each occurrence in clause $r$ set

$$
(M_i)_{rr}=-\varepsilon .
$$

Set all other entries to zero. Every matrix is symmetric, with entries in $\{-1,0,1\}$, and the standard basis diagonalizes all of them. The map $g(x)=\|A+\sum_i x_iM_i\|_2$ is convex, being a norm of an affine map.

Encode true by $+1$ and false by $-1$. In clause row $r$, if $t$ literals are true, then

$$
1-\sum_{\ell\in r}\varepsilon_\ell x_{i(\ell)}=1-(2t-3)=4-2t .
$$

The four possible entries are $4,2,0,-2$. Unused rows have value one. Since the spectral norm of a real diagonal matrix is its largest absolute entry, this proves

$$
g(x)<3\quad\Longleftrightarrow\quad g(x)\le2
\quad\Longleftrightarrow\quad x\text{ satisfies the formula}.
$$

A minimizer therefore decides satisfiability, as does any algorithm guaranteed to return a vertex below 3 when one exists. Verify the returned vertex to handle negative instances. For a promise of polynomial running time only on feasible inputs, stop at its polynomial time bound and reject if no verified witness was returned.

The decision problem is in NP even for the full symmetric input class. Given a vertex and the resulting symmetric integer matrix $H$, test positive definiteness of $3I-H$ and $3I+H$ by their leading principal minors. This is an exact polynomial-time test by integer elimination. No eigenvalue rounding is needed.

## If the function is given by a value oracle

Here is a separate lower bound allowing queries anywhere in the cube. For $n\ge1$, let $V=\{-1,1\}^n$ and hide a vertex $v$. Define

$$
g_v(x)=\max_{w\in V\setminus\{v\}}\langle w,x\rangle .
$$

This is convex. It takes value $n-2$ at $v$ and $n$ at every other vertex. Answer every query $x$ by $\sum_i |x_i|$. The answer agrees with every $g_v$ except possibly one, since removing a single vertex can lower a maximum only when that vertex was the unique maximizer. Thus after fewer than $2^n-1$ queries at least two hidden vertices remain possible. A deterministic algorithm cannot be correct for both. Subtracting $n-1$ gives the same lower bound for finding a vertex of negative value with a fixed threshold of zero.

## Verification and scope

The flagged proof treated a restricted vertex-query game. `Cube.reduction` and `Cube.violation` verify the pointwise equivalence and gap for the actual spectral norm, using matrices indexed by `Fin (2*n)`. `Cube.allowed` verifies symmetry and the coefficient alphabet. The complexity argument and the unrestricted oracle lower bound are in prose. The Python script checks 2,120 padded formula/vertex pairs drawn from every subset of the eight clauses on three variables.

[Lean proof](Cube.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-218180.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/200962)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Cube.olean Cube.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean CubeAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
