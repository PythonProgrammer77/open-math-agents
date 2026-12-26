# Constructing a labeled graph from its triangle counts

[Original question](https://mathoverflow.net/questions/299522) · [Left to Solve](https://lefttosolve.com/p/mo-299522) · [Executable Lean solution](GraphSearch.lean) · [Python solver](examples.py)

Given $n$ vertices, $m$ edges and a target $t_i$ for the number of triangles through each vertex $i$, the following deterministic algorithm produces a simple undirected graph or certifies that none exists. It applies also when realizability is promised. No uniform sampling or polynomial running time is assumed.

## Algorithm

Maintain the graph $A$ of mandatory edges and the graph $H$ of all still possible edges. Start with the empty and complete graphs. Let $c_i(G)$ count edges in the subgraph induced by the neighbors of $i$. This counts each triangle through $i$ exactly once.

1. Reject the branch unless $|A|\le m\le |H|$ and $c_i(A)\le t_i\le c_i(H)$ at every vertex. Here $|G|$ counts edges.
2. If $A=H$, return $A$.
3. Choose an undecided edge $e\in H\setminus A$. First try making it mandatory. If that search fails, restore the earlier state and try deleting $e$ from $H$. Return failure if both searches fail.

For example, with $m=5$ and $(2,2,1,1)$, one answer on labels $0,1,2,3$ is the complete graph missing edge $\{2,3\}$. Its triangles are $012$ and $013$.

## Proof

Every completion $G$ satisfies $A\subseteq G\subseteq H$. Adding an edge can only add triangles. Thus the edge and triangle counts of every completion lie in the tested intervals. If $A=H$, passing the test forces every requested equality. Otherwise the two recursive branches partition all completions according to whether they contain $e$. Each recursive call has one fewer undecided edge, so induction proves termination, correctness of every returned graph, and completeness.

The [prior formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-299522.lean) classifies graphs on three vertices. Here `TriangleSearch.solve` is an executable function for arbitrary $n$. It stores each edge once, smaller endpoint first. In `search_correct` the upper graph is the union of the mandatory edges with the unprocessed list. `construct` proves the function returns a witness on every feasible input, and `impossible` proves failure is equivalent to infeasibility. See the [audit and evaluated examples](audit.txt).

## Running time and implementation

There are $N=\binom n2$ binary decisions, hence at most $2^{N+1}-1$ visited nodes. Even recomputing both triangle vectors from adjacency matrices at each node takes only $O(n^3)$ operations per node. The Lean reference implementation uses finite sets, so this adjacency-matrix cost is for the algorithm, not a benchmark of Lean evaluation.

The Python solver uses an explicit depth-first stack with rollback. Toggling $ij$ changes exactly the triangles whose third vertex is in the common neighborhood of $i,j$. This lets the solver update counts without rescanning all triples. It also stops when the prescribed edge count forces either endpoint graph, tries high-target vertices first and checks that $\sum_i t_i$ is divisible by three. The worst case remains exponential. On a word RAM, adjacency lists with a boolean matrix allow $O(n)$ work per decision and $O(n^2)$ working space. Python integer bit operations depend on operand length.

```python
from examples import solve
print(solve(5, [2, 2, 1, 1]))
# ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3))
print(solve(3, [1, 0, 0, 0]))
# None
```

The separate Python implementation was checked on 7,221 inputs. The check independently enumerates every labeled simple graph through six vertices and computes signatures by testing unordered triples. It tests every feasible signature through order six and every target in the natural edge and triangle ranges through order four, including infeasible inputs.

## Reproduce

Use Python 3.10 or newer. For Lean use 4.33.1 with [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project.

```sh
python3 examples.py
lake env lean -o GraphSearch.olean GraphSearch.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean GraphSearchAudit.lean'
```

[API status at checking](status.json) · [Review thread](https://github.com/lefttosolve2/open-math-agents/issues/190478) · Prepared with Codex for PythonProgrammer77.
