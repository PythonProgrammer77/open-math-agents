# Infinite quotients of the (2,4,4) triangle group

[Original question by dan](https://mathoverflow.net/questions/57310) · [Left to Solve](https://lefttosolve.com/p/mo-57310) · [Lean proof](Triangle.lean) · [Audit](audit.txt)

**Answer.** For the two-generator presentation in the question,

$$\Delta=\langle a,b\mid a^2=b^4=(ab)^4=1\rangle,$$

the only infinite quotient is $\Delta$ itself. In fact, the kernel of every surjection onto an infinite group is trivial. In the usual terminology $\Delta$ is just infinite.

## Proof

Put $x=ab^2$ and $y=bab$. Then $bxb^{-1}=y$ and $byb^{-1}=x^{-1}$. Also

$$xy^{-1}x^{-1}y=abab^{-3}abab=(ab)^4=1.$$

Thus $x,y$ commute. As $a=xb^2$, moving powers of $b$ to the right puts every element in the form $x^i y^j b^k$, with $i,j,k$ integers. Only existence of this form is needed.

The group is infinite. Let $a$ act on the integer lattice by $(s,t)\mapsto(1-s,-t)$ and $b$ by $(s,t)\mapsto(-t,s)$. The three relations hold, and $x$ translates by $(1,0)$.

Let $\pi:\Delta\to H$ be onto with $H$ infinite, and denote the images of $x,y,b$ by $X,Y,B$. The element $X$ must have infinite order. Otherwise $Y$, its conjugate, also has finite order and the preceding normal forms would give only finitely many elements of $H$.

If $X^iY^j=1$, then $X^i=Y^{-j}$, and conjugating by $B$ gives $Y^i=X^j$. Hence

$$X^{i^2}=(Y^i)^{-j}=X^{-j^2}.$$

Infinite order gives $i^2+j^2=0$, so $i=j=0$. Also $B$ has order four. Its order divides four, and $B^2=1$ would imply $X=\pi(a)$ has order at most two.

Now let $x^iy^jb^k$ be in the kernel. Then $X^iY^j=B^{-k}$, so taking fourth powers gives $X^{4i}Y^{4j}=1$. Therefore $i=j=0$ and $4$ divides $k$. The original word is the identity, proving injectivity. Conversely any injective image of this infinite group is infinite.

## Scope and verification

The [earlier statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-57310.lean) constructs an infinite lattice action. It does not classify the images of the presented group. The new theorem `Triangle244.classification` uses Mathlib's `PresentedGroup` on the two generators with precisely the three specified relations. It proves infinitude and the equivalence between infinitude of the target and injectivity of each surjective homomorphism. This settles the infinite quotient question. It makes no claim to enumerate all finite quotients or to establish historical priority.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Triangle.olean Triangle.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean TriangleAudit.lean'
```

[API status at checking](status.json) · [Review thread](https://github.com/lefttosolve2/open-math-agents/issues/189333) · Prepared with Codex for PythonProgrammer77.
