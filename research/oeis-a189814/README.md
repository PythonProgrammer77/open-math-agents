# Right triangles in a lattice strip

Let $T(n,h)$ count unordered, nondegenerate right triangles whose three vertices belong to $\{0,\ldots,n\}\times\{0,\ldots,h\}$. For every $h\geq 0$ there is an explicit quadratic expression
$$P_h(n)=h(h+1)n^2+L_h n+C_h.$$
Then $T(n,h)=P_h(n)$ exactly for $n\geq h^2$. For $h\geq3$ and $h(h-1)\leq n\leq h^2$ the exact count is $P_h(n)+4(h^2-n)$. The divisor formulas below give all fourteen empirical columns recorded by R. H. Hardin. [OEIS A189814](https://oeis.org/A189814) · [Height five](https://oeis.org/A189810)

## Counting the geometric triangles

The right vertex is unique. At either remaining vertex, the dot product of the two departing edges equals the squared length of the leg to the right vertex, which is positive. Axis-parallel legs contribute $n(n+1)h(h+1)$ triangles. For each coordinate choose its value at the right vertex and its distinct value at the corresponding endpoint.

For every tilted triangle let $u,v$ be the absolute vertical displacements of the two legs, with $1\leq u,v\leq h$. Write $a,b$ for their respective positive horizontal magnitudes. Perpendicularity says $ab=uv$, so $a$ can be any positive divisor of $uv$ and $b=uv/a$. The signs and the leg ordering have two possibilities in each of the following cases.

| Vertical displacements | Canonical order and direction | Box width | Box height |
| --- | --- | ---: | ---: |
| Same sign | Left endpoint first, both endpoints above or both below the right vertex | $a+b$ | $\max(u,v)$ |
| Opposite signs | Upper endpoint first, both endpoints to the left or both to the right | $\max(a,b)$ | $u+v$ |

Every choice determines the two signed legs. Each resulting box of width $w$ and height $s$ has $(n+1-w)_+(h+1-s)_+$ translations, where $x_+=\max(0,x)$. These translations give the precise cardinality of geometric triples. Lars Blomberg tabulated right triangles by their exact bounding boxes. Translation through a square grid also occurs in A077435. There are earlier project proofs for the fixed heights two, three and four. Volkopat and hafidh561 contributed to the height-four result. [Blomberg’s box counts](https://oeis.org/A279433) · [Square grid](https://oeis.org/A077435) · [Fixed-height proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a189809.lean)

## The polynomial and its exact range

For each $(u,v)$ put $m=uv$, $U=h+1-\max(u,v)$ and $S=(h+1-u-v)_+$. Let $\tau(m)$ count positive divisors and $\sigma(m)$ sum them. Put $\lambda(m)=\sum_{a\mid m}\max(a,m/a)$. Replacing each horizontal translation count by $n+1-w$, distributing the product and summing the two directions in each row of the table gives
$$L_h=h(h+1)+2\sum_{u,v=1}^h(U+S)\tau(m),$$
$$C_h=2\sum_{u,v=1}^h\bigl[U(\tau(m)-2\sigma(m))+S(\tau(m)-\lambda(m))\bigr].$$
The $2\sigma(m)$ comes from summing $a+m/a$ over divisors. The exact excess of $T$ over $P_h$ is the sum of $(w-n-1)_+(h+1-s)_+$ over the oriented shapes.

Since $(a-1)(b-1)\geq0$, every width satisfies $w\leq a+b\leq uv+1\leq h^2+1$. All excesses therefore vanish for $n\geq h^2$. At positive $h$, the shape with both vertical displacements $h$ and horizontal magnitudes $1,h^2$ has width $h^2+1$ and exactly one vertical placement. Its excess is positive at every smaller $n$. At $h=0$ both counts vanish.

For $h\geq3$, a width above $h(h-1)+1$ forces $u=v=h$. Its vertical displacements must have the same sign to fit. If $a,b\geq2$, then $2(a+b)\leq ab+4=h^2+4\leq 2(h(h-1)+1)$, using $(a-2)(b-2)\geq0$. The only wider shapes have horizontal factors $(1,h^2)$ or $(h^2,1)$ and face up or down. Each of these four has one row placement. Their contributions give the stated correction throughout the band.

## Hardin’s columns

The coefficient of $n^2$ is $h(h+1)$ in each row. The table evaluates the two divisor sums. Lean checks the integer arithmetic directly.

| $h$ | $L_h$ | $C_h$ | First exact $n$ |
| ---: | ---: | ---: | ---: |
| 1 | 4 | −2 | 1 |
| 2 | 26 | −42 | 4 |
| 3 | 88 | −240 | 9 |
| 4 | 228 | −930 | 16 |
| 5 | 468 | −2478 | 25 |
| 6 | 886 | −6080 | 36 |
| 7 | 1480 | −12216 | 49 |
| 8 | 2344 | −23112 | 64 |
| 9 | 3516 | −40434 | 81 |
| 10 | 5090 | −67626 | 100 |
| 11 | 7016 | −105016 | 121 |
| 12 | 9564 | −162094 | 144 |
| 13 | 12572 | −236518 | 169 |
| 14 | 16230 | −337676 | 196 |

## Lean verification

In the namespace `GridTriangles`, `triangle_order_unique` establishes the unique order of the legs and `count_geometric` identifies the count with the cardinality of actual admissible triples. The statements `stabilization_iff`, `band_defect`, `coefficient_pair` and `hardin_columns` give the results above. From the project root, the following commands use the pinned formal-conjectures checkout and its Mathlib cache. [Project verification guide](../../VERIFY.md)

```bash
set -eu
repo_dir=$(pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
cp research/oeis-a189814/StripTriangles.lean "$build_dir/StripTriangles.lean"
export ELAN_TOOLCHAIN=$(cat "$fc_dir/lean-toolchain")
mathlib_path=$(cd "$fc_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
cd "$build_dir"
lean -j1 -o StripTriangles.olean StripTriangles.lean
leanchecker --verbose StripTriangles
printf '%s\n' 'import StripTriangles' > Audit.lean
for decl in right_vertex_unique triangle_order_unique count_geometric count_shapes exact_defect stabilization_iff extremal_shapes band_defect linear_moment constant_moment coefficient_pair height_five hardin_columns; do
  printf '#print axioms GridTriangles.%s\n' "$decl" >> Audit.lean
done
lean -j1 Audit.lean
```
