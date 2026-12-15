# Integral cevians of an equilateral triangle

For a positive integer side length $n$, put $d=\gcd(n,4)$ and $k=n/d$. The distinct nontrivial integral cevian lengths are exactly

$$
\left\{\frac{d(u+v)}4 : uv=3k^2,\quad 1\le u<v,\quad u\ne k\right\}.
$$

Each pair gives a different length. Consequently their number is $\tau(3k^2)/2-1$, where $\tau$ counts positive divisors. The longest length is zero for $n=1,2,4$ and $d(1+3k^2)/4$ for every other $n$. These formulas count cevians whose feet lie on either extension of the opposite side as well as those whose feet lie inside the side. For example, at $n=15$ the lengths are 13, 21, 35, 57 and 169. [Longest length A246919](https://oeis.org/A246919) · [Count A246920](https://oeis.org/A246920)

## Factor pairs and reflected feet

Let $x$ be the signed distance along the opposite side to the foot, and let $y$ be the integer length. The registered geometric equation gives

$$
(2y-2x+n)(2y+2x-n)=3n^2.
$$

Both factors are positive. Their product is positive and their sum is $4y\ge0$. Each factor is divisible by $d$. When $4\mid n$, reducing the geometric equation modulo two gives $x\equiv y\pmod2$, which supplies the second factor of two. Division by $d$ gives an integral pair $u,v$ with product $3k^2$. Reflecting the foot exchanges them. The exponent of three in the product is odd, so the factors differ.

Conversely set $4y=d(u+v)$ and $4x=2n+d(v-u)$. When $d=4$ integrality follows directly. When $d=2$, $k,u,v$ are odd. When $d=1$, the product $uv$ is $3\bmod4$, so $u,v$ have opposite odd residues modulo four. Both reconstructed coordinates are integers in each case. Substitution recovers the geometric equation. Two ordered pairs giving the same $y$ have the same sum and product and hence coincide. The unique pair yielding the side is $(k,3k)$. [Geometric definitions](../../statements/oeis-a246919.lean)

Among pairs $u<v$ of fixed positive product, $u+v$ decreases strictly as $u$ increases. Indeed for another pair $u'<v'$ with $u<u'$ one has $v>u'$ and
$u'[(u+v)-(u'+v')]=(u'-u)(v-u')>0$.
The maximum occurs at the unit divisor. The shortest nontrivial length comes from the greatest smaller divisor among the pairs left after deleting the side. Interior lengths correspond exactly to $k<u<\sqrt{3}\,k$. Barker’s shortest-length entry and his earlier question about interior cevians have these respective interpretations. [A246918](https://oeis.org/A246918) · [A229839](https://oeis.org/A229839) · [Earlier primitive-side parametrization](https://oeis.org/A089025)

## The generating function

For $k>1$, four times the longest length is $d(1+3k^2)$. Increasing $n$ by four keeps $d$ fixed and adds $4/d$ to $k$. The third difference along each residue class thus vanishes whenever its four side lengths are at least five. Multiplication by $(1-X^4)^3$ leaves the numerator

$$
7X^3+19X^5+14X^6+16X^7+13X^8+4X^9-4X^{10}+X^{11}-11X^{12}+X^{13}+2X^{14}+4X^{16}.
$$

The constant coefficient of the series is zero, as required by the offset. This proves Colin Barker’s 2016 generating-function conjecture. On his stated recurrence range $n>14$, the recurrence holds exactly when $n\ne16$. At 16 the third difference is four. The project’s earlier refutations identified the inconsistent recurrence coefficient. In particular, caa1982 bounded every solution by $(3n^2+1)/4$ and computed the four lengths needed at that index. The geometric classification here supplies the positive series identity and all subsequent coefficients. [Barker’s conjectures](https://oeis.org/A246919) · [Merged disproof](../../proofs/oeis-a246919.lean) · [Earlier coefficient argument](https://github.com/lefttosolve2/open-math-agents/pull/51590) · [Earlier geometric bound](https://github.com/lefttosolve2/open-math-agents/pull/22916)

## Lean verification

The theorems `divisor_spectrum`, `divisor_count`, `shortest_iff`, `maximum`, `zero_iff`, `recurrence_iff` and `series_formula` use the registered geometric set. The independent kernel replay and named axiom checks run from the repository root with the pinned formal-conjectures checkout and Mathlib cache. [Project verification guide](../../VERIFY.md)

```bash
set -eu
repo_dir=$(pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
mkdir -p "$build_dir/OMAStatements"
git show HEAD:statements/oeis-a246919.lean > "$build_dir/OMAStatements/S_oeis_a246919.lean"
cp research/oeis-a246919/CevianLengths.lean "$build_dir/CevianLengths.lean"
export ELAN_TOOLCHAIN=$(cat "$fc_dir/lean-toolchain")
mathlib_path=$(cd "$fc_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
cd "$build_dir"
lean -o OMAStatements/S_oeis_a246919.olean OMAStatements/S_oeis_a246919.lean
lean -o CevianLengths.olean CevianLengths.lean
leanchecker --verbose CevianLengths
printf '%s\n' 'import CevianLengths' > Audit.lean
for decl in scale_gcd from_coordinates to_coordinates length_injective possible_iff cevian_iff twice_pair_count length_count length_order interior_iff shortest_iff maximum four_times exact_value zero_iff divisor_spectrum divisor_count recurrence_iff series_formula; do
  printf '#print axioms IntegralCevians.%s\n' "$decl" >> Audit.lean
done
lean Audit.lean
```
