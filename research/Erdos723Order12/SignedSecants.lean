import SignedPlane

/-! Secants of a pure ternary word and the injective signed translation they induce. -/
open Configuration Finset
open scoped Classical
namespace SignedTwelve
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem pure_secant_bound (h : ProjectivePlane.order P L = 12) (x : P → ℤ) (w s : ℤ)
    (binary : ∀ p, x p = 0 ∨ x p = 1) (mass : ∑ p, x p = w)
    (residue : ∀ l : L, lineSum x l % 3 = s % 3) :
    2*s*13*w + 9*157 - w^2 - 12*w - 157*s^2 ≤
      9 * ∑ l : L, if lineSum x l = s then (1 : ℤ) else 0 := by
  classical
  have sq (p : P) : x p ^ 2 = x p := by rcases binary p with hp | hp <;> simp [hp]
  have f := first_moment h x
  have g := second_moment h x
  simp only [sq, mass] at f g
  have card : Fintype.card L = 157 := by simpa [h] using ProjectivePlane.card_lines P L
  have point (l : L) : 9 - (lineSum x l)^2 + (2*s)*lineSum x l - s^2 ≤
      9 * (if lineSum x l = s then (1 : ℤ) else 0) := by
    by_cases eq : lineSum x l = s
    · rw [if_pos eq, eq]
      nlinarith
    · rw [if_neg eq, mul_zero]
      have mod := residue l
      have gap : 3 ≤ lineSum x l - s ∨ 3 ≤ s - lineSum x l := by omega
      rcases gap with gap | gap
      · nlinarith [mul_nonneg (show 0 ≤ lineSum x l - s - 3 by omega)
                      (show 0 ≤ lineSum x l - s + 3 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ s - lineSum x l - 3 by omega)
                      (show 0 ≤ s - lineSum x l + 3 by omega)]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun l _ => point l)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card, g, f] at bound
  calc
    _ = (157 : ℤ)*9 - (w^2 + 12*w) + (2*s)*(13*w) - 157*s^2 := by ring
    _ ≤ _ := bound

theorem positive_forty_two_secants (h : ProjectivePlane.order P L = 12) (x : P → ℤ)
    (binary : ∀ p, x p = 0 ∨ x p = 1) (mass : ∑ p, x p = 42)
    (residue : ∀ l : L, lineSum x l % 3 = 0) :
    112 ≤ ∑ l : L, if lineSum x l = 3 then (1 : ℤ) else 0 := by
  have bound := pure_secant_bound h x 42 3 binary mass (by simpa using residue)
  omega

noncomputable def addToPure (x : P → ℤ) (l : L) (p : P) : ℤ :=
  if p ∈ l then if x p = 1 then -1 else 1 else x p

omit [Fintype P] [Fintype L] [ProjectivePlane P L] in
theorem addToPure_mod (x : P → ℤ) (l : L) (p : P) (binary : x p=0 ∨ x p=1) :
    (addToPure x l p - (x p + block l p)) % 3 = 0 := by
  by_cases hp : p ∈ l <;> rcases binary with v | v <;> norm_num [addToPure, block, hp, v]

theorem addToPure_counts (h : ProjectivePlane.order P L=12) (x : P → ℤ) (l : L)
    (binary : ∀ p, x p=0 ∨ x p=1) :
    (∑ p, if addToPure x l p=-1 then (1:ℤ) else 0) = lineSum x l ∧
    (∑ p, if addToPure x l p=1 then (1:ℤ) else 0) =
      (∑ p, x p) + 13 - 2*lineSum x l := by
  have neg (p : P) : (if addToPure x l p=-1 then (1:ℤ) else 0) = if p∈l then x p else 0 := by
    by_cases hp : p∈l <;> rcases binary p with v | v <;> norm_num [addToPure, hp, v]
  have pos (p : P) : (if addToPure x l p=1 then (1:ℤ) else 0) =
      x p + (if p∈l then 1 else 0) - 2*(if p∈l then x p else 0) := by
    by_cases hp : p∈l <;> rcases binary p with v | v <;> norm_num [addToPure, hp, v]
  constructor
  · simp only [neg, lineSum]
  · simp only [pos, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ + lineSum (fun _ : P => 1) l - 2*lineSum x l = _
    rw [lsum_one h]

omit [Fintype P] [Fintype L] in
theorem addToPure_injective (x y : P → ℤ) (l m : L)
    (bx : ∀ p, x p=0 ∨ x p=1) (by' : ∀ p, y p=0 ∨ y p=1)
    (p q : P) (diff : p≠q) (hp : p∈l) (hq : q∈l) (xp : x p=1) (xq : x q=1)
    (eq : addToPure x l = addToPure y m) : l=m ∧ x=y := by
  have mem (v : P) (vl : v∈l) (xv : x v=1) : v∈m := by
    by_contra vm
    have ev := congrFun eq v
    rcases by' v with yv | yv <;> norm_num [addToPure,vl,xv,vm,yv] at ev
  obtain ⟨k, _, uniq⟩ := HasLines.existsUnique_line P L p q diff
  have lm : l=m := (uniq l ⟨hp,hq⟩).trans (uniq m ⟨mem p hp xp,mem q hq xq⟩).symm
  refine ⟨lm,?_⟩
  subst m
  funext v
  have e := congrFun eq v
  by_cases hv : v∈l <;> rcases bx v with xw | xw <;> rcases by' v with yw | yw <;>
    simp_all [addToPure]
end SignedTwelve
#print axioms SignedTwelve.pure_secant_bound
#print axioms SignedTwelve.addToPure_counts
#print axioms SignedTwelve.addToPure_injective
