import NetLift

/-! Exact mixed-characteristic collision criterion for affine symbols. -/
namespace OrderTwelveGrid.NetTuple

open scoped BigOperators

abbrev Tuple := Direction → Symbol

private theorem byFiber (f : Reading) (j : Direction) (w : Cell → ℤ) :
    (∑ x, w x) = ∑ s : Symbol, ∑ x : {x : Cell // f j x = s}, w x.val := by
  classical
  let e := Equiv.sigmaFiberEquiv (f j)
  have h := e.sum_comp w
  rw [← h, Fintype.sum_sigma]
  rfl

private def eval (f : Reading) (a : Direction → Symbol → ℤ) (x : Cell) :=
  ∑ j, a j (f j x)

private theorem evaluationMoments (f : Reading) (orth : Orthogonal f)
    (a : Direction → Symbol → ℤ) (zero : ∀ j, ∑ s, a j s = 0) :
    (∑ x, eval f a x) = 0 ∧
    (∑ x, (eval f a x)^2) = 12 * ∑ j, ∑ s, (a j s)^2 := by
  classical
  constructor
  · rw [byFiber f (0 : Direction)]
    change (∑ s : Symbol, ∑ x : {x : Cell // f 0 x = s}, ∑ j, a j (f j x.val)) = 0
    simp_rw [NetLift.fiberEvalTotal f orth a zero, ← Finset.mul_sum, zero, mul_zero]
  · calc
      (∑ x, (eval f a x)^2) = ∑ x, ∑ j, a j (f j x) * eval f a x := by
        simp [pow_two, ← Finset.sum_mul, eval]
      _ = ∑ j, ∑ s : Symbol, a j s * (12 * a j s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [byFiber f j]
        apply Finset.sum_congr rfl
        intro s _
        simp_rw [fun (x : {x : Cell // f j x = s}) => x.prop, ← Finset.mul_sum]
        rw [show (∑ x : {x : Cell // f j x = s}, eval f a x.val) = 12*a j s from
              NetLift.fiberEvalTotal f orth a zero j s]
      _ = _ := by
        simp_rw [show ∀ x : ℤ, x*(12*x)=12*x^2 from fun x => by ring,
          ← Finset.mul_sum]

private def pulse (a s : Symbol) : ℤ := if s = a then 1 else 0

private def delta (t u : Tuple) (j : Direction) (s : Symbol) :=
  pulse (t j) s - pulse (u j) s

private def changed (t u : Tuple) (j : Direction) : ℤ := if t j = u j then 0 else 1

def distance (t u : Tuple) : ℤ := ∑ j, changed t u j

def score (f : Reading) (t u : Tuple) (x : Cell) : ℤ := eval f (delta t u) x

theorem scoreMoments (f : Reading) (orth : Orthogonal f) (t u : Tuple) :
    (∑ x, score f t u x) = 0 ∧
    (∑ x, (score f t u x)^2) = 24*distance t u := by
  classical
  have z (j : Direction) : ∑ s, delta t u j s = 0 := by
    simp [delta, pulse, Finset.sum_sub_distrib]
  have loc (j : Direction) : (∑ s, (delta t u j s)^2) = 2*changed t u j := by
    by_cases eq : t j = u j
    · simp [delta, changed, eq]
    · have h (s : Symbol) : (delta t u j s)^2 = pulse (t j) s + pulse (u j) s := by
        by_cases ht : s=t j <;> by_cases hu : s=u j <;> simp_all [delta,pulse]
      simp_rw [h]
      simp [Finset.sum_add_distrib,pulse,changed,eq]
  obtain ⟨a,b⟩ := evaluationMoments f orth _ z
  refine ⟨a, ?_⟩
  change (∑ x, (eval f (delta t u) x)^2) = _
  rw [b]
  simp_rw [loc, ← Finset.mul_sum]
  unfold distance
  ring

private theorem deltaBound (t u : Tuple) (j : Direction) (s : Symbol) :
    -changed t u j ≤ delta t u j s ∧ delta t u j s ≤ changed t u j := by
  by_cases eq : t j = u j
  · simp [changed,delta,eq]
  · by_cases ht : s = t j <;> by_cases hu : s = u j <;> simp_all [changed,delta,pulse]

theorem distanceBound (t u : Tuple) (ne : t ≠ u) :
    1 ≤ distance t u ∧ distance t u ≤ 13 := by
  classical
  have pos (j : Direction) : 0 ≤ changed t u j := by simp [changed]; split <;> omega
  have nonzero : distance t u ≠ 0 := by
    intro h
    obtain abs := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).1 h
    apply ne
    funext j
    simpa [changed] using abs j (Finset.mem_univ _)
  have lo : 0 ≤ distance t u := Finset.sum_nonneg (fun j _ => pos j)
  have hi : distance t u ≤ ∑ _ : Direction, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro j _
    simp [changed]
    split <;> omega
  simp [Direction] at hi
  omega

theorem scoreBound (f : Reading) (t u : Tuple) (x : Cell) :
    -distance t u ≤ score f t u x ∧ score f t u x ≤ distance t u := by
  classical
  unfold score eval distance
  rw [← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_le_sum (fun j _ => (deltaBound t u j _).1),
         Finset.sum_le_sum (fun j _ => (deltaBound t u j _).2)⟩

theorem scoreOnFiber (f : Reading) (orth : Orthogonal f) (t u : Tuple) (j : Direction)
    (s : Symbol) :
    (∑ x : {x : Cell // f j x = s}, score f t u x.val) =
      12 * ((if s = t j then (1 : ℤ) else 0) - (if s = u j then (1 : ℤ) else 0)) := by
  apply NetLift.fiberEvalTotal f orth (delta t u)
  intro k
  simp [delta, pulse, Finset.sum_sub_distrib]

/-- The equality case in the two moments gives a positive and negative extreme. -/
private theorem momentExtremes (F : Cell → ℤ) (d : ℤ)
    (range : 1 ≤ d ∧ d ≤ 13) (bounds : ∀ x, -d ≤ F x ∧ F x ≤ d)
    (first : ∑ x, F x = 0) (second : ∑ x, (F x)^2 = 24*d)
    (same : ∀ x y, F x % 12 = F y % 12) :
    d = 12 ∧ (∃ x, F x = 12) ∧ (∃ y, F y = -12) := by
  classical
  let c := F (0,0) % 12
  have res (x : Cell) : F x % 12 = c := same x _
  have cc : 0 ≤ c ∧ c < 12 := by dsimp [c]; omega
  have zero : c = 0 := by
    by_contra nz
    have lo : 11 ≤ c*(12-c) := by nlinarith [mul_nonneg (by omega : 0≤c-1) (by omega : 0≤11-c)]
    have point (x : Cell) : c*(12-c) ≤ (F x)^2 + (12-2*c)*F x := by
      have hr := res x
      have sides : F x ≤ c-12 ∨ c ≤ F x := by omega
      rcases sides with h|h
      · nlinarith [mul_nonneg (by omega : 0≤c-F x) (by omega : 0≤c-12-F x)]
      · nlinarith [mul_nonneg (by omega : 0≤F x-c) (by omega : 0≤F x-c+12)]
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset Cell)) (fun x _ => point x)
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, first, second, Cell] at total
    omega
  have vals (x : Cell) : F x = -12 ∨ F x = 0 ∨ F x = 12 := by
    have := res x
    have := bounds x
    omega
  let p (x : Cell) : ℤ := if F x = 12 then 1 else 0
  let m (x : Cell) : ℤ := if F x = -12 then 1 else 0
  have value (x : Cell) : F x = 12*p x-12*m x := by
    rcases vals x with h|h|h <;> norm_num [p,m,h]
  have square (x : Cell) : (F x)^2 = 144*p x+144*m x := by
    rcases vals x with h|h|h <;> norm_num [p,m,h]
  have scale := Finset.sum_congr (s₁ := (Finset.univ : Finset Cell)) rfl (fun x _ => value x)
  have mag := Finset.sum_congr (s₁ := (Finset.univ : Finset Cell)) rfl (fun x _ => square x)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, first] at scale
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, second] at mag
  have npos : ∑ x, p x = 1 := by omega
  have nneg : ∑ x, m x = 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · by_contra! h
    simp [p,h] at npos
  · by_contra! h
    simp [m,h] at nneg

/-- Distinct sections with the same agreement signature modulo twelve differ
    in twelve positions. Both sets of changed symbols belong to actual cells. -/
theorem mixedCollision (f : Reading) (orth : Orthogonal f) (t u : Tuple) (ne : t ≠ u)
    (same : ∀ x y, score f t u x % 12 = score f t u y % 12) :
    distance t u = 12 ∧ ∃ x y : Cell, x ≠ y ∧
      ∀ j, t j ≠ u j → f j x = t j ∧ f j y = u j := by
  classical
  obtain ⟨first,second⟩ := scoreMoments f orth t u
  obtain ⟨d,⟨x,hx⟩,⟨y,hy⟩⟩ :=
    momentExtremes _ _ (distanceBound t u ne) (scoreBound f t u) first second same
  have a : ∑ j, (changed t u j - delta t u j (f j x)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change distance t u - score f t u x = 0
    omega
  have b : ∑ j, (changed t u j + delta t u j (f j y)) = 0 := by
    rw [Finset.sum_add_distrib]
    change distance t u + score f t u y = 0
    omega
  have atx := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    sub_nonneg.mpr (deltaBound t u j (f j x)).2)).1 a
  have aty := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by have h := (deltaBound t u j (f j y)).1; omega :
      0 ≤ changed t u j + delta t u j (f j y)))).1 b
  refine ⟨d,x,y,?_,?_⟩
  · rintro rfl
    omega
  · intro j diff
    have ex := atx j (Finset.mem_univ _)
    have ey := aty j (Finset.mem_univ _)
    constructor
    · by_contra h
      by_cases v : f j x = u j <;> simp [delta,pulse,changed,diff,Ne.symm diff,h,v] at ex
    · by_contra h
      by_cases v : f j y = t j <;> simp [delta,pulse,changed,diff,h,v] at ey

#print axioms mixedCollision
end OrderTwelveGrid.NetTuple
