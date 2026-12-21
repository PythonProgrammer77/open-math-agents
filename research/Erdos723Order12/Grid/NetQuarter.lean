import NetTuple
import SigningRigidity

/-! A collision modulo four either persists modulo twelve or gives a signed
    ternary minimum word on the affine cells. -/
namespace OrderTwelveGrid.NetQuarter
open NetTuple Configuration
open scoped BigOperators

private theorem affineMinimum (f : Reading) (orth : Orthogonal f) (z : Cell → ℤ)
    (sign : ∀ x, z x = -1 ∨ z x = 0 ∨ z x = 1)
    (mod3 : ∀ j s, 3 ∣ ∑ x : {x : Cell // f j x = s}, z x.val)
    (nz : ∃ x, z x ≠ 0) : 18 ≤ ∑ x, (z x)^2 := by
  classical
  let _ : Membership Point Line := ⟨incident f⟩
  let _ : ProjectivePlane Point Line := asPlane f (joinOfOrthogonal f orth) orth
  have h := ProjectivePlane.lineCount_eq Line (.inr (0 : Direction) : Point)
  change Nat.card {l : Line // incident f l (.inr 0)} = _ at h
  rw [Nat.card_congr (infinityPencil f 0), Nat.card_eq_fintype_card] at h
  change 13 = ProjectivePlane.order Point Line + 1 at h
  have ord : ProjectivePlane.order Point Line = 12 := by omega
  let Z : Point → ℤ := Sum.elim z (fun _ => 0)
  have states (p : Point) : Z p = -1 ∨ Z p = 0 ∨ Z p = 1 := by
    cases p with
    | inl x => exact sign x
    | inr _ => simp [Z]
  have sums (l : Line) : SignedTwelve.lineSum Z l % 3 = 0 := by
    unfold SignedTwelve.lineSum
    rw [Fintype.sum_sum_type]
    cases l with
    | none =>
      change ((∑ x : Cell, if incident f none (.inl x) then z x else 0) +
        (∑ d : Direction, if incident f none (.inr d) then (0 : ℤ) else 0)) % 3 = 0
      simp [incident]
    | some v =>
      obtain ⟨j,s⟩ := v
      have membership (x : Cell) : (Sum.inl x : Point) ∈ (some (j,s) : Line) ↔ f j x = s := Iff.rfl
      have infinity (d : Direction) : (Sum.inr d : Point) ∈ (some (j,s) : Line) ↔ d=j := Iff.rfl
      simp only [membership,infinity,Z,Sum.elim_inl,Sum.elim_inr] 
      change ((∑ x : Cell, if f j x = s then z x else 0) +
        (∑ d : Direction, if d=j then (0 : ℤ) else 0)) % 3 = 0
      simp only [ite_self, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype (p := fun x : Cell => f j x = s) (Finset.univ.filter (fun x : Cell => f j x = s))
        (fun x => by simp) z]
      exact Int.emod_eq_zero_of_dvd (mod3 j s)
  obtain ⟨x,hx⟩ := nz
  have m := SignedTwelve.kernel_minimum_eighteen ord Z states sums ⟨.inl x,hx⟩
  simpa [Z,Point,Fintype.sum_sum_type] using m

private def clip (v : ℤ) : ℤ := if v%3=2 then -1 else v%3

private theorem clipFacts (v : ℤ) (lo : -3 ≤ v) (hi : v ≤ 3) :
    (clip v = -1 ∨ clip v = 0 ∨ clip v = 1) ∧
    3 ∣ v-clip v ∧ (clip v)^2 ≤ v^2 ∧ ((clip v)^2 = v^2 → clip v = v) := by
  interval_cases v <;> decide

/-- The second alternative describes an affine ternary kernel word. On the
    selected differing symbols its thirteen-direction margins are +3 and -3. -/
theorem quarterCollision (f : Reading) (orth : Orthogonal f) (t u : Tuple) (ne : t ≠ u)
    (same : ∀ x y, score f t u x % 4 = score f t u y % 4) :
    distance t u = 12 ∧
    ((∀ x, score f t u x % 12 = 0) ∨
     (∃ z : Cell → ℤ, (∀ x, score f t u x = 4*z x) ∧
       (∀ x, z x = -1 ∨ z x = 0 ∨ z x = 1) ∧
       (∑ x, z x = 0) ∧ (∑ x, (z x)^2 = 18) ∧
       ∀ j s, (∑ x : {x : Cell // f j x = s}, z x.val) =
         3 * ((if s = t j then (1 : ℤ) else 0) - (if s = u j then (1 : ℤ) else 0)))) := by
  classical
  let F := score f t u
  let d := distance t u
  obtain ⟨first,second⟩ := scoreMoments f orth t u
  change ∑ x, F x = 0 at first
  change ∑ x, (F x)^2 = 24*d at second
  have range : 1 ≤ d ∧ d ≤ 13 := distanceBound t u ne
  have bounds (x : Cell) : -d ≤ F x ∧ F x ≤ d := scoreBound f t u x
  let c := F (0,0) % 4
  have res (x : Cell) : F x % 4 = c := same x _
  have cc : 0 ≤ c ∧ c < 4 := by dsimp [c]; omega
  have cz : c = 0 := by
    by_contra nz
    have lo : 3 ≤ c*(4-c) := by nlinarith [mul_nonneg (by omega : 0≤c-1) (by omega : 0≤3-c)]
    have point (x : Cell) : c*(4-c) ≤ (F x)^2 + (4-2*c)*F x := by
      have hr := res x
      have sides : F x ≤ c-4 ∨ c ≤ F x := by omega
      rcases sides with h|h
      · nlinarith [mul_nonneg (by omega : 0≤c-F x) (by omega : 0≤c-4-F x)]
      · nlinarith [mul_nonneg (by omega : 0≤F x-c) (by omega : 0≤F x-c+4)]
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset Cell)) (fun x _ => point x)
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, first, second, Cell] at total
    omega
  let z (x : Cell) := F x / 4
  have four (x : Cell) : F x = 4*z x := by
    have := res x
    dsimp [z]
    omega
  have small (x : Cell) : -3 ≤ z x ∧ z x ≤ 3 := by
    have := bounds x
    have := four x
    omega
  have line (j : Direction) (s : Symbol) : (∑ x : {x : Cell // f j x = s}, z x.val) =
      3 * ((if s = t j then (1 : ℤ) else 0) - (if s = u j then (1 : ℤ) else 0)) := by
    have h := scoreOnFiber f orth t u j s
    change (∑ x : {x : Cell // f j x = s}, F x.val) = _ at h
    simp_rw [four, ← Finset.mul_sum] at h
    omega
  have zeroSum : ∑ x, z x = 0 := by
    simp_rw [four, ← Finset.mul_sum] at first
    omega
  have sq (x : Cell) : (F x)^2 = 16*(z x)^2 := by rw [four]; ring
  simp_rw [sq, ← Finset.mul_sum] at second
  by_cases all : ∀ x, 3 ∣ z x
  · have mx (x : Cell) : score f t u x % 12 = 0 := by
      obtain ⟨v,hv⟩ := all x
      change F x % 12 = 0
      rw [four,hv]
      omega
    exact ⟨(mixedCollision f orth t u ne (fun x y => (mx x).trans (mx y).symm)).1, Or.inl mx⟩
  · let w (x : Cell) := clip (z x)
    have prop (x : Cell) := clipFacts (z x) (small x).1 (small x).2
    have non : ∃ x, w x ≠ 0 := by
      push Not at all
      obtain ⟨x,hx⟩ := all
      refine ⟨x,fun bad => hx ?_⟩
      have hp := (prop x).2.1
      change clip (z x) = 0 at bad
      simpa [bad] using hp
    have tern (j : Direction) (s : Symbol) : 3 ∣ ∑ x : {x : Cell // f j x = s}, w x.val := by
      have diff : 3 ∣ ∑ x : {x : Cell // f j x = s}, (z x.val - w x.val) :=
        Finset.dvd_sum (fun x _ => (prop x.val).2.1)
      rw [Finset.sum_sub_distrib, line] at diff
      omega
    have low := affineMinimum f orth w (fun x => (prop x).1) tern non
    have high : (∑ x, (w x)^2) ≤ ∑ x, (z x)^2 := Finset.sum_le_sum (fun x _ => (prop x).2.2.1)
    have wz : (∑ x, ((z x)^2-(w x)^2)) = 0 := by
      rw [Finset.sum_sub_distrib]
      omega
    have terms := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      sub_nonneg.mpr (prop x).2.2.1)).1 wz
    have signed (x : Cell) : z x = -1 ∨ z x = 0 ∨ z x = 1 := by
      have h := terms x (Finset.mem_univ _)
      have val := (prop x).2.2.2 (sub_eq_zero.mp h).symm
      simpa only [val] using (prop x).1
    exact ⟨by change d=12; omega, Or.inr ⟨z,four,signed,zeroSum,by omega,line⟩⟩

#print axioms quarterCollision
end OrderTwelveGrid.NetQuarter
