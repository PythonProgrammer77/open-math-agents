import OMAReductions.R_Erdos864_erdos_864_R3

/-! Weighted finite difference packing for the Erdős–Freud problem.
The reflection observation was previously recorded by dsquirrel. -/

open Finset Erdos864

namespace PP77Erdos864

private theorem collision {A : Finset ℕ} {s x y d : ℕ}
    (hs : ∀ n, 1 < (sumRepresentations A n).card → n = s)
    (hd : 0 < d) (hx : x ∈ A) (hxd : x+d ∈ A) (hy : y ∈ A) (hyd : y+d ∈ A)
    (hxy : x ≠ y) : x+y+d = s := by
  wlog hlt : x < y generalizing x y
  · simpa only [Nat.add_comm y x] using this hy hyd hx hxd hxy.symm (by omega)
  apply hs
  apply Finset.one_lt_card.mpr
  have hm : (x,y+d) ∈ sumRepresentations A (x+y+d) := by
    simp [sumRepresentations, hx, hyd, show x ≤ y+d by omega, Nat.add_assoc]
  by_cases h : x+d ≤ y
  · refine ⟨(x,y+d),hm,(x+d,y),?_,?_⟩
    · simp [sumRepresentations, hxd, hy, h, add_right_comm]
    · intro he
      have e := congrArg Prod.fst he
      simp only at e
      omega
  · refine ⟨(x,y+d),hm,(y,x+d),?_,?_⟩
    · simp [sumRepresentations, hxd, hy, show y ≤ x+d by omega, Nat.add_assoc, Nat.add_left_comm]
    · exact fun he => hxy (congrArg Prod.fst he)

private theorem weighted_difference {A : Finset ℕ} {s d : ℕ} (w : ℕ → ℕ)
    (hs : ∀ n, 1 < (sumRepresentations A n).card → n = s) (hd : 0 < d)
    (hw : ∀ x ∈ A, w x ≤ 10)
    (href : ∀ x ∈ A, (∃ y ∈ A, x+y=s) → w x ≤ 7) :
    ∑ x ∈ A.filter (fun x => x+d ∈ A), w x * w (x+d) ≤ 100 := by
  let T := A.filter fun x => x+d ∈ A
  change ∑ x ∈ T, w x * w (x+d) ≤ 100
  have mem {x} (h : x ∈ T) : x ∈ A ∧ x+d ∈ A := Finset.mem_filter.mp h
  have dup {x y} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : x+y+d=s :=
    collision hs hd (mem hx).1 (mem hx).2 (mem hy).1 (mem hy).2 hne
  by_cases ht : T.card ≤ 1
  · calc
      _ ≤ ∑ _x ∈ T, 100 := Finset.sum_le_sum fun x hx => Nat.mul_le_mul (hw x (mem hx).1) (hw (x+d) (mem hx).2)
      _ ≤ 100 := by simpa using Nat.mul_le_mul_right 100 ht
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hT : T ⊆ {x,y} := by
    intro z hz
    by_cases h : z=x
    · simp [h]
    · have h1 := dup hx hy hxy
      have h2 := dup hx hz (Ne.symm h)
      simp [show z=y by omega]
  have htwo := (Finset.card_le_card hT).trans Finset.card_le_two
  have small (a : ℕ) (ha : a ∈ T) : w a * w (a+d) ≤ 49 := by
    obtain ⟨b,hb,hne⟩ : ∃ b ∈ T, a ≠ b := by
      by_cases e : a=x
      · exact ⟨y,hy,e ▸ hxy⟩
      · exact ⟨x,hx,e⟩
    have e := dup ha hb hne
    exact Nat.mul_le_mul (href a (mem ha).1 ⟨b+d,(mem hb).2,by omega⟩)
      (href (a+d) (mem ha).2 ⟨b,(mem hb).1,by omega⟩)
  calc
    _ ≤ ∑ _x ∈ T, 49 := Finset.sum_le_sum small
    _ ≤ 100 := by simp; omega

private theorem shift_sum (A S : Finset ℕ) (w g : ℕ → ℕ) (i : ℕ)
    (hS : ∀ a ∈ A, a + i ∈ S) :
    (∑ n ∈ S, (∑ a ∈ A, if n = a+i then w a else 0) * g n) =
      ∑ a ∈ A, w a * g (a+i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [ite_mul, hS a ha]

private theorem shift_eval (A : Finset ℕ) (w : ℕ → ℕ) (a i j : ℕ) (hij : i ≤ j) :
    (∑ b ∈ A, if a+j = b+i then w b else 0) =
      if a+(j-i) ∈ A then w (a+(j-i)) else 0 := by
  have he (b : ℕ) : a+j = b+i ↔ b = a+(j-i) := by omega
  simp only [he, Finset.sum_ite_eq']

private theorem row_overlap (A S : Finset ℕ) (w : ℕ → ℕ) (i j : ℕ) (hij : i ≤ j)
    (hS : ∀ a ∈ A, a + j ∈ S) :
    (∑ n ∈ S, (∑ a ∈ A, if n = a+j then w a else 0) *
        (∑ a ∈ A, if n = a+i then w a else 0)) =
      ∑ a ∈ A.filter (fun a => a + (j-i) ∈ A), w a * w (a + (j-i)) := by
  rw [shift_sum A S w _ j hS]
  simp only [shift_eval A w _ i j hij, mul_ite, mul_zero, Finset.sum_filter]

private theorem weighted_packing (A : Finset ℕ) (N t : ℕ) (w : ℕ → ℕ)
    (hA : A ⊆ Icc 1 N) (hw : ∀ a ∈ A, w a ≤ 10)
    (hdiff : ∀ d : ℕ, 0 < d → ∑ a ∈ A.filter (fun a => a+d ∈ A), w a*w (a+d) ≤ 100) :
    (t * ∑ a ∈ A, w a)^2 ≤ (N+t) * (t * (100*A.card + t*100)) := by
  let I := range t
  let S := range (N+t)
  let F (i n : ℕ) := ∑ a ∈ A, if n = a+i then w a else 0
  have shift_mem {i} (hi : i ∈ I) (a) (ha : a ∈ A) : a+i ∈ S := by
    have hu := (Finset.mem_Icc.mp (hA ha)).2
    exact Finset.mem_range.mpr (Nat.add_lt_add_of_le_of_lt hu (Finset.mem_range.mp hi))
  have total : ∑ n ∈ S, ∑ i ∈ I, F i n = t * ∑ a ∈ A, w a := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i ∈ I, ∑ a ∈ A, w a := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simpa [F] using shift_sum A S w (fun _ => 1) i (shift_mem hi)
      _ = _ := by simp [I]
  have diag {i} (hi : i ∈ I) : ∑ n ∈ S, F i n * F i n ≤ 100*A.card := by
    calc
      _ = ∑ a ∈ A, w a * w a := by
        simpa [F] using row_overlap A S w i i le_rfl (shift_mem hi)
      _ ≤ ∑ _a ∈ A, 100 := Finset.sum_le_sum fun a ha => Nat.mul_le_mul (hw a ha) (hw a ha)
      _ = _ := by simp [Nat.mul_comm]
  have off {i j} (hj : j ∈ I) (hij : i < j) : ∑ n ∈ S, F j n * F i n ≤ 100 := by
    exact (row_overlap A S w i j hij.le (shift_mem hj)).le.trans (hdiff _ (by omega))
  have overlap (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      ∑ n ∈ S, F i n * F j n ≤ 100 + if j=i then 100*A.card else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne', Nat.add_zero]
      simpa only [Nat.mul_comm] using off hj h
    · simpa using (diag hi).trans (Nat.le_add_left _ 100)
    · simpa [h.ne] using off hi h
  have energy : ∑ n ∈ S, (∑ i ∈ I, F i n)^2 ≤ t * (100*A.card + t*100) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ S, F i n * F j n := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (s := S) (t := I)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm (s := S) (t := I)]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => Nat.mul_comm _ _
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, (100 + if j=i then 100*A.card else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum (overlap i hi)
      _ = ∑ _i ∈ I, (100*A.card + t*100) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [Finset.sum_add_distrib, hi, I, add_comm]
      _ = _ := by simp [I]
  rw [← total]
  calc
    _ ≤ S.card * ∑ n ∈ S, (∑ i ∈ I, F i n)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by simpa [S] using Nat.mul_le_mul_left S.card energy

private theorem weighted_bound (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (s : ℕ)
    (hs : ∀ n, 1 < (sumRepresentations A n).card → n=s) :
    let P := A.filter (fun a => a ≤ s ∧ s-a ∈ A)
    (10*A.card - 3*P.card)^2 ≤ 101*(N+100*A.card) := by
  let P := A.filter (fun a => a ≤ s ∧ s-a ∈ A)
  let w (a : ℕ) := if a ∈ P then 7 else 10
  let mass := ∑ a ∈ A, w a
  change (10*A.card - 3*P.card)^2 ≤ 101*(N+100*A.card)
  have hmass : mass + 3*P.card = 10*A.card := by
    have hit : A.filter (fun a => a ∈ P) = P := by
      ext a
      simp [P]
    have extra : (∑ a ∈ A, if a ∈ P then 3 else 0) = 3*P.card := by
      rw [← Finset.sum_filter, hit]
      simp [Nat.mul_comm]
    rw [← extra]
    change (∑ a ∈ A, w a) + (∑ a ∈ A, if a ∈ P then 3 else 0) = 10*A.card
    rw [← Finset.sum_add_distrib]
    have each (a : ℕ) : w a + (if a ∈ P then 3 else 0) = 10 := by
      by_cases h : a ∈ P <;> simp [w,h]
    simp [each, Nat.mul_comm]
  have hw (a : ℕ) (_ : a ∈ A) : w a ≤ 10 := by by_cases h : a ∈ P <;> simp [w,h]
  have href (a : ℕ) (ha : a ∈ A) (he : ∃ y ∈ A, a+y=s) : w a ≤ 7 := by
    obtain ⟨y,hy,e⟩ := he
    have hm : a ∈ P := Finset.mem_filter.mpr ⟨ha,by omega,by simpa [show s-a=y by omega] using hy⟩
    simp [w,hm]
  have pack := weighted_packing A N (100*A.card) w hA hw
    (fun d hd => weighted_difference w hs hd hw href)
  by_cases h0 : A.card = 0
  · simp [h0]
  have hp : 0 < (100*A.card)^2 := by positivity
  have hcancel : (100*A.card)^2 * mass^2 ≤ (100*A.card)^2 * (101*(N+100*A.card)) := by
    change (100*A.card*(∑ a ∈ A, w a))^2 ≤ _ at pack
    dsimp only [mass]
    convert pack using 1 <;> ring
  have hbound := Nat.le_of_mul_le_mul_left hcancel hp
  simpa only [show 10*A.card-3*P.card = mass by omega] using hbound

end PP77Erdos864

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R3.H1 := by
  exact PP77Erdos864.weighted_bound
