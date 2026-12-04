import OMAReductions.R_Erdos864_erdos_864_R1_H2_R1

/-! Second-moment packing of translates for the Erdős–Freud problem.
The reflection and difference observation is due to dsquirrel, team note
124656. The translates may have arbitrary finite support. -/

open Finset OMA.R_Erdos864_erdos_864_R1_H2_R1

namespace Translates864

private theorem collision {A : Finset ℕ} {s x y d : ℕ}
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ f ∈ A,
      a ≤ b → c ≤ f → a+b=c+f → (a,b) ≠ (c,f) → a+b=s)
    (hd : 0<d) (hx : x ∈ A) (hxd : x+d ∈ A) (hy : y ∈ A) (hyd : y+d ∈ A)
    (hxy : x ≠ y) : x+y+d = s := by
  wlog hlt : x < y generalizing x y
  · simpa only [Nat.add_comm y x] using this hy hyd hx hxd hxy.symm (by omega)
  have e : x+(y+d) = s := by
    by_cases h : x+d ≤ y
    · apply hs x hx (y+d) hyd (x+d) hxd y hy (by omega) h (by omega)
      intro eq
      have eq' := congrArg Prod.fst eq
      simp only at eq'
      omega
    · exact hs x hx (y+d) hyd y hy (x+d) hxd (by omega) (by omega) (by omega)
        (fun eq => hxy (congrArg Prod.fst eq))
  omega

private lemma bounded_diff {A : Finset ℕ} {d : ℕ}
    (hE : (∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s)) (hd : 0 < d) :
    (A.filter fun x => x+d ∈ A).card ≤ 2 := by
  obtain ⟨s,hs⟩ := hE
  let T := A.filter fun x => x+d ∈ A
  change T.card ≤ 2
  by_cases h : T.card ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have eqn {a b} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) : a+b+d = s := by
    exact collision hs hd (mem_filter.mp ha).1 (mem_filter.mp ha).2
      (mem_filter.mp hb).1 (mem_filter.mp hb).2 hne
  have sub : T ⊆ {x,y} := by
    intro z hz
    by_cases e : z=x
    · simp [e]
    · have := eqn hx hy hxy
      have := eqn hx hz (Ne.symm e)
      simp [show z=y by omega]
  exact (card_le_card sub).trans card_le_two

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

theorem pack (A S : Finset ℕ) (t : ℕ)
    (hs : ∀ i ∈ range t, ∀ a ∈ A, a+i ∈ S)
    (hdiff : ∀ d : ℕ, 0<d → (A.filter fun a => a+d ∈ A).card ≤ 2) :
    (t*A.card)^2 ≤ S.card*(t*(A.card+2*t)) := by
  let I := range t
  let F (i n : ℕ) := ∑ a ∈ A, if n=a+i then (1:ℕ) else 0
  have total : ∑ n ∈ S, ∑ i ∈ I, F i n = t*A.card := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i ∈ I, A.card := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simpa [F] using shift_sum A S (fun _ => 1) (fun _ => 1) i (hs i hi)
      _ = _ := by simp [I]
  have diag {i : ℕ} (hi : i ∈ I) : ∑ n ∈ S, F i n * F i n = A.card := by
    simpa [F] using row_overlap A S (fun _ => 1) i i le_rfl (hs _ hi)
  have off {i j : ℕ} (hj : j ∈ I) (lt : i<j) : ∑ n ∈ S, F j n * F i n ≤ 2 := by
    have e := row_overlap A S (fun _ => 1) i j lt.le (hs _ hj)
    simpa [F] using e.le.trans (by simpa using hdiff (j-i) (by omega))
  have overlap (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      ∑ n ∈ S, F i n * F j n ≤ 2 + if j=i then A.card else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne', Nat.add_zero]
      simpa only [Nat.mul_comm] using off hj h
    · simp [diag hi]
    · simpa [h.ne] using off hi h
  have energy : ∑ n ∈ S, (∑ i ∈ I, F i n)^2 ≤ t*(A.card+2*t) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ S, F i n * F j n := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (s := S) (t := I)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm (s := S) (t := I)]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => Nat.mul_comm _ _
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, (2 + if j=i then A.card else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum (overlap i hi)
      _ = ∑ _i ∈ I, (A.card+2*t) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [Finset.sum_add_distrib, hi, I, add_comm, mul_comm]
      _ = _ := by simp [I]
  rw [← total]
  exact sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left S.card energy)
end Translates864

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R1_H2_R1.H1 := by
  intro A S t hE hs
  exact Translates864.pack A S t hs (fun _ => Translates864.bounded_diff hE)
