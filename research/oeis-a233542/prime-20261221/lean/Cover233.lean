import Clean233

/-! Explicit bounds for simultaneous exclusion of all proper powers.
A bounds (x+1)/p in the cube case, H bounds fifth roots, D bounds τ. -/
namespace Sun233.Large

def caps (B x : ℕ) := if x ≤ B then (x+1).divisors else ∅

def cubes (A B : ℕ) :=
  (Finset.Icc 1 A).biUnion fun a =>
    (caps B ((a-1)^3)).biUnion fun d => caps B ((a*(d+1)-1)^3)

def high (H B : ℕ) :=
  (Finset.Icc 1 H).biUnion fun x =>
    (Finset.Icc 1 (Nat.log 2 B)).biUnion fun r => caps B (x^r)

theorem caps_mem {k x B : ℕ} (hx : x ≤ B) (hd : k ∣ x+1) : k ∈ caps B x := by
  rw [caps,if_pos hx]
  exact Nat.mem_divisors.mpr ⟨hd,by omega⟩

theorem caps_card {B D : ℕ} (tau : ∀ x : ℕ, x ≤ B → (x+1).divisors.card ≤ D) (x : ℕ) :
    (caps B x).card ≤ D := by
  unfold caps
  split
  · exact tau x ‹_›
  · simp

theorem cubes_card {B D : ℕ} (tau : ∀ x : ℕ, x ≤ B → (x+1).divisors.card ≤ D) (A : ℕ) :
    (cubes A B).card ≤ A*D^2 := by
  unfold cubes
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ (D*D) ?_)
  · simp [Nat.card_Icc,sq]
  intro a _
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ D (fun d _ => caps_card tau _))
  exact Nat.mul_le_mul_right _ (caps_card tau _)

theorem high_card {B D : ℕ} (tau : ∀ x : ℕ, x ≤ B → (x+1).divisors.card ≤ D) (H : ℕ) :
    (high H B).card ≤ H*(Nat.log 2 B*D) := by
  unfold high
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ (Nat.log 2 B*D) ?_)
  · simp [Nat.card_Icc]
  intro x _
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ D (fun r _ => caps_card tau _))
  simp [Nat.card_Icc]

theorem exceptional_mem {B P A H k : ℕ} (hA : B < ((A+1)*(P+1)-1)^3)
    (hH : B < (H+1)^5) (he : exceptional P B k) : k ∈ cubes A B ∪ high H B := by
  rcases he with ⟨a,p,ha,hp,hlt,_,hd,hb,hk⟩|⟨x,r,hx,hr,hlog,hb,hk⟩
  · have hal : a ≤ A := by
      by_contra! he
      exact hA.not_ge ((Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul he hlt) 1) 3).trans hb)
    have had : (a-1)^3 ≤ B :=
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right a hp.pos) 1) 3).trans hb
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha,hal⟩,?_⟩
    refine Finset.mem_biUnion.mpr ⟨p-1,caps_mem had hd,?_⟩
    rw [Nat.sub_add_cancel hp.pos]
    exact caps_mem hb hk
  · have hxl : x ≤ H := by
      by_contra! he
      exact hH.not_ge ((Nat.pow_le_pow_left he 5).trans
        ((Nat.pow_le_pow_right (by omega : 0 < x) hr).trans hb))
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨x,Finset.mem_Icc.mpr ⟨by omega,hxl⟩,?_⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega,hlog⟩,caps_mem hb hk⟩

theorem uniform_clean {B P A H D : ℕ} (hA : B < ((A+1)*(P+1)-1)^3) (hH : B < (H+1)^5)
    (tau : ∀ x : ℕ, x ≤ B → (x+1).divisors.card ≤ D) :
    ∃ E : Finset ℕ, E.card ≤ A*D^2 + H*(Nat.log 2 B*D) ∧
    ∀ k m p : ℕ, 0 < k → 0 < m → p.Prime → p%12 = 5 → P < p → p ∣ k →
      value k m ≤ B → k ∉ E → ∀ x r : ℕ, 2 ≤ x → 2 ≤ r → value k m ≠ x^r := by
  refine ⟨cubes A B ∪ high H B, (Finset.card_union_le _ _).trans
    (Nat.add_le_add (cubes_card tau A) (high_card tau H)), ?_⟩
  intro k m p hk hm hp hres hP hd hb hE x r hx hr hf
  exact hE (exceptional_mem hA hH (cover hp hP (by omega) (by omega) hk hm hd hb hx hr hf))

end Sun233.Large
#print axioms Sun233.Large.uniform_clean
