import OMAStatements.S_oeis_a233574
/-!
# Lei Zhou's balanced-ternary existence conjecture

Theorem `Zhou.cross_witness` represents each natural number as a difference
of two nonnegative balanced-ternary numbers from opposite reversal classes.
Theorem `Zhou.intended` proves the least-witness assertion for the author's
program at every input, its value at zero, and the printed strict assertion
for every positive input.

The last declaration repeats the accepted observation at zero for the
registered endpoint, from upstream proofs/oeis-a233574.lean at commit
6ea5db71ea043eabe7283ea852d2f6b0f584c407. The new theorems use only the
original mathematical definitions from the statement.
-/

namespace Zhou
open OMA.S_oeis_a233574

def wrap (lo hi : ℤ) (w : List ℤ) := lo :: (w ++ [hi])

theorem value_append_last (w : List ℤ) (d : ℤ) :
    value (w ++ [d]) = value w+3^w.length*d := by
  induction w with
  | nil => simp [value]
  | cons e w ih => simp [value,ih,pow_succ]; ring

theorem value_wrap (lo hi : ℤ) (w : List ℤ) :
    value (wrap lo hi w) = 3*value w+lo+3^(w.length+1)*hi := by
  rw [wrap,value,value_append_last,pow_succ]
  ring

theorem digits_wrap {w : List ℤ} (hw : digits w) {a b : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) : digits (wrap a b w) := by
  intro x hx
  simp only [wrap,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact ha
  · exact hw _ hx
  · exact hb

theorem value_bounds (w : List ℤ) (hw : digits w) :
    -(3:ℤ)^w.length < value w ∧ value w < 3^w.length := by
  induction w with
  | nil => norm_num [value]
  | cons e w ih =>
    have he := hw e (by simp)
    have hs := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,value,pow_succ]
    omega

theorem pal_wrap {w : List ℤ} (h : w.reverse=w) (e : ℤ) :
    (wrap e e w).reverse = wrap e e w := by
  simp [wrap,List.reverse_append,h]

theorem anti_wrap {w : List ℤ} (h : w.reverse=negate w) (e : ℤ) :
    (wrap (-e) e w).reverse = negate (wrap (-e) e w) := by
  simp [wrap,List.reverse_append,h,negate]

def sameSign (p a : ℤ) : Prop := (0 ≤ p ∧ 0 ≤ a) ∨ (p ≤ 0 ∧ a ≤ 0)

theorem common_sign {p a : List ℤ} (hp : digits p) (ha : digits a)
    (hs : sameSign (value p) (value a)) {e : ℤ} (he : -1 ≤ e ∧ e ≤ 1) :
    sameSign (value (wrap e e p)) (value (wrap (-e) e a)) := by
  obtain ⟨pL,pU⟩ := value_bounds p hp
  obtain ⟨aL,aU⟩ := value_bounds a ha
  simp only [value_wrap,pow_succ,sameSign] at hs ⊢
  obtain ⟨eL,eU⟩ := he
  interval_cases e <;> simp only [neg_neg,mul_neg,mul_one,mul_zero,neg_zero,add_zero] <;> omega

theorem diff_wrap {p a : List ℤ} (h : p.length=a.length) (e : ℤ) :
    value (wrap e e p)-value (wrap (-e) e a) = 3*(value p-value a)+2*e := by
  rw [value_wrap,value_wrap,h]
  ring

theorem neg_value (w : List ℤ) : value (negate w) = -value w := by
  induction w with
  | nil => simp [negate,value]
  | cons d w ih =>
    change -d+3*value (negate w) = -(d+3*value w)
    rw [ih]; ring

theorem neg_digits {w : List ℤ} (dw : digits w) : digits (negate w) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have := dw y hy
  omega

theorem negate_twice (w : List ℤ) : negate (negate w) = w := by
  simp [negate,List.map_map]

theorem reverse_neg (w : List ℤ) : (negate w).reverse=negate w.reverse := by
  simp [negate,List.map_reverse]
end Zhou

namespace Zhou
open OMA.S_oeis_a233574

structure Representation (n : ℤ) (p a : List ℤ) : Prop where
  length_eq : p.length=a.length
  pdigits : digits p
  adigits : digits a
  pal : p.reverse=p
  anti : a.reverse=negate a
  diff : value p-value a=n
  signs : sameSign (value p) (value a)

theorem grow {m : ℤ} {p a : List ℤ} (h : Representation m p a)
    (e : ℤ) (he : -1 ≤ e ∧ e ≤ 1) :
    Representation (3*m+2*e) (wrap e e p) (wrap (-e) e a) where
  length_eq := by simp [wrap,h.length_eq]
  pdigits := digits_wrap h.pdigits he he
  adigits := digits_wrap h.adigits (by omega) he
  pal := pal_wrap h.pal e
  anti := anti_wrap h.anti e
  diff := by rw [diff_wrap h.length_eq,h.diff]
  signs := common_sign h.pdigits h.adigits h.signs he

theorem smaller_digit {n : ℕ} (hn : 2 ≤ n) : ∃ m : ℕ, m<n ∧
    ∃ e : ℤ, (-1 ≤ e ∧ e ≤ 1) ∧ (n:ℤ)=3*m+2*e := by
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h | h | h
  · exact ⟨n/3,by omega,0,by norm_num,by omega⟩
  · exact ⟨n/3+1,by omega,-1,by norm_num,by omega⟩
  · exact ⟨n/3,by omega,1,by norm_num,by omega⟩

theorem represent (n : ℕ) : ∃ p a, Representation (n:ℤ) p a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases H : n<2
    · interval_cases n
      · exact ⟨[],[],by constructor <;> norm_num [digits,negate,value,sameSign]⟩
      · exact ⟨[1],[0],by constructor <;> norm_num [digits,negate,value,sameSign]⟩
    obtain ⟨m,hm,e,he,E⟩ := smaller_digit (by omega : 2 ≤ n)
    obtain ⟨p,a,hp⟩ := ih m hm
    exact ⟨_,_,E ▸ grow hp e he⟩

theorem pal_of_nonneg {w : List ℤ} (hd : digits w) (hr : w.reverse=w) (h : 0 ≤ value w) :
    palindrome (value w).toNat :=
  ⟨w,hd,hr,(Int.toNat_of_nonneg h).symm⟩

theorem anti_of_nonneg {w : List ℤ} (hd : digits w) (hr : w.reverse=negate w) (h : 0 ≤ value w) :
    antipalindrome (value w).toNat :=
  ⟨w,hd,hr,(Int.toNat_of_nonneg h).symm⟩

theorem flipped_pal {w : List ℤ} (hd : digits w) (hr : w.reverse=w) (h : value w ≤ 0) :
    palindrome (-value w).toNat := by
  have t := pal_of_nonneg (w:=negate w) (neg_digits hd) (by rw [reverse_neg,hr])
      (by rw [neg_value]; omega)
  simpa only [neg_value] using t

theorem flipped_anti {w : List ℤ} (hd : digits w) (hr : w.reverse=negate w) (h : value w ≤ 0) :
    antipalindrome (-value w).toNat := by
  have t := anti_of_nonneg (w:=negate w) (neg_digits hd) (by rw [reverse_neg,hr])
      (by rw [neg_value]; omega)
  simpa only [neg_value] using t

/-- Every natural number is a difference of two nonnegative numbers,
one of each symmetry class. The larger number is at least the target. -/
theorem cross_witness (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ cross n m := by
  obtain ⟨p,a,h⟩ := represent n
  have D := h.diff
  rcases h.signs with ⟨hp,ha⟩ | ⟨hp,ha⟩
  · have P := pal_of_nonneg h.pdigits h.pal hp
    have A := anti_of_nonneg h.adigits h.anti ha
    have mp := Int.toNat_of_nonneg hp
    have ma := Int.toNat_of_nonneg ha
    refine ⟨_,show n ≤ (value p).toNat by omega,Or.inl ⟨P,?_⟩⟩
    have ef : Nat.dist n (value p).toNat=(value a).toNat := by unfold Nat.dist; omega
    rwa [ef]
  · have P := flipped_pal h.pdigits h.pal hp
    have A := flipped_anti h.adigits h.anti ha
    have mp := Int.toNat_of_nonneg (neg_nonneg.mpr hp)
    have ma := Int.toNat_of_nonneg (neg_nonneg.mpr ha)
    refine ⟨_,show n ≤ (-value a).toNat by omega,Or.inr ⟨A,?_⟩⟩
    have ef : Nat.dist n (-value a).toNat=(-value p).toNat := by unfold Nat.dist; omega
    rwa [ef]

theorem least_candidate {W : ℕ → Prop} (h : ∃ m, W m) :
    ∃ a : ℕ, IsLeast {m : ℕ | W m} a :=
  ⟨_,Nat.sInf_mem h,fun _ hm => Nat.sInf_le hm⟩

theorem program_all (n : ℕ) : ∃ a : ℕ, IsLeast {a : ℕ | program n a} a := by
  obtain ⟨m,hm,hx⟩ := cross_witness n
  exact least_candidate ⟨m,by exact ⟨by omega,hx⟩⟩

theorem strict_positive {n : ℕ} (hn : 0<n) :
    ∃ a : ℕ, IsLeast {a : ℕ | printed n a} a := by
  obtain ⟨m,hm,hx⟩ := cross_witness n
  apply least_candidate
  refine ⟨m,?_⟩
  unfold printed
  refine ⟨by unfold Nat.dist; omega,?_⟩
  rcases hx with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact ⟨Or.inl h,Or.inr h'⟩
  · exact ⟨Or.inr h,Or.inl h'⟩

theorem program_zero : IsLeast {a : ℕ | program 0 a} 0 := by
  have p : palindrome 0 := ⟨[],by simp [digits],rfl,rfl⟩
  have a : antipalindrome 0 := ⟨[],by simp [digits],rfl,rfl⟩
  exact ⟨⟨le_rfl,Or.inl ⟨p,by simpa using a⟩⟩,fun _ _ => Nat.zero_le _⟩

theorem intended :
    (∀ n : ℕ, ∃ a : ℕ, IsLeast {a : ℕ | program n a} a) ∧
    IsLeast {a : ℕ | program 0 a} 0 ∧
    (∀ n : ℕ, 0<n → ∃ a : ℕ, IsLeast {a : ℕ | printed n a} a) :=
  ⟨program_all,program_zero,fun _ => strict_positive⟩
end Zhou

-- At n = 0 the required strict distance bound is impossible.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a233574.main) := by
  intro h
  obtain ⟨a, ha, _⟩ := h 0
  have impossible : Nat.dist 0 a < a := ha.1
  simpa [Nat.dist_zero_left] using impossible
