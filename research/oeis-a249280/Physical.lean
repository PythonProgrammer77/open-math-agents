import Columns
namespace DecimalBoundary
open OMA.S_oeis_a249280
def sig (a b : List ℕ) := a.zipWith (·+·) b
def sums (n : ℕ) := sig (Nat.digits 10 n) (Nat.digits 10 n).reverse
def finalCarry (c : ℕ) := if c = 0 then ([] : List ℕ) else [c]
def normalized (s : List ℕ) := narrow 0 s ++ finalCarry (carry 0 s)

@[simp] theorem len_sig (a b : List ℕ) : (sig a b).length = min a.length b.length := by simp [sig]
theorem revAdd_value (n : ℕ) : revAdd n = Nat.ofDigits 10 (sums n) := by
  have h := @Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq 10 (Nat.digits 10 n)
    (Nat.digits 10 n).reverse (by simp)
  simpa [revAdd, sums, sig, Nat.ofDigits_digits] using h

theorem symm_sums (n : ℕ) : (sums n).reverse = sums n := by
  unfold sums sig
  rw [List.reverse_zipWith (by simp), List.reverse_reverse, List.zipWith_comm_of_comm Nat.add_comm]

theorem normalized_value (s : List ℕ) : Nat.ofDigits 10 (normalized s) = Nat.ofDigits 10 s := by
  rw [normalized, Nat.ofDigits_append, narrow_length]
  by_cases h : carry 0 s = 0 <;> simpa [finalCarry, h, Nat.ofDigits] using numeric_narrow 0 s

theorem narrow_small (s : List ℕ) (c : ℕ) : ∀ a ∈ narrow c s, a < 10 := by
  induction s generalizing c with
  | nil => simp [narrow]
  | cons a s ih =>
    simp only [narrow, List.mem_cons, forall_eq_or_imp]
    exact ⟨Nat.mod_lt _ (by decide), ih _⟩

theorem carry_small (s : List ℕ) (hc : c ≤ 1) (hs : ∀ v ∈ s, v ≤ 18) : carry c s ≤ 1 := by
  induction s generalizing c with
  | nil => exact hc
  | cons a s ih =>
    rw [carry]
    exact ih (by have := hs a (by simp); omega) (fun v hv => hs v (by simp [hv]))

theorem normalized_canonical (xs : List ℕ) (a : ℕ) (ha : 0 < a)
    (hs : ∀ v ∈ xs ++ [a], v ≤ 18) :
    Nat.digits 10 (Nat.ofDigits 10 (xs ++ [a])) = normalized (xs ++ [a]) := by
  have hc := carry_small xs (c:=0) (by decide) (fun v hv => hs v (by simp [hv]))
  have he := hs a (by simp)
  rw [← normalized_value (xs ++ [a])]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro v hv
    simp only [normalized, List.mem_append] at hv
    rcases hv with h | h
    · exact narrow_small _ _ _ h
    · have hb := carry_small (xs ++ [a]) (c:=0) (by decide) hs
      unfold finalCarry at h
      split at h <;> simp_all <;> omega
  · intro h
    simp only [normalized, narrow_append, carry_append, narrow, carry, List.append_nil,
      finalCarry] at *
    split <;> simp_all <;> omega

theorem sig_bound {xs ys : List ℕ} (hx : ∀ v ∈ xs, v < 10) (hy : ∀ v ∈ ys, v < 10) :
    ∀ v ∈ sig xs ys, v ≤ 18 := by
  induction xs generalizing ys with
  | nil => simp [sig]
  | cons a xs ih =>
    cases ys with
    | nil => simp [sig]
    | cons b ys =>
      change ∀ v ∈ (a+b) :: sig xs ys, v ≤ 18
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by have := hx a (by simp); have := hy b (by simp); omega,
        ih (fun _ h => hx _ (by simp [h])) (fun _ h => hy _ (by simp [h]))⟩

theorem sums_pos_head {n : ℕ} (hn : 0 < n) : ∃ a t, sums n = a::t ∧ 0 < a := by
  let ds := Nat.digits 10 n
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  let b := ds.getLast hne
  have hb : b ≠ 0 := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hrev : ds.reverse = b :: ds.dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    simp [b]
  change ∃ a t, ds.zipWith (·+·) ds.reverse = a::t ∧ 0 < a
  rw [hrev]
  obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  exact ⟨_,_,rfl,by change 0 < x + b; omega⟩

theorem actual_digits {n : ℕ} (hn : 0 < n) :
    Nat.digits 10 (revAdd n) = normalized (sums n) := by
  obtain ⟨a,t,ha,hp⟩ := sums_pos_head hn
  have h : sums n = t.reverse ++ [a] := by rw [← symm_sums n, ha]; simp
  have b : ∀ v ∈ sums n, v ≤ 18 :=
    sig_bound (fun _ hv => Nat.digits_lt_base (by decide) hv)
      (fun _ hv => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hv))
  rw [revAdd_value, h]
  exact normalized_canonical _ _ hp (h ▸ b)

#print axioms actual_digits
end DecimalBoundary
