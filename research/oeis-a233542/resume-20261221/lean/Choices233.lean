import OMAStatements.S_oeis_a233542

/-! Independent choices of primes with prescribed odd parts of their predecessors.
This supplies odd factors for the exact family in A233542. -/

namespace Sun233

abbrev Rows := List (ℕ × List ℕ)

def GoodRows : Rows → Prop
  | [] => True
  | (u,rs) :: rows =>
    Odd u ∧ u ∉ rows.map Prod.fst ∧ rs.Nodup ∧
    (∀ r ∈ rs, 0 < r ∧ Nat.Prime (2^r * u + 1)) ∧ GoodRows rows

def oddPart (rows : Rows) := (rows.map Prod.fst).prod
def exponentCap (rows : Rows) := (rows.map (fun row => row.2.foldr max 0)).sum
def ways (rows : Rows) := (rows.map (fun row => row.2.length)).prod

/-- An odd factor and its power of two can be recovered independently. -/
theorem unique_odd_mul {u v r s : ℕ} (hu : Odd u) (hv : Odd v)
    (he : 2^r * u = 2^s * v) : r = s ∧ u = v := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero =>
      simp only [pow_zero, one_mul] at he
      exact ⟨rfl, he⟩
    | succ s =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at he
      exact (hu.not_two_dvd_nat ⟨_, he⟩).elim
  | succ r ih =>
    cases s with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at he
      exact (hv.not_two_dvd_nat ⟨_, he.symm⟩).elim
    | succ s =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at he
      obtain ⟨hrs, huv⟩ := ih (Nat.mul_left_cancel (by decide : 0 < 2) he)
      exact ⟨congrArg Nat.succ hrs, huv⟩

private lemma le_fold_max {r : ℕ} {rs : List ℕ} (hr : r ∈ rs) :
    r ≤ rs.foldr max 0 := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hr with h | h
    · subst a
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- A prime from a fresh row cannot divide a product made from the old rows. -/
private def Avoids (rows : Rows) (d : ℕ) : Prop :=
  ∀ u r : ℕ, Odd u → u ∉ rows.map Prod.fst → Nat.Prime (2^r*u+1) → ¬ (2^r*u+1) ∣ d

private theorem choices_aux (rows : Rows) (hg : GoodRows rows) :
    ∃ ds : Finset ℕ, ds.card = ways rows ∧
      ∀ d ∈ ds, Odd d ∧ (∃ s ≤ exponentCap rows, d.totient = 2^s * oddPart rows) ∧
        Avoids rows d := by
  induction rows with
  | nil =>
    refine ⟨{1}, by simp [ways], ?_⟩
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    refine ⟨by simp, ⟨0, Nat.zero_le _, by simp [oddPart]⟩, ?_⟩
    intro u r _ _ hp
    exact hp.not_dvd_one
  | cons row rows ih =>
    obtain ⟨u, rs⟩ := row
    rw [GoodRows] at hg
    obtain ⟨hu, hnew, hnodup, hprime, htail⟩ := hg
    obtain ⟨ds, hcard, hds⟩ := ih htail
    let pairs := rs.toFinset ×ˢ ds
    let f : ℕ × ℕ → ℕ := fun p => (2^p.1*u+1)*p.2
    have hinj : Set.InjOn f (↑pairs : Set (ℕ × ℕ)) := by
      rintro ⟨r,d⟩ hrd ⟨s,e⟩ hse he
      obtain ⟨hr, _⟩ := Finset.mem_product.mp hrd
      obtain ⟨hs, he'⟩ := Finset.mem_product.mp hse
      have hp : Nat.Prime (2^r*u+1) := (hprime r (List.mem_toFinset.mp hr)).2
      have hq : Nat.Prime (2^s*u+1) := (hprime s (List.mem_toFinset.mp hs)).2
      have hne : ¬ (2^r*u+1) ∣ e := (hds e he').2.2 u r hu hnew hp
      change (2^r*u+1)*d = (2^s*u+1)*e at he
      have hdvd : (2^r*u+1) ∣ (2^s*u+1)*e := by rw [← he]; exact dvd_mul_right _ _
      have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp
        ((hp.dvd_mul.mp hdvd).resolve_right hne)
      have hrs := (unique_odd_mul hu hu (Nat.add_right_cancel heq)).1
      subst s
      exact Prod.ext rfl (Nat.mul_left_cancel hp.pos he)
    refine ⟨pairs.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj]
      unfold pairs
      rw [Finset.card_product, List.toFinset_card_of_nodup hnodup, hcard]
      simp [ways]
    intro a ha
    obtain ⟨⟨r,d⟩, hrd, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hr, hd⟩ := Finset.mem_product.mp hrd
    have hr' : r ∈ rs := List.mem_toFinset.mp hr
    obtain ⟨hrpos, hp⟩ := hprime r hr'
    obtain ⟨hod, ⟨s, hs, hphi⟩, hav⟩ := hds d hd
    have hc := hp.coprime_iff_not_dvd.mpr (hav u r hu hnew hp)
    have hop : Odd (2^r*u+1) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      rw [pow_succ', mul_assoc]
      exact (even_iff_two_dvd.mpr (dvd_mul_right _ _)).add_one
    refine ⟨hop.mul hod, ⟨r+s, ?_, ?_⟩, ?_⟩
    · simp only [exponentCap, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (le_fold_max hr') hs
    · change ((2^r*u+1)*d).totient = _
      rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.add_sub_cancel, hphi, pow_add]
      simp only [oddPart, List.map_cons, List.prod_cons]
      ring
    intro v j hv hnot hq hdvd
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rcases hq.dvd_mul.mp hdvd with hdiv | hdiv
    · have h := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
      exact hnot.1 (unique_odd_mul hv hu (Nat.add_right_cancel h)).2
    · exact hav v j hv hnot.2 hq hdiv

/-- One prime from each row yields the full product of the row lengths in distinct
odd integers. Their totients differ only by a controlled power of two. -/
theorem choices (rows : Rows) (hg : GoodRows rows) :
    ∃ ds : Finset ℕ, ds.card = ways rows ∧
      ∀ d ∈ ds, Odd d ∧ ∃ s ≤ exponentCap rows, d.totient = 2^s * oddPart rows := by
  obtain ⟨ds, hcard, hds⟩ := choices_aux rows hg
  exact ⟨ds, hcard, fun d hd => ⟨(hds d hd).1, (hds d hd).2.1⟩⟩

end Sun233

#print axioms Sun233.choices

