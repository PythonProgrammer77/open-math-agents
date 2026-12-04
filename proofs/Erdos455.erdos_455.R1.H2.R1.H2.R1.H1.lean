import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1_H2_R1
import Mathlib

/-! An arithmetic progression of primes of length at least twice a prime p
must have difference divisible by p. Two different multiples of p would
otherwise occur in the progression. -/

namespace Gaps455

theorem prime_run {a d p : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : ∀ i < 2*p, (a+i*d).Prime) : p ∣ d := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra bad
  have hdz : (d : ZMod p) ≠ 0 := fun e => bad ((ZMod.natCast_eq_zero_iff d p).mp e)
  let t : ZMod p := -(a : ZMod p) / (d : ZMod p)
  have ht : t.val < p := ZMod.val_lt t
  have hz : (a+t.val*d : ℕ) % p = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hdz, add_neg_cancel]
  have h1 := Nat.dvd_of_mod_eq_zero hz
  have h2 : p ∣ a+(t.val+p)*d := by
    rw [Nat.add_mul,← Nat.add_assoc]
    exact dvd_add h1 (dvd_mul_right _ _)
  have e1 := (Nat.prime_dvd_prime_iff_eq hp (h t.val (by omega))).mp h1
  have e2 := (Nat.prime_dvd_prime_iff_eq hp (h (t.val+p) (by omega))).mp h2
  have pos := Nat.mul_pos hp.pos hd
  rw [Nat.add_mul] at e2
  omega


open Finset

/-- Nondecreasing gaps place every occurrence of one value on a single plateau. -/
theorem fiber_dvd {q : ℕ → ℕ} (hq : StrictMono q) (prime : ∀ i, (q i).Prime)
    (inc : Monotone (fun i => q (i+1)-q i)) (T : Finset ℕ) {v p : ℕ}
    (same : ∀ i ∈ T, q (i+1)-q i=v) (hp : p.Prime) (long : 2*p ≤ T.card) : p ∣ v := by
  have pos := hp.pos
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  let lo := T.min' nonempty
  let hi := T.max' nonempty
  have hlow : lo ∈ T := min'_mem _ _
  have hhigh : hi ∈ T := max'_mem _ _
  have sub : T ⊆ Icc lo hi := fun x hx => mem_Icc.mpr ⟨min'_le T x hx,le_max' T x hx⟩
  have nh := card_le_card sub
  rw [Nat.card_Icc] at nh
  have vpos : 0 < v := by
    have h0 := same lo hlow
    have h1 : q lo < q (lo+1) := hq (Nat.lt_succ_self lo)
    omega
  have plateau (z : ℕ) (hz0 : lo≤z) (hz1 : z≤hi) : q (z+1)-q z=v :=
    le_antisymm ((inc hz1).trans (same hi hhigh).le) ((same lo hlow).symm.le.trans (inc hz0))
  have vals (k : ℕ) (hk : lo+k ≤ hi+1) : q (lo+k)=q lo+k*v := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have step := plateau (lo+k) (by omega) (by omega)
      have rise : q (lo+k) ≤ q (lo+k+1) := hq.monotone (by omega)
      rw [Nat.succ_mul]
      change q (lo+k+1) = q lo+(k*v+v)
      omega
  apply prime_run hp vpos
  intro k hk
  rw [← vals k (by omega)]
  exact prime _


/-- Two distinct Bertrand primes divide every gap value of multiplicity at least 8k. -/
theorem count_long {q : ℕ → ℕ} (hq : StrictMono q) (prime : ∀ i, (q i).Prime)
    (inc : Monotone (fun i => q (i+1)-q i)) (I : Finset ℕ) (D k : ℕ) (hk : 0<k)
    (small : ∀ i ∈ I, q (i+1)-q i ≤ D) :
    let gap := fun i => q (i+1)-q i
    let V := I.image gap
    let F := fun v => (I.filter fun i => gap i=v).card
    (V.filter fun v => 8*k ≤ F v).card * (k*(k+1)) ≤ D := by
  let gap := fun i => q (i+1)-q i
  let V := I.image gap
  let F := fun v => (I.filter fun i => gap i=v).card
  let T := V.filter fun v => 8*k ≤ F v
  change T.card*(k*(k+1)) ≤ D
  obtain ⟨p,hp,hkp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  obtain ⟨r,hr,hr2,hr4⟩ := Nat.exists_prime_lt_and_le_two_mul (2*k) (by omega)
  have cop := (Nat.coprime_primes hp hr).mpr (show p≠r by omega)
  have sub : T ⊆ (range (D+1)).filter (fun v => v≠0 ∧ p*r ∣ v) := by
    intro v hv
    obtain ⟨hvV,hvF⟩ := mem_filter.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hvV
    have hdvd (P : ℕ) (hP : P.Prime) (h2 : 2*P≤8*k) : P ∣ gap i := by
      apply fiber_dvd hq prime inc (I.filter fun j => gap j=gap i)
        (fun _ hj => (mem_filter.mp hj).2) hP (h2.trans hvF)
    have hpos : 0 < gap i := Nat.sub_pos_iff_lt.mpr (hq (Nat.lt_succ_self i))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small i hi)),hpos.ne',
      cop.mul_dvd_of_dvd_of_dvd (hdvd p hp (by omega)) (hdvd r hr (by omega))⟩
  have hcard := card_le_card sub
  rw [Nat.card_multiples'] at hcard
  have product : k*(k+1) ≤ p*r := Nat.mul_le_mul hkp.le (by omega)
  exact (Nat.mul_le_mul hcard product).trans (Nat.div_mul_le_self D (p*r))



/-- Count the levels below the multiplicity of one gap value. -/
theorem count_levels (w b M : ℕ) (hw : w ≤ M) :
    w ≤ 8*b + 8*((Ico b (M+1)).filter fun k => 8*k≤w).card := by
  have sub : Ico b (w/8+1) ⊆ (Ico b (M+1)).filter fun k => 8*k≤w := by
    intro k hk
    obtain ⟨hb,hi⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hb,by omega⟩,by omega⟩
  have hc := card_le_card sub
  rw [Nat.card_Ico] at hc
  omega

/-- Sum the tail estimate by telescoping D/k - D/(k+1). -/
theorem telescope (f : ℕ → ℕ) (D b M : ℕ) (hb : 0<b)
    (tail : ∀ k, 0<k → f k*(k*(k+1))≤D) :
    b*(∑ k ∈ Ico b (M+1), f k) ≤ D := by
  have step (k : ℕ) (hk : 0<k) :
      (f k : ℚ) ≤ (D:ℚ)/k - (D:ℚ)/((k:ℚ)+1) := by
    have hq : (0:ℚ)<k := by exact_mod_cast hk
    have hp : (0:ℚ)<(k:ℚ)+1 := by positivity
    have eq : (D:ℚ)/k - (D:ℚ)/((k:ℚ)+1) = (D:ℚ)/((k:ℚ)*((k:ℚ)+1)) := by
      field_simp
      ring
    rw [eq]
    apply (le_div_iff₀ (mul_pos hq hp)).mpr
    exact_mod_cast tail k hk
  have sum_bound (n : ℕ) (hn : b≤n) : (∑ k ∈ Ico b n, (f k:ℚ)) ≤ (D:ℚ)/b-(D:ℚ)/n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn]
      push_cast
      linarith [step n (hb.trans_le hn)]
  by_cases hn : b ≤ M+1
  · have bound := (sum_bound (M+1) hn).trans (sub_le_self _ (by positivity))
    have hq : (0:ℚ)<b := by exact_mod_cast hb
    have lower := (le_div_iff₀ hq).mp bound
    rw [mul_comm] at lower
    exact_mod_cast lower
  · simp [Finset.Ico_eq_empty_of_le (by omega : M+1≤b)]

/-- Sum the fiber sizes over distinct gaps and interchange the two finite sums. -/
theorem mass_bound {q : ℕ → ℕ} (hq : StrictMono q) (prime : ∀ i, (q i).Prime)
    (inc : Monotone (fun i => q (i+1)-q i)) (I : Finset ℕ) (D b : ℕ) (hb : 0<b)
    (small : ∀ i ∈ I, q (i+1)-q i ≤ D) :
    b*I.card ≤ 8*b^2*(I.image (fun i => q (i+1)-q i)).card+8*D := by
  let gap := fun i => q (i+1)-q i
  let V := I.image gap
  let F := fun v => (I.filter fun i => gap i=v).card
  let L := Ico b (I.card+1)
  let B := fun k => (V.filter fun v => 8*k ≤ F v).card
  let C := fun v => (L.filter fun k => 8*k ≤ F v).card
  have eq_mass : I.card = ∑ v ∈ V, F v := card_eq_sum_card_image gap I
  have eq_total : (∑ v ∈ V, C v) = ∑ k ∈ L, B k := by
    simp only [C, B, card_filter]
    rw [sum_comm]
  have mass : I.card ≤ 8*b*V.card + 8*∑ k ∈ L, B k := by
    calc
      I.card = ∑ v ∈ V, F v := eq_mass
      _ ≤ ∑ v ∈ V, (8*b+8*C v) := by
        apply sum_le_sum
        intro v _
        exact count_levels (F v) b I.card (Finset.card_filter_le _ _)
      _ = 8*b*V.card + 8*∑ k ∈ L, B k := by
        have const : (∑ _v ∈ V, 8*b) = 8*b*V.card := by simp [mul_comm]
        rw [sum_add_distrib, const, ← mul_sum, eq_total]
  have levels : b*(∑ k ∈ L, B k) ≤ D :=
    telescope B D b I.card hb (fun k hk => count_long hq prime inc I D k hk small)
  change b*I.card ≤ 8*b^2*V.card+8*D
  nlinarith only [Nat.mul_le_mul_left b mass, Nat.mul_le_mul_left 8 levels]

end Gaps455

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H2_R1_H2_R1.H1 := by
  intro q hq h I D b hb small
  exact Gaps455.mass_bound hq (fun n => (h n).1)
    (monotone_nat_of_le_succ (fun n => (h n).2)) I D b hb small
