import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R1

-- Credit: @PythonProgrammer77

/-! The one-position identity is from @BulletproofXXII's Lean proof of
Erdős–Lacampagne–Selfridge's Lemma 2 in Erdos1093.erdos_1093.parts.i.R1.H2.R1.
The proof below extracts the quotient, removes the common factors at every
position, and multiplies the resulting identities to certify the exact test. -/

private def quota (k i : ℕ) : ℕ := k * (k - 1).choose i

private theorem marked_binomial (n k i : ℕ) (hi : i < k) :
    n.choose k * quota k i =
      (n - i) * (n.choose i * (n - i - 1).choose (k - i - 1)) := by
  have left := Nat.choose_mul_succ_eq (k - 1) i
  rw [show k - 1 + 1 = k by omega] at left
  have right := Nat.choose_mul (n := n - i) (k := k - i) (s := 1) (by omega)
  simp only [Nat.choose_one_right] at right
  calc
    n.choose k * quota k i = n.choose k * (k.choose i * (k - i)) := by
      unfold quota
      rw [← left, Nat.mul_comm k]
    _ = (n.choose i * (n - i).choose (k - i)) * (k - i) := by
      rw [← Nat.mul_assoc, Nat.choose_mul hi.le]
    _ = n.choose i * ((n - i) * (n - i - 1).choose (k - i - 1)) := by
      rw [Nat.mul_assoc, right]
    _ = _ := by ring


private theorem single_factorial (k i : ℕ) (hi : i < k) :
    quota k i * (i.factorial * (k-i-1).factorial) = k.factorial := by
  have hc := Nat.choose_mul_factorial_mul_factorial (n := k-1) (k := i) (by omega)
  rw [show k-1-i = k-i-1 by omega] at hc
  calc
    _ = k * (((k-1).choose i * i.factorial) * (k-i-1).factorial) := by unfold quota; ring
    _ = k.factorial := by rw [hc]; simpa only [show k-1+1=k by omega] using (Nat.factorial_succ (k-1)).symm


private theorem quota_dvd {k i : ℕ} (hi : i<k) : quota k i ∣ k.factorial :=
  ⟨i.factorial * (k-i-1).factorial, (single_factorial k i hi).symm⟩

private theorem cancels_from_mark {x C Q : ℕ} (hx : 0<x) (hd : x ∣ C*Q) :
    x / x.gcd Q ∣ C := by
  have hboth : x ∣ x.gcd Q * x.gcd C := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (mul_comm C Q ▸ hd)
  have hg := Nat.gcd_dvd_left x Q
  apply (Nat.div_dvd_iff_dvd_mul hg (Nat.gcd_pos_of_pos_left _ hx)).mpr
  exact hboth.trans (Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right x C))

private theorem marked_dvd (n k i : ℕ) (hi : i<k) :
    n-i ∣ n.choose k * quota k i :=
  (marked_binomial n k i hi) ▸ dvd_mul_right _ _

private theorem anchor (n k : ℕ) (hk : 0<k) (hkn : k ≤ n/k)
    (hr : n/k < (n.choose k).minFac) :
    n/k ∣ (k-1).choose (n%k) := by
  have hkC := (Nat.coprime_of_lt_minFac hk.ne' (hkn.trans_lt hr)).symm
  have hqC := (Nat.coprime_of_lt_minFac (by omega : n/k ≠ 0) hr).symm
  have hcop := hkC.mul_left hqC
  have he : n - n%k = k*(n/k) := by have := Nat.mod_add_div n k; omega
  have hm := marked_dvd n k (n%k) (Nat.mod_lt n hk)
  rw [he] at hm
  exact Nat.dvd_of_mul_dvd_mul_left hk (hcop.dvd_mul_left.mp hm)

private theorem factorial_coprime {n k : ℕ} (hr : k < (n.choose k).minFac) :
    k.factorial.Coprime (n.choose k) := by
  apply Nat.coprime_of_dvd
  intro p hp hf hC
  exact (hp.dvd_factorial.mp hf).not_gt (hr.trans_le (Nat.minFac_le_of_dvd hp.two_le hC))

private theorem small_or_prime {L C q n : ℕ} (hL : 0<L) (hd : L ∣ C)
    (hr : q < C.minFac) (hLn : L ≤ n) (hcap : n < (q+1)^2) :
    L = 1 ∨ L.Prime ∧ q < L := by
  by_cases h1 : L=1
  · exact Or.inl h1
  right
  have hp := Nat.minFac_prime h1
  have hq := hr.trans_le (Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd L).trans hd))
  have hprime : L.Prime := by
    by_contra hn
    have hx := Nat.minFac_sq_le_self hL hn
    have hpow := Nat.pow_le_pow_left (show q+1 ≤ L.minFac by omega) 2
    omega
  exact ⟨hprime, by simpa [hprime.minFac_eq] using hq⟩

private theorem certificate (n k : ℕ) (hk : 0<k) (h2 : 2*k≤n) (hksq : k*k≤n) :
    let q := n/k
    let G := fun i => (n-i).gcd (quota k i)
    let L := fun i => (n-i)/G i
    q < (n.choose k).minFac ↔ q ∣ (k-1).choose (n%k) ∧
      (∏ i ∈ Finset.range k, G i) = k.factorial ∧
      ∀ i < k, L i = 1 ∨ (L i).Prime ∧ q < L i := by
  let q := n/k
  let G := fun i => (n-i).gcd (quota k i)
  let L := fun i => (n-i)/G i
  have hq : k ≤ q := (Nat.le_div_iff_mul_le hk).mpr hksq
  have hx {i : ℕ} (hi : i<k) : 0<n-i := by omega
  have hg {i : ℕ} (hi : i<k) : 0<G i := Nat.gcd_pos_of_pos_left _ (hx hi)
  have hgx (i : ℕ) : G i ∣ n-i := Nat.gcd_dvd_left _ _
  have hlC {i : ℕ} (hi : i<k) : L i ∣ n.choose k :=
    cancels_from_mark (hx hi) (marked_dvd n k i hi)
  have hsplit : (∏ i ∈ Finset.range k, G i) * (∏ i ∈ Finset.range k, L i) =
      k.factorial * n.choose k := by
    rw [← Finset.prod_mul_distrib,← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range]
    exact Finset.prod_congr rfl (fun i _ => Nat.mul_div_cancel' (hgx i))
  constructor
  · intro hr
    have hc := factorial_coprime (hq.trans_lt hr)
    have hGC : (∏ i ∈ Finset.range k, G i).Coprime (n.choose k) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro i hi
      exact hc.of_dvd_left ((Nat.gcd_dvd_right _ _).trans (quota_dvd (Finset.mem_range.mp hi)))
    have hLf : k.factorial.Coprime (∏ i ∈ Finset.range k, L i) :=
      Nat.coprime_prod_right_iff.mpr (fun _ hi => hc.of_dvd_right (hlC (Finset.mem_range.mp hi)))
    have hGf : (∏ i ∈ Finset.range k, G i) = k.factorial := by
      apply Nat.dvd_antisymm
      · apply hGC.dvd_of_dvd_mul_right
        rw [← hsplit]
        exact dvd_mul_right _ _
      · apply hLf.dvd_of_dvd_mul_right
        rw [hsplit]
        exact dvd_mul_right _ _
    refine ⟨anchor n k hk hq hr,hGf,?_⟩
    intro i hi
    have hLpos : 0<L i := Nat.div_pos (Nat.le_of_dvd (hx hi) (hgx i)) (hg hi)
    have hLn : L i ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hcap : n < (q+1)^2 := by
      have hb : n < k*(q+1) := Nat.lt_mul_div_succ n hk
      rw [pow_two]
      exact hb.trans_le (Nat.mul_le_mul_right _ (by omega))
    exact small_or_prime hLpos (hlC hi) hr hLn hcap
  · rintro ⟨_,hG,hL⟩
    change (∏ i ∈ Finset.range k, G i) = k.factorial at hG
    rw [hG] at hsplit
    have he := Nat.eq_of_mul_eq_mul_left k.factorial_pos hsplit
    have hC : n.choose k ≠ 1 := by
      intro hone
      have h := Nat.choose_eq_one_iff.mp hone
      omega
    have hp := Nat.minFac_prime hC
    have hdiv : (n.choose k).minFac ∣ ∏ i ∈ Finset.range k, L i := calc
      (n.choose k).minFac ∣ n.choose k := Nat.minFac_dvd _
      _ = ∏ i ∈ Finset.range k, L i := he.symm
    obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff L).mp hdiv
    rcases hL i (Finset.mem_range.mp hi) with h | ⟨hpi,hlarge⟩
    · change L i = 1 at h
      rw [h] at hd
      exact (hp.not_dvd_one hd).elim
    · exact ((Nat.dvd_prime hpi).mp hd).elim (fun h => (hp.ne_one h).elim) (fun h => h ▸ hlarge)


theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R1.H1 := by
  intro n k hk htwo hsquare
  exact certificate n k hk htwo hsquare
