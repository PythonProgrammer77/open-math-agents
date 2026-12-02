import OMAReductions.R_Erdos104_erdos_104_R3

/-! Non-antipodal core extraction for the Erdős unit-circle problem.
The rich-center lemmas are adapted from @ehsanmok's R2.H1; the peeling
lemma is from @Oceanswave's R2.H2. The distance-two count bounds the
number of discarded centers before peeling.
-/
-- Credit: @PythonProgrammer77

open EuclideanGeometry
open scoped Classical

namespace OMA.E104R2H1

theorem three_centres {p q c1 c2 c : ℝ²} (hpq : p ≠ q) (h12 : c1 ≠ c2)
    (hp1 : dist p c1 = 1) (hq1 : dist q c1 = 1) (hp2 : dist p c2 = 1) (hq2 : dist q c2 = 1)
    (hp : dist p c = 1) (hq : dist q c = 1) : c = c1 ∨ c = c2 := by
  have hd : Module.finrank ℝ ℝ² = 2 := by simp
  exact eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd (r₁ := 1) (r₂ := 1) hpq h12
    (by rw [dist_comm]; exact hp1) (by rw [dist_comm]; exact hp2) (by rw [dist_comm]; exact hp)
    (by rw [dist_comm]; exact hq1) (by rw [dist_comm]; exact hq2) (by rw [dist_comm]; exact hq)

theorem pair_finite {p q : ℝ²} (hpq : p ≠ q) :
    {c : ℝ² | dist p c = 1 ∧ dist q c = 1}.Finite := by
  by_contra hinf
  have hnt := (Set.not_finite.mp hinf).nontrivial
  obtain ⟨c1, hc1, c2, hc2, h12⟩ := hnt
  obtain ⟨c, hc, hcn⟩ := ((Set.not_finite.mp hinf).sdiff (Set.toFinite {c1, c2})).nonempty
  rcases three_centres hpq h12 hc1.1 hc1.2 hc2.1 hc2.2 hc.1 hc.2 with h | h
  · exact hcn (by simp [h])
  · exact hcn (by simp [h])

theorem centres_finite (P : Finset ℝ²) :
    {c : ℝ² | 3 ≤ (P.filter (fun p => dist p c = 1)).card}.Finite := by
  apply Set.Finite.subset (Set.Finite.biUnion (P.offDiag.finite_toSet)
    (fun x hx => pair_finite (Finset.mem_offDiag.mp hx).2.2))
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter (fun p => dist p c = 1)).card)
  simp only [Finset.mem_filter] at ha hb
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_offDiag]
  exact ⟨(a, b), ⟨ha.1, hb.1, hab⟩, ha.2, hb.2⟩

end OMA.E104R2H1

open OMA.E104R2H1

private theorem rich_centers :
  ∀ P : Finset ℝ², ∃ C : Finset ℝ²,
    Erdos104.unitCircleCount P ≤ C.card ∧
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) ∧
    (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) ∧
    3 * C.card ≤ P.card * (P.card - 1) ∧
    ∀ p ∈ P, (C.filter (fun c => dist p c = 1)).card ≤ P.card - 1 := by
  intro P
  set C := (centres_finite P).toFinset with hCdef
  have hmemC : ∀ c, c ∈ C ↔ 3 ≤ (P.filter (fun p => dist p c = 1)).card := by
    intro c; simp [hCdef]
  -- pair multiplicity
  have hpair : ∀ p1 p2 : ℝ², p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 := by
    intro p1 p2 hne
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
    simp only [Finset.mem_filter] at ha hb hc
    rcases three_centres hne hab ha.2.1 ha.2.2 hb.2.1 hb.2.2 hc.2.1 hc.2.2 with h | h
    · exact hac h.symm
    · exact hbc h.symm
  refine ⟨C, ?_, fun c hc => (hmemC c).mp hc, fun p1 _ p2 _ hne => hpair p1 p2 hne, ?_, ?_⟩
  · -- unitCircleCount
    unfold Erdos104.unitCircleCount
    rw [← Set.ncard_coe_finset C]
    apply Set.ncard_le_ncard_of_injOn Sphere.center
    · rintro s ⟨hr, h3⟩
      rw [Finset.mem_coe, hmemC]
      have : {p ∈ (P : Set ℝ²) | p ∈ s} = ↑(P.filter (fun p => dist p s.center = 1)) := by
        ext p; simp [mem_sphere, hr]
      rw [this, Set.ncard_coe_finset] at h3
      exact h3
    · rintro s1 ⟨hr1, _⟩ s2 ⟨hr2, _⟩ h
      exact Sphere.ext h (hr1.trans hr2.symm)
  · -- packing
    have hsum : ∑ x ∈ P.offDiag, (C.filter (fun c => dist x.1 c = 1 ∧ dist x.2 c = 1)).card
        = ∑ c ∈ C, ((P.filter (fun p => dist p c = 1)).offDiag).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp [Finset.mem_offDiag]
      tauto
    have hle : ∑ x ∈ P.offDiag, (C.filter (fun c => dist x.1 c = 1 ∧ dist x.2 c = 1)).card
        ≤ P.offDiag.card * 2 := by
      have := Finset.sum_le_card_nsmul P.offDiag
        (fun x => (C.filter (fun c => dist x.1 c = 1 ∧ dist x.2 c = 1)).card) 2
        (fun x hx => hpair x.1 x.2 (Finset.mem_offDiag.mp hx).2.2)
      simpa [smul_eq_mul] using this
    have hge : C.card * 6 ≤ ∑ c ∈ C, ((P.filter (fun p => dist p c = 1)).offDiag).card := by
      have key : ∀ c ∈ C, 6 ≤ ((P.filter (fun p => dist p c = 1)).offDiag).card := by
        intro c hc
        rw [Finset.offDiag_card]
        have h3 := (hmemC c).mp hc
        set d := (P.filter (fun p => dist p c = 1)).card
        have : 3 * 3 ≤ d * d := Nat.mul_le_mul h3 h3
        have : 3 * d ≤ d * d := Nat.mul_le_mul_right d h3
        omega
      have := Finset.card_nsmul_le_sum C
        (fun c => ((P.filter (fun p => dist p c = 1)).offDiag).card) 6 key
      simpa [smul_eq_mul] using this
    rw [Finset.offDiag_card] at hle
    have hm : P.card * (P.card - 1) = P.card * P.card - P.card := by
      rw [Nat.mul_sub_one]
    omega
  · -- star cap
    intro p hp
    have hsum : ∑ q ∈ P.erase p, (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card
        = ∑ c ∈ C, ((P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have hle : ∑ q ∈ P.erase p, (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card
        ≤ (P.erase p).card * 2 := by
      have := Finset.sum_le_card_nsmul (P.erase p)
        (fun q => (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card) 2
        (fun q hq => hpair p q (Finset.ne_of_mem_erase hq).symm)
      simpa [smul_eq_mul] using this
    have hge : (C.filter (fun c => dist p c = 1)).card * 2 ≤
        ∑ c ∈ C, ((P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro c hc
      split_ifs with hpc
      · have h3 := (hmemC c).mp hc
        have heq : (P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)
            = (P.filter (fun q => dist q c = 1)).erase p := by
          ext q; simp [hpc, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem (by simp [hp, hpc])]
        omega
      · simp
    rw [Finset.card_erase_of_mem hp] at hle
    omega

private lemma peel_core_ge3 {α β : Type*} (I : α → β → Prop)
    (ε : ℝ) (hε : 0 < ε) (V : Finset α) (W : Finset β) (hVpos : 0 < V.card)
    (hstar : ∀ v ∈ V, (W.filter (fun w => I v w)).card ≤ V.card - 1)
    (h3 : ∀ w ∈ W, 3 ≤ (V.filter (fun v => I v w)).card)
    (hdense : ε * (V.card : ℝ) ^ 2 < (W.card : ℝ)) :
    ∃ V' W', V' ⊆ V ∧ W' ⊆ W ∧
      (ε / 2) * (V.card : ℝ) ≤ (V'.card : ℝ) ∧
      (ε / 2) * (V'.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
      (∀ w ∈ W', 3 ≤ (V'.filter (fun v => I v w)).card) ∧
      (∀ v ∈ V', (ε / 2) * (V'.card : ℝ) ≤ ((W'.filter (fun w => I v w)).card : ℝ)) := by
  let η : ℝ := ε / 2
  let T : ℝ := η * (V.card : ℝ)
  have hη : 0 < η := by positivity
  have hVposR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  suffices hrec : ∀ m : ℕ, ∀ V' W', V'.card = m → V' ⊆ V → W' ⊆ W →
      (∀ w ∈ W', 3 ≤ (V'.filter (fun v => I v w)).card) →
      (W.card : ℝ) - (W'.card : ℝ) ≤ T * ((V.card - V'.card : ℕ) : ℝ) →
      ∃ V'' W'', V'' ⊆ V ∧ W'' ⊆ W ∧
        η * (V.card : ℝ) ≤ (V''.card : ℝ) ∧
        η * (V''.card : ℝ) ^ 2 < (W''.card : ℝ) ∧
        (∀ w ∈ W'', 3 ≤ (V''.filter (fun v => I v w)).card) ∧
        (∀ v ∈ V'', η * (V''.card : ℝ) ≤ ((W''.filter (fun w => I v w)).card : ℝ)) by
    exact hrec V.card V W rfl Finset.Subset.rfl Finset.Subset.rfl h3 (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V' W' hm hV'V hW'W h3' hloss
    have hV'le : V'.card ≤ V.card := Finset.card_le_card hV'V
    have hV'leR : (V'.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hV'le
    have hW'gt : η * (V.card : ℝ) ^ 2 < (W'.card : ℝ) := by
      have hdiff : ((V.card - V'.card : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Nat.sub_le V.card V'.card
      have hTle : T * ((V.card - V'.card : ℕ) : ℝ) ≤ T * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      have hTV : T * (V.card : ℝ) = (ε / 2) * (V.card : ℝ) ^ 2 := by dsimp [T, η]; ring
      dsimp only [η]
      linarith
    by_cases hmin : ∀ v ∈ V', T ≤ ((W'.filter (fun w => I v w)).card : ℝ)
    · refine ⟨V', W', hV'V, hW'W, ?_, ?_, h3', ?_⟩
      · have h3W : 3 * W'.card ≤ V'.card * V.card := by
          calc 3 * W'.card = ∑ _w ∈ W', 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ w ∈ W', (V'.filter (fun v => I v w)).card := Finset.sum_le_sum h3'
            _ = ∑ w ∈ W', ∑ v ∈ V', if I v w then 1 else 0 :=
                Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
            _ = ∑ v ∈ V', ∑ w ∈ W', if I v w then 1 else 0 := Finset.sum_comm
            _ = ∑ v ∈ V', (W'.filter (fun w => I v w)).card :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ ≤ ∑ _v ∈ V', V.card := Finset.sum_le_sum fun v hv => by
                have hle1 : (W'.filter (fun w => I v w)).card ≤ (W.filter (fun w => I v w)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hW'W)
                have hst := hstar v (hV'V hv)
                omega
            _ = V'.card * V.card := by rw [Finset.sum_const, smul_eq_mul]
        have h3WR : (3 : ℝ) * (W'.card : ℝ) ≤ (V'.card : ℝ) * (V.card : ℝ) := by exact_mod_cast h3W
        nlinarith
      · have hsq : (V'.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by nlinarith
        nlinarith
      · intro v hv
        have h1 := hmin v hv
        have h2 : η * (V'.card : ℝ) ≤ T := mul_le_mul_of_nonneg_left hV'leR hη.le
        linarith
    · push Not at hmin
      obtain ⟨v0, hv0, hdeg_lt⟩ := hmin
      let V1 := V'.erase v0
      let W1 := W'.filter (fun w => ¬ I v0 w)
      have hV1card : V1.card < m := by
        rw [← hm]; exact Finset.card_erase_lt_of_mem hv0
      have h31 : ∀ w ∈ W1, 3 ≤ (V1.filter (fun v => I v w)).card := by
        intro w hw
        obtain ⟨hwW', hnot⟩ := Finset.mem_filter.mp hw
        have heq : V1.filter (fun v => I v w) = V'.filter (fun v => I v w) := by
          ext v
          simp only [V1, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hv⟩, hI⟩; exact ⟨hv, hI⟩
          · rintro ⟨hv, hI⟩
            exact ⟨⟨fun h => hnot (h ▸ hI), hv⟩, hI⟩
        rw [heq]
        exact h3' w hwW'
      have hsplit : W1.card + (W'.filter (fun w => I v0 w)).card = W'.card := by
        dsimp only [W1]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _w ∈ W', 1
        · refine Finset.sum_congr rfl fun w _ => by by_cases h : I v0 w <;> simp [h]
        · simp
      have hsub1 : V.card - V1.card = (V.card - V'.card) + 1 := by
        have hpos' : 1 ≤ V'.card := Finset.card_pos.mpr ⟨v0, hv0⟩
        have her : V1.card = V'.card - 1 := Finset.card_erase_of_mem hv0
        omega
      have hloss1 : (W.card : ℝ) - (W1.card : ℝ) ≤ T * ((V.card - V1.card : ℕ) : ℝ) := by
        have hsplitR : (W1.card : ℝ) + ((W'.filter (fun w => I v0 w)).card : ℝ) = (W'.card : ℝ) := by
          exact_mod_cast hsplit
        have hsubR : ((V.card - V1.card : ℕ) : ℝ) = ((V.card - V'.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast hsub1
        rw [hsubR]
        nlinarith
      exact ih V1.card hV1card V1 W1 rfl ((Finset.erase_subset v0 V').trans hV'V)
        ((Finset.filter_subset _ W').trans hW'W) h31 hloss1


open Finset


private noncomputable def diameterPairs (P : Finset ℝ²) :=
  (P ×ˢ P).filter (fun t => dist t.1 t.2 = 2)

private lemma two_centers (C : Finset ℝ²) (a b : ℝ²) (hab : a ≠ b) (r : ℝ) :
    (C.filter (fun c => dist a c = r ∧ dist b c = r)).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_filter] at hu hv hw
  have hfin : Module.finrank ℝ ℝ² = 2 := by simp
  have he := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfin (r₁:=r) (r₂:=r) hab huv
    (dist_comm u a ▸ hu.2.1) (dist_comm v a ▸ hv.2.1) (dist_comm w a ▸ hw.2.1)
    (dist_comm u b ▸ hu.2.2) (dist_comm v b ▸ hv.2.2) (dist_comm w b ▸ hw.2.2)
  exact he.elim (fun h => huw h.symm) (fun h => hvw h.symm)

private lemma diameter_pairs_bound (P : Finset ℝ²) :
    (diameterPairs P).card ^ 2 ≤ 3 * P.card ^ 3 := by
  classical
  let d (c : ℝ²) := (P.filter (fun p => dist p c = 2)).card
  have he : (diameterPairs P).card = ∑ c ∈ P, d c := by
    simp only [diameterPairs, d, Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_comm]
  have hsum : ∑ t ∈ P.offDiag, (P.filter (fun c => dist t.1 c = 2 ∧ dist t.2 c = 2)).card
      = ∑ c ∈ P, ((P.filter (fun p => dist p c = 2)).offDiag).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.card_filter]
    congr 1
    ext t
    simp [Finset.mem_offDiag]
    tauto
  have h2 : ∑ c ∈ P, (d c * d c - d c) ≤ P.card ^ 2 * 2 := by
    have hle := Finset.sum_le_card_nsmul P.offDiag
      (fun t => (P.filter (fun c => dist t.1 c = 2 ∧ dist t.2 c = 2)).card) 2
      (fun t ht => two_centers P t.1 t.2 (Finset.mem_offDiag.mp ht).2.2 2)
    rw [hsum] at hle
    simp only [Finset.offDiag_card, smul_eq_mul] at hle
    exact hle.trans (Nat.mul_le_mul_right _ (by simp [sq]))
  have h1 : ∑ c ∈ P, d c ≤ P.card ^ 2 := by
    simpa [sq,smul_eq_mul] using Finset.sum_le_card_nsmul P d P.card
      (fun c _ => Finset.card_filter_le _ _)
  have hs : ∑ c ∈ P, d c ^ 2 ≤ 3 * P.card^2 := by
    have hi (c : ℝ²) : d c ^ 2 = (d c * d c - d c) + d c := by
      have hle : d c ≤ d c * d c := Nat.le_mul_self _
      simpa [sq] using (Nat.sub_add_cancel hle).symm
    simp_rw [hi]
    rw [Finset.sum_add_distrib]
    omega
  rw [he]
  have hcs : (∑ c ∈ P, d c)^2 ≤ P.card * ∑ c ∈ P, d c ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) P 1 d
  exact (hcs.trans (Nat.mul_le_mul_left _ hs)).trans_eq (by ring)



private noncomputable def excluded (P C : Finset ℝ²) : Finset ℝ² :=
  (diameterPairs P).biUnion (fun t => C.filter (fun c => dist t.1 c = 1 ∧ dist t.2 c = 1))

private lemma excluded_bound (P C : Finset ℝ²) :
    (excluded P C).card ≤ 2 * (diameterPairs P).card := by
  calc
    _ ≤ ∑ t ∈ diameterPairs P, (C.filter (fun c => dist t.1 c = 1 ∧ dist t.2 c = 1)).card :=
      Finset.card_biUnion_le
    _ ≤ _ := by
      rw [mul_comm 2]
      apply Finset.sum_le_card_nsmul
      intro t ht
      have h : dist t.1 t.2 = 2 := (Finset.mem_filter.mp ht).2
      have hne : t.1 ≠ t.2 := by
        intro hc
        rw [hc, dist_self] at h
        norm_num at h
      exact two_centers C t.1 t.2 hne 1

private lemma chord_strict {P C : Finset ℝ²} {c p q : ℝ²}
    (hc : c ∈ C \ excluded P C) (hp : p ∈ P) (hq : q ∈ P)
    (hpc : dist p c = 1) (hqc : dist q c = 1) : dist p q < 2 := by
  have hle := dist_triangle p c q
  rw [hpc, dist_comm c q, hqc] at hle
  apply lt_of_le_of_ne (by linarith)
  intro he
  apply (Finset.mem_sdiff.mp hc).2
  refine Finset.mem_biUnion.mpr ⟨(p,q),?_,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1,hpc,hqc⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,he⟩

private lemma excluded_small (P C : Finset ℝ²) {ε : ℝ} (hε : 0 < ε)
    (hn : 48 < ε^2 * (P.card : ℝ)) : ((excluded P C).card : ℝ) < ε/2 * (P.card : ℝ)^2 := by
  have hn0 : 0 < (P.card : ℝ) := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) h]
  have hb : ((excluded P C).card : ℝ) ≤ 2 * ((diameterPairs P).card : ℝ) := by
    exact_mod_cast excluded_bound P C
  have he : ((diameterPairs P).card : ℝ)^2 ≤ 3*(P.card : ℝ)^3 := by
    exact_mod_cast diameter_pairs_bound P
  have hb2 := pow_le_pow_left₀ (by positivity : 0 ≤ ((excluded P C).card : ℝ)) hb 2
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [hb2,he,mul_lt_mul_of_pos_right hn (pow_pos hn0 3)]


theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3.H1 := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (48 / ε^2)
  refine ⟨ε/2/2, by positivity, N+1, ?_⟩
  intro P hPN hdense
  have hNle : (N:ℝ) ≤ P.card := by exact_mod_cast (by omega : N ≤ P.card)
  have hn : 48 < ε^2 * (P.card : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hN.trans_le hNle)
  obtain ⟨C,hcount,h3,hpair,_,hstar⟩ := rich_centers P
  let G := C \ excluded P C
  have hsub : G ⊆ C := Finset.sdiff_subset
  have hsmall := excluded_small P C hε hn
  have hcover : C.card ≤ G.card + (excluded P C).card := by
    apply le_trans (Finset.card_le_card (t := G ∪ excluded P C) ?_) (Finset.card_union_le ..)
    intro c hc
    by_cases he : c ∈ excluded P C
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc,he⟩)
  have hsum : (C.card : ℝ) ≤ G.card + ((excluded P C).card:ℝ) := by exact_mod_cast hcover
  have hc : (Erdos104.unitCircleCount P : ℝ) ≤ C.card := by exact_mod_cast hcount
  have hd : ε/2*(P.card:ℝ)^2 < G.card := by nlinarith only [hsum,hc,hsmall,hdense]
  obtain ⟨P',C',hP,hC,hsize,hcnt,hdegC,hdegP⟩ := peel_core_ge3 (fun p c : ℝ² => dist p c=1)
    (ε/2) (by positivity) P G (by omega)
    (fun p hp => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hstar p hp))
    (fun c hc => h3 c (hsub hc)) hd
  refine ⟨P',C',hP,hsize,hcnt,?_,hdegP,?_⟩
  · intro a ha b hb hab
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (hC.trans hsub))).trans
      (hpair a (hP ha) b (hP hb) hab)
  · intro c hc'
    obtain ⟨a, ha, b, hb, d, hdm, hab, had, hbd⟩ :=
      Finset.two_lt_card.mp (show 2 < _ from hdegC c hc')
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hdm,hd'⟩ := Finset.mem_filter.mp hdm
    exact ⟨a,ha,b,hb,d,hdm,hab,hbd,had,ha',hb',hd',
      chord_strict (hC hc') (hP ha) (hP hb) ha' hb',
      chord_strict (hC hc') (hP hb) (hP hdm) hb' hd',
      chord_strict (hC hc') (hP ha) (hP hdm) ha' hd'⟩
