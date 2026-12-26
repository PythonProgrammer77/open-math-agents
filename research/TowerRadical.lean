import Mathlib
open Ideal
noncomputable section
namespace RadicalTower
/-!
## Radical lifting by going down

For a finite algebra over a normal domain the projection of an annihilator
can be tested up to radical by any specialization outside one divisor.
This first lemma removes the denominator supplied by linear algebra.
-/

variable {D B : Type*} [CommRing D] [CommRing B] [Algebra D B]

/-- Cancellation up to radical modulo a prime extended from the base. -/
theorem cancelRadical [IsIntegrallyClosed D] [Module.Finite D B]
    (I : Ideal B) (sat : ∀ d : D, d ≠ 0 → ∀ b : B, d • b ∈ I → b ∈ I)
    (q : Ideal D) [q.IsPrime] {d : D} (hd : d ∉ q) {z : B}
    (hz : d • z ∈ I ⊔ q.map (algebraMap D B)) :
    z ∈ (I ⊔ q.map (algebraMap D B)).radical := by
  rw [radical_eq_sInf, mem_sInf]
  rintro Q ⟨hs,hQ⟩
  obtain ⟨hi,hq⟩ := sup_le_iff.mp hs
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hi
  have : P.IsPrime := hP.isPrime
  have : FaithfulSMul D (B ⧸ P) := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
    refine bot_unique ?_
    intro a ha
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply D B, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨b,hb,hab⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP ha
    exact Ideal.mem_bot.mpr (by
      by_contra h
      exact hb (sat a h b (by rw [Algebra.smul_def]; exact hab)))
  let V := Q.map (Ideal.Quotient.mk P)
  have : V.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  have hV : V.under B = Q := Ideal.comap_map_mk hPQ
  have hqV : q ≤ V.under D := by
    rw [← Ideal.under_under (B := B), hV]
    exact Ideal.map_le_iff_le_comap.mp hq
  obtain ⟨W, hWV, hW, hw⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (q := V.under D) V hqV
  have hwq : q = (W.under B).under D := by rw [under_under, W.over_def q]
  have hIW : I ≤ W.under B := by
    intro x hx
    change Ideal.Quotient.mk P x ∈ W
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hP.le hx)]
    exact W.zero_mem
  have hQW : I ⊔ q.map (algebraMap D B) ≤ W.under B :=
    sup_le hIW (Ideal.map_le_iff_le_comap.mpr hwq.le)
  have hWQ : W.under B ≤ Q := hV ▸ Ideal.comap_mono (f := algebraMap B (B ⧸ P)) hWV
  rw [Algebra.smul_def] at hz
  refine hWQ (((inferInstance : (W.under B).IsPrime).mem_or_mem (hQW hz)).resolve_left ?_)
  intro hm
  apply hd
  rw [hwq]
  exact hm
variable [IsDomain D]

lemma split {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) : ∃ g : V →ₗ[K] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨h,hh⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := h.exists_extend
  refine ⟨g,fun v => ?_⟩
  have e : g (f v) = h (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [e]
  exact congrArg (fun w : LinearMap.range f => w.val) (LinearMap.congr_fun hh (f.rangeRestrict v))

open scoped nonZeroDivisors

/-- Clear a single denominator in a generalized inverse over the fraction field. -/
theorem scaledInverse {M : Type*} [AddCommGroup M] [Module D M]
    [Module.FinitePresentation D M] [Module.IsTorsionFree D M] (f : M →ₗ[D] M) :
    ∃ d : D, d ≠ 0 ∧ ∃ g : M →ₗ[D] M, ∀ v, f (g (f v)) = d • f v := by
  let i := LocalizedModule.mkLinearMap D⁰ M
  let T := IsLocalizedModule.mapExtendScalars D⁰ i i (FractionRing D)
  obtain ⟨h,hh⟩ := split (T f)
  obtain ⟨⟨g,d⟩,hg⟩ := IsLocalizedModule.surj D⁰ T h
  have e (a : M →ₗ[D] M) (v : M) : T a (i v) = i (a v) :=
    IsLocalizedModule.map_apply D⁰ i i a v
  refine ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp d.property, g, fun v => ?_⟩
  have eq : i (f (g (f v))) = i ((d : D) • f v) := by
    have hg' : T g = (d : D) • h := hg.symm
    rw [← e, ← e, ← e, hg', LinearMap.smul_apply, LinearMap.map_smul_of_tower, hh, e, map_smul]
  obtain ⟨u,hu⟩ := IsLocalizedModule.exists_of_eq (S := D⁰) eq
  exact smul_right_injective M (mem_nonZeroDivisors_iff_ne_zero.mp u.property) hu
end RadicalTower
namespace RadicalTower
variable {B : Type*} [CommRing B]

/-- A linear lift with a single denominator, for all specializations simultaneously. -/
theorem liftMultiple (D : Type*) [CommRing D] [IsDomain D] [Algebra D B]
    [Module.FinitePresentation D B] [Module.IsTorsionFree D B] (c : B) :
    ∃ d : D, d ≠ 0 ∧ ∀ (q : Ideal D) (z : B),
      z * c ∈ q.map (algebraMap D B) →
      d • z ∈ (⊥ : Ideal B).colon (Ideal.span {c}) ⊔ q.map (algebraMap D B) := by
  obtain ⟨d, hd, g, hg⟩ := scaledInverse (LinearMap.mul D B c)
  refine ⟨d,hd,fun q z hz => ?_⟩
  refine Submodule.mem_sup.mpr ⟨d • z - g (c*z),?_,g (c*z),?_,sub_add_cancel _ _⟩
  · rw [Ideal.mem_colon_span_singleton, Ideal.mem_bot, mul_comm, mul_sub, mul_smul_comm]
    exact sub_eq_zero.mpr (hg z).symm
  · have hm := Submodule.smul_top_le_comap_smul_top q g
    rw [Ideal.smul_top_eq_map] at hm
    rw [mul_comm] at hz
    exact hm hz

/-- For a finite, finitely presented torsion-free algebra over a normal domain, every
specialized annihilator element lifts to an actual annihilator element after taking
a power. Only primes containing one fixed nonzero element need to be excluded. -/
theorem liftPower (D : Type*) [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra D B] [Module.FinitePresentation D B] [Module.IsTorsionFree D B] (c : B) :
    ∃ d : D, d ≠ 0 ∧ ∀ (q : Ideal D) [q.IsPrime], d ∉ q →
    ∀ z : B, z * c ∈ q.map (algebraMap D B) →
    ∃ (n : ℕ) (w : B), w * c = 0 ∧ z^n - w ∈ q.map (algebraMap D B) := by
  obtain ⟨d,hd,h⟩ := liftMultiple D c
  refine ⟨d,hd,fun q _ hq z hz => ?_⟩
  have sat : ∀ a : D, a ≠ 0 → ∀ b : B,
      a • b ∈ (⊥ : Ideal B).colon (Ideal.span {c}) →
      b ∈ (⊥ : Ideal B).colon (Ideal.span {c}) := by
    intro a ha b hb
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_bot, smul_mul_assoc, smul_eq_zero] at hb
    exact Ideal.mem_colon_span_singleton.mpr (Ideal.mem_bot.mpr (hb.resolve_left ha))
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (cancelRadical _ sat q hq (h q z hz))
  obtain ⟨w,hw,t,ht,he⟩ := Submodule.mem_sup.mp hn
  exact ⟨n,w,Ideal.mem_bot.mp (Ideal.mem_colon_span_singleton.mp hw),
    by rw [← he, add_sub_cancel_left]; exact ht⟩

section Projections
variable {D S U : Type*} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra D B] [Module.FinitePresentation D B] [Module.IsTorsionFree D B]
    [CommRing S] [CommRing U]

/-- If B = S/I has a finite flat coordinate presentation and at stage j the
relations come from base change along D → D/q j, then (I + ker_j) : c projected
to stage i has the same radical as the projection of I : c on a tail.
The conclusion holds for general finitely presented torsion-free B. -/
theorem projectedColon (b : S →+* B) (hb : Function.Surjective b) (I : Ideal S)
    (hi : I = RingHom.ker b) (q : ℕ → Ideal D) [∀ j, (q j).IsPrime]
    (hsep : ∀ d : D, d ≠ 0 → ∃ j, ∀ k ≥ j, d ∉ q k)
    (r : ℕ → Ideal S)
    (hr : ∀ j, I ⊔ r j = Ideal.comap b ((q j).map (algebraMap D B)))
    (π : S →+* U) (hp : ∃ i, ∀ j ≥ i, r j ≤ RingHom.ker π) (c : S) :
    ∃ i, ∀ j ≥ i,
      (((I ⊔ r j).colon (Ideal.span {c})).map π).radical =
      ((I.colon (Ideal.span {c})).map π).radical := by
  obtain ⟨d,hd,h⟩ := liftPower D (b c)
  obtain ⟨k,hk⟩ := hsep d hd
  obtain ⟨l,hl⟩ := hp
  refine ⟨max k l,fun j hj => le_antisymm ?_ (Ideal.radical_mono (Ideal.map_mono ?_))⟩
  · apply le_trans _ (Ideal.radical_idem _).le
    apply Ideal.radical_mono
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_colon_span_singleton, hr, Ideal.mem_comap, map_mul] at hz
    obtain ⟨n,w,hw,hn⟩ := h (q j) (hk j (le_trans (le_max_left _ _) hj)) (b z) hz
    obtain ⟨a,rfl⟩ := hb w
    have ha : a * c ∈ I := by rw [hi, RingHom.mem_ker, map_mul, hw]
    have hm : z^n - a ∈ I ⊔ r j := by rw [hr,Ideal.mem_comap,map_sub,map_pow]; exact hn
    obtain ⟨u,hu,t,ht,he⟩ := Submodule.mem_sup.mp hm
    have hu' : (u+a) * c ∈ I := by
      rw [add_mul]
      exact I.add_mem (I.mul_mem_right _ hu) ha
    have het : π (z^n - a) = π u := by
      rw [← he,map_add,RingHom.mem_ker.mp (hl j (le_trans (le_max_right _ _) hj) ht), add_zero]
    rw [map_sub,map_pow] at het
    rw [Ideal.mem_comap,Ideal.mem_radical_iff]
    refine ⟨n,?_⟩
    rw [sub_eq_iff_eq_add.mp het,← map_add]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_colon_span_singleton.mpr hu')
  · intro z hz
    rw [Ideal.mem_colon_span_singleton] at hz ⊢
    exact le_sup_left (a := I) hz


/-- A radical projected colon at the limit gives exact stabilization. -/
theorem stableOfRadical (b : S →+* B) (hb : Function.Surjective b) (I : Ideal S)
    (hi : I = RingHom.ker b) (q : ℕ → Ideal D) [∀ j, (q j).IsPrime]
    (hsep : ∀ d : D, d ≠ 0 → ∃ j, ∀ k ≥ j, d ∉ q k)
    (r : ℕ → Ideal S)
    (hr : ∀ j, I ⊔ r j = Ideal.comap b ((q j).map (algebraMap D B)))
    (π : S →+* U) (hp : ∃ i, ∀ j ≥ i, r j ≤ RingHom.ker π) (c : S)
    (hc : ((I.colon (Ideal.span {c})).map π).IsRadical) :
    ∃ i, ∀ j ≥ i, ((I ⊔ r j).colon (Ideal.span {c})).map π =
      (I.colon (Ideal.span {c})).map π := by
  obtain ⟨i,h⟩ := projectedColon b hb I hi q hsep r hr π hp c
  refine ⟨i,fun j hj => le_antisymm (Ideal.le_radical.trans (le_of_eq ?_)) (Ideal.map_mono ?_)⟩
  · exact (h j hj).trans hc.radical
  · intro z hz
    rw [Ideal.mem_colon_span_singleton] at hz ⊢
    exact le_sup_left (a := I) hz

end Projections

end RadicalTower
end
