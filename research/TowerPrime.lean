import TowerNoncoherence
open MvPowerSeries
noncomputable section
namespace RelationPrime

/-!
# A non-finitely generated prime inside the ideal of four parameters

For MO 243113 by @PythonProgrammer77 and Codex. We use the row
constructed in TowerNoncoherence. The kernel of substitution of
aᵢT for Xᵢ recovers the relation module in degree one.
-/

variable {D : Type*} [CommRing D] {n : ℕ}
abbrev B (D : Type*) [CommRing D] (n : ℕ) := MvPowerSeries (Fin n) D

def param (a : Fin n → D) : B D n →+* MvPowerSeries Unit D :=
  (rename (R := D) (fun _ : Fin n => ())).toRingHom.comp (rescale a)

def part (p : B D n) (i : Fin n) := constantCoeff (pderiv D i p)

lemma part_coeff (p : B D n) (i : Fin n) :
    part p i = coeff (Finsupp.single i 1) p := by
  simp only [part,← coeff_zero_eq_constantCoeff,coeff_pderiv]
  simp

lemma param_zero (a : Fin n → D) (p : B D n) :
    constantCoeff (param a p) = constantCoeff p := by
  change constantCoeff (rename _ (rescale a p)) = _
  rw [constantCoeff_rename,← coeff_zero_eq_constantCoeff,coeff_rescale]
  simp

lemma param_one (a : Fin n → D) (p : B D n) :
    coeff (Finsupp.single () 1) (param a p) = ∑ i, a i * part p i := by
  classical
  let g : Fin n → Unit := fun _ => ()
  change coeff _ (rename g (rescale a p)) = _
  rw [coeff_rename]
  symm
  refine Finset.sum_bij (fun i _ => Finsupp.single i 1) ?_ ?_ ?_ ?_
  · intro i _
    simp [Finsupp.mapDomain_single,g]
  · intro i _ j _ h
    exact Finsupp.single_left_injective one_ne_zero h
  · intro x hx
    have he : x.mapDomain g = Finsupp.single () 1 := by simpa using hx
    have hd : x.degree = 1 := by
      rw [← Finsupp.degree_mapDomain g,he,Finsupp.degree_single]
    obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff x).mp hd
    exact ⟨i,Finset.mem_univ i,hi.symm⟩
  · intro i _
    rw [part_coeff,coeff_rescale,Finsupp.prod_single_index (by simp),pow_one]

lemma param_mon (a : Fin n → D) (i : Fin n) (r : D) :
    param a (monomial (Finsupp.single i 1) r) =
      monomial (Finsupp.single () 1) (a i*r) := by
  classical
  have e : rescale a (monomial (Finsupp.single i 1) r) =
      monomial (Finsupp.single i 1) (a i*r) := by
    ext d
    rw [coeff_rescale,coeff_monomial,coeff_monomial]
    by_cases h : d = Finsupp.single i 1
    · subst d
      simp [Finsupp.prod_single_index]
    · simp [h]
  change rename (fun _ : Fin n => ()) (rescale a _) = _
  rw [e,rename_monomial,Finsupp.mapDomain_single]

lemma linear_form (v : Fin n → D) :
    part (∑ i, monomial (Finsupp.single i 1) (v i)) = v := by
  classical
  ext j
  rw [part_coeff,map_sum,Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [coeff_monomial,Finsupp.single_left_inj one_ne_zero,Ne.symm h]
  · simp

lemma part_mul (a b : B D n) (hb : constantCoeff b = 0) :
    part (a*b) = constantCoeff a • part b := by
  ext i
  simp [part,Derivation.leibniz,smul_eq_mul,hb]

lemma fg_of_param (f : (Fin n → D) →ₗ[D] D) (a : Fin n → D)
    (e : ∀ v, f v = ∑ i, a i * v i)
    (fg : (RingHom.ker (param a)).FG) : f.ker.FG := by
  classical
  obtain ⟨s,hf,he⟩ := Submodule.fg_def.mp fg
  let W := Submodule.span D (part '' s)
  have incl : W ≤ f.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,hp,rfl⟩
    have hz : param a p = 0 := (RingHom.mem_ker).mp
      (he ▸ (show p ∈ Submodule.span (B D n) s from Submodule.subset_span hp))
    change part p ∈ f.ker
    rw [LinearMap.mem_ker,e,← param_one,hz,map_zero]
  have parts (p : B D n) (hp : p ∈ RingHom.ker (param a)) : part p ∈ W := by
    rw [← he] at hp
    refine Submodule.span_induction (p := fun z _ => part z ∈ W)
      (fun z hz => Submodule.subset_span ⟨z,hz,rfl⟩) ?_ ?_ ?_ hp
    · convert W.zero_mem using 1
      ext i
      simp [part]
    · intro x y _ _ hx hy
      convert W.add_mem hx hy using 1
      ext i
      simp [part]
    · intro x z hz hz'
      have hh : param a z = 0 := RingHom.mem_ker.mp (he ▸ hz)
      rw [smul_eq_mul,part_mul x z (by rw [← param_zero a,hh,map_zero])]
      exact W.smul_mem _ hz'
  have hrev : f.ker ≤ W := by
    intro v hv
    rw [LinearMap.mem_ker,e] at hv
    rw [← linear_form v]
    apply parts
    rw [RingHom.mem_ker,map_sum]
    simp_rw [param_mon]
    rw [← map_sum,hv,map_zero]
  rw [le_antisymm hrev incl]
  exact Submodule.fg_span (hf.image _)

theorem badPrime (k : Type*) [Field k] :
    ∃ I : Ideal (B (MvPowerSeries ℕ k) 4), I.IsPrime ∧ ¬ I.FG ∧
      I < RingHom.ker constantCoeff := by
  let R := MvPowerSeries ℕ k
  obtain ⟨f,hf⟩ := RowFour.fourTerms k
  let a (i : Fin 4) := f (Pi.basisFun R (Fin 4) i)
  have he (v : Fin 4 → R) : f v = ∑ i, a i * v i := by
    have h := congrArg f ((Pi.basisFun R (Fin 4)).sum_repr v)
    simpa [a,map_sum,smul_eq_mul,mul_comm] using h.symm
  have : IsDomain (MvPowerSeries Unit (MvPowerSeries ℕ k)) := NoZeroDivisors.to_isDomain _
  refine ⟨RingHom.ker (param a),RingHom.ker_isPrime _,fun fg => hf (fg_of_param f a he fg),?_⟩
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker,← param_zero a,RingHom.mem_ker.mp hp,map_zero]
  · intro hl
    apply hf
    have ht : f.ker = ⊤ := by
      apply top_unique
      intro v _
      let p : B R 4 := ∑ i, monomial (Finsupp.single i 1) (v i)
      have hc : constantCoeff p = 0 := by
        simp [p,← coeff_zero_eq_constantCoeff,coeff_monomial,eq_comm (a := (0 : Fin 4 →₀ ℕ))]
      have hz : param a p = 0 := RingHom.mem_ker.mp (hl (RingHom.mem_ker.mpr hc))
      rw [LinearMap.mem_ker,he,← show part p = v from linear_form v,← param_one,hz,map_zero]
    rw [ht]
    exact Module.Finite.fg_top
end RelationPrime
end
