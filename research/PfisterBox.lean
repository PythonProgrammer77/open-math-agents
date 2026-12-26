import FormalConjectures.Paper.PfisterPythagorasNumber
import Mathlib
/-!
# Degree growth in rational presentations with fewer than 2^n squares

For every n and D, there is a polynomial sum of squares supported on the
entire exponent box [0,2D]^n such that for every presentation as a sum of
m rational squares with a common denominator of coordinate degrees at
most l, one has

    (2D+1)^n + 1 ≤ (l+1)^n + m*(D+l+1)^n.

In particular if m < 2^n, then D < n*2^n*(l+1). This is a uniform
obstruction to sublinear denominator growth. It leaves the question of
unrestricted denominators open. See box_cost and costly.
-/

/-
# Prescribing formal arcs on the coefficients of sums of squares

Every finite exponent set S admits an SOS polynomial of support S+S whose
every rational SOS presentation deforms in all coefficient directions,
to all orders, without moving any individual support. This follows from
formal smoothness and a transcendence basis. The first variation and a
dimension count after normalizing one denominator coefficient give
a simultaneous lower bound on the total number of nonzero coefficients
in any tuple of numerators and a common denominator. See rich,
rich_tangent, presentation_cost. No bounded denominator is assumed.
-/

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2.lean (via LTS Wiki)
-- Credit: @lettucrisp
/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]


end
end GramSamples
/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smooth_base (x : ι → ℝ) (hx : IsTranscendenceBasis ℚ x) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range x)) ℝ := by
  let R := Algebra.adjoin ℚ (Set.range x)
  let L := IntermediateField.adjoin ℚ (Set.range x)
  have : Algebra.IsAlgebraic L ℝ := hx.isAlgebraic_field
  have : Algebra.FormallyEtale L ℝ := Algebra.FormallyEtale.of_isSeparable L ℝ
  have : Algebra.FormallySmooth R L :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallySmooth.comp R L ℝ

lemma smooth_series {R : Type} [CommRing R] [Algebra R ℝ]
    [Algebra.FormallySmooth R ℝ]
    (f : R →+* ℝ⟦X⟧) (hf : ∀ a, constantCoeff (f a) = algebraMap R ℝ a) :
    ∃ g : ℝ →+* ℝ⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧
      ∀ r, g (algebraMap R ℝ r) = f r := by
  let I : Ideal ℝ⟦X⟧ := Ideal.span {X}
  let _ : Algebra R ℝ⟦X⟧ := f.toAlgebra
  have eq (a b : ℝ⟦X⟧) :
      Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ constantCoeff a = constantCoeff b := by
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,X_dvd_iff,map_sub,sub_eq_zero]
  let h : ℝ →ₐ[R] (ℝ⟦X⟧ ⧸ I) :=
    { toRingHom := (Ideal.Quotient.mk I).comp C
      commutes' := by
        intro r
        change Ideal.Quotient.mk I (C (algebraMap R ℝ r)) = Ideal.Quotient.mk I (f r)
        rw [eq,constantCoeff_C,hf] }
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete h
  refine ⟨g.toRingHom,?_,fun r => g.commutes r⟩
  intro a
  have e : Ideal.Quotient.mk I (g a) = Ideal.Quotient.mk I (C a) := AlgHom.congr_fun hg a
  exact ((eq _ _).mp e).trans (constantCoeff_C _)
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
theorem prescribe_basis (x : ι → ℝ) (hx : IsTranscendenceBasis ℚ x)
    (y : ι → ℝ⟦X⟧) (hy : ∀ i, constantCoeff (y i) = x i) :
    ∃ g : ℝ →+* ℝ⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧ ∀ i, g (x i) = y i := by
  let R := Algebra.adjoin ℚ (Set.range x)
  have : Algebra.FormallySmooth R ℝ := smooth_base x hx
  let e := hx.1.aevalEquiv
  let f : R →+* ℝ⟦X⟧ := ((MvPolynomial.aeval y).comp e.symm.toAlgHom).toRingHom
  have hf (p : MvPolynomial ι ℚ) : f (e p) = MvPolynomial.aeval y p := by
    change MvPolynomial.aeval y (e.symm (e p)) = _
    rw [e.symm_apply_apply]
  have hh (r : R) : constantCoeff (f r) = algebraMap R ℝ r := by
    obtain ⟨p,rfl⟩ := e.surjective r
    rw [hf]
    change _ = (e p).val
    rw [AlgebraicIndependent.aevalEquiv_apply_coe]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp => rw [map_mul,map_mul,hp,MvPolynomial.aeval_X,hy,map_mul,MvPolynomial.aeval_X]
  obtain ⟨g,hg,he⟩ := smooth_series f hh
  refine ⟨g,hg,fun i => ?_⟩
  have hi : algebraMap R ℝ (e (MvPolynomial.X i)) = x i :=
    (hx.1.aevalEquiv_apply_coe _).trans (MvPolynomial.aeval_X _ _)
  rw [← hi,he,hf,MvPolynomial.aeval_X]
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
/-- Arbitrary formal arcs on an algebraically independent family of reals
extend to a single ring section of the constant coefficient map. -/
theorem prescribe (x : ι → ℝ) (hx : AlgebraicIndependent ℚ x)
    (y : ι → ℝ⟦X⟧) (hy : ∀ i, constantCoeff (y i) = x i) :
    ∃ g : ℝ →+* ℝ⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧ ∀ i, g (x i) = y i := by
  classical
  have hr : AlgebraicIndepOn ℚ id (Set.range x) :=
    (algebraicIndependent_subtype_range hx.injective).mpr hx
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset hr
  let z := Function.extend x y (fun t => C t)
  have e (i) : z (x i) = y i := hx.injective.extend_apply _ _ _
  have hz (a : ℝ) : constantCoeff (z a) = a := by
    by_cases h : ∃ i, x i = a
    · obtain ⟨i,rfl⟩ := h;rw [e,hy]
    simp [z,h]
  obtain ⟨g,hg,he⟩ := prescribe_basis _ hb (fun t : s => z t) (fun t => hz _)
  exact ⟨g,hg,fun i => (he ⟨x i,hs (Set.mem_range_self i)⟩).trans (e i)⟩

theorem generic_reals (ι : Type) [Countable ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨κ,t,ht⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have : Infinite κ := by
    by_contra! hf
    have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have hc : Countable (Algebra.adjoin ℚ (Set.range t)) :=
      Function.Surjective.countable ht.1.aevalEquiv.surjective
    have h : Set.Countable {x : ℝ | IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) x} :=
      Algebraic.countable _ _
    have he : {x : ℝ | IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) x} = Set.univ := by
      exact Set.eq_univ_of_forall fun a => ht.isAlgebraic.1 a
    rw [he] at h
    exact not_countable (Set.countable_univ_iff.mp h)
  obtain ⟨i⟩ := nonempty_embedding_nat ι
  let j := i.trans (Infinite.natEmbedding κ)
  exact ⟨t ∘ j,ht.1.comp j j.injective⟩
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial

lemma binary_sos (u v : σ →₀ ℕ) (t : ℝ) (k : ℕ) (hk : (t/2)^2 ≤ (k:ℝ)) :
    IsSumSq (monomial (u+v) t + monomial (u+u) (k:ℝ) + monomial (v+v) (1:ℝ)) := by
  let a := Real.sqrt ((k:ℝ) - (t/2)^2)
  have he : monomial (u+v) t + monomial (u+u) (k:ℝ) + monomial (v+v) (1:ℝ) =
      (monomial u (t/2) + monomial v (1:ℝ))^2 + (monomial u a)^2 := by
    have h1 : t = t/2+t/2 := by ring
    have h2 : (k:ℝ) = t/2*(t/2) + a*a := by
      rw [← sq,← sq,Real.sq_sqrt (sub_nonneg.mpr hk)];ring
    conv_lhs => rw [h1,h2,map_add,map_add]
    simp only [sq,add_mul,mul_add,monomial_mul,mul_one,one_mul,add_comm v u]
    abel
  rw [he,sq,sq]
  exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)

lemma reconstruct (S : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℝ⟦X⟧) (h : p.support ⊆ S) :
    ∑ i : ↥S, monomial i.val (MvPolynomial.coeff i.val p) = p := by
  rw [← Finset.attach_eq_univ,Finset.sum_attach S (fun i => monomial i (MvPolynomial.coeff i p))]
  refine Eq.trans (Finset.sum_subset h ?_).symm p.as_sum.symm
  intro i _ hi
  simp [MvPolynomial.notMem_support_iff.mp hi]
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial
open scoped Pointwise

/-- An SOS family admitting *arbitrary* formal variations on the doubled support. -/
theorem flexible (S : Finset (σ →₀ ℕ)) [DecidableEq σ] :
    ∃ f : MvPolynomial σ ℝ, IsSumSq f ∧ f.support ⊆ S+S ∧
      ∀ G : MvPolynomial σ ℝ⟦X⟧, G.support ⊆ S+S →
        ∃ g : ℝ →+* ℝ⟦X⟧, (∀ a, PowerSeries.constantCoeff (g a) = a) ∧
          MvPolynomial.map g f = MvPolynomial.map PowerSeries.C f +
            MvPolynomial.C PowerSeries.X * G := by
  classical
  let T := S+S
  obtain ⟨a,ha⟩ := generic_reals (↥T)
  choose k hk using fun i => exists_nat_gt ((a i/2)^2)
  have hp (i : ↥T) : ∃ u v, u ∈ S ∧ v ∈ S ∧ u+v = i.val := by
    obtain ⟨u,hu,v,hv,e⟩ := Finset.mem_add.mp i.property
    exact ⟨u,v,hu,hv,e⟩
  choose u v hu hv he using hp
  let b := fun i : ↥T => monomial i.val (a i) + monomial (u i+u i) ((k i):ℝ) +
    monomial (v i+v i) (1:ℝ)
  refine ⟨∑ i, b i,?_,?_,?_⟩
  · apply IsSumSq.sum
    intro i _
    unfold b;rw [← he i]
    exact binary_sos _ _ _ _ (hk i).le
  · apply MvPolynomial.support_sum.trans
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    have h₁ : i.val ∈ S+S := i.property
    have h₂ : u i+u i ∈ S+S := Finset.add_mem_add (hu i) (hu i)
    have h₃ : v i+v i ∈ S+S := Finset.add_mem_add (hv i) (hv i)
    rcases Finset.mem_union.mp (MvPolynomial.support_add hi) with h|h
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h|h
      · exact Finset.singleton_subset_iff.mpr h₁ (support_monomial_subset h)
      · exact Finset.singleton_subset_iff.mpr h₂ (support_monomial_subset h)
    exact Finset.singleton_subset_iff.mpr h₃ (support_monomial_subset h)
  intro G hG
  let y := fun i : ↥T =>
    PowerSeries.C (a i) + PowerSeries.X * MvPolynomial.coeff i.val G
  obtain ⟨g,hg,hy⟩ := prescribe a ha y (fun i => by simp [y])
  refine ⟨g,hg,?_⟩
  have hr := reconstruct T G hG
  conv_rhs => rhs;rhs;rw [← hr]
  rw [map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [b,map_add,map_monomial,map_natCast,map_one,hy,y,C_mul_monomial]
  abel
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise
open MvPolynomial

lemma clear_sos (f : MvPolynomial σ ℝ)
    (hs : IsSumSqOfLength m (algebraMap _ (MvRatFunc σ ℝ) f)) :
    ∃ (d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      d ≠ 0 ∧ d^2*f = ∑ i, p i^2 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨d,p,hd,he⟩ := GramSamples.clear_denom x
  refine ⟨d,p,hd,?_⟩
  apply IsFractionRing.injective _ (MvRatFunc σ ℝ)
  rw [map_mul,map_pow,hx,map_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_pow,← he i,mul_pow,sq (x i)]

lemma sos_push {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R} (h : IsSumSq a) : IsSumSq (φ a) := by
  induction h with
  | zero => rw [map_zero];exact IsSumSq.zero
  | sq_add x _ ih => rw [map_add,map_mul];exact IsSumSq.sq_add _ ih

lemma map_back (g : ℝ →+* ℝ⟦X⟧) (hg : ∀ a, constantCoeff (g a) = a)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.map g p) = p := by
  ext i
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map,hg]
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise

/-- The same real denominator and numerators, with the same individual
supports, must deform along every formal arc in the entire doubled support.
Neither the supports nor the starting solution can depend on the arc. -/
theorem deform (S : Finset (σ →₀ ℕ)) [DecidableEq σ]
    (hm : m ∈ pythagorasBounds (MvRatFunc σ ℝ)) :
    ∃ (f d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      IsSumSq f ∧ f.support ⊆ S+S ∧ d ≠ 0 ∧ d^2*f = ∑ i, p i^2 ∧
      ∀ G : MvPolynomial σ ℝ⟦X⟧, G.support ⊆ S+S →
        ∃ (D : MvPolynomial σ ℝ⟦X⟧) (P : Fin m → MvPolynomial σ ℝ⟦X⟧),
          MvPolynomial.map constantCoeff D = d ∧ D.support = d.support ∧
          (∀ i, MvPolynomial.map constantCoeff (P i) = p i ∧ (P i).support = (p i).support) ∧
          D^2 * (MvPolynomial.map C f + MvPolynomial.C X * G) = ∑ i, P i^2 := by
  obtain ⟨f,hs,hmf,hf⟩ := flexible S
  obtain ⟨d,p,hd,he⟩ := clear_sos f (hm _ (sos_push _ hs))
  refine ⟨f,d,p,hs,hmf,hd,he,?_⟩
  intro G hG
  obtain ⟨g,hg,ha⟩ := hf G hG
  refine ⟨MvPolynomial.map g d,fun i => MvPolynomial.map g (p i),map_back g hg _,
    MvPolynomial.support_map_of_injective _ g.injective,fun i =>
      ⟨map_back g hg _,MvPolynomial.support_map_of_injective _ g.injective⟩,?_⟩
  rw [← ha,← map_pow,← map_mul,he,map_sum]
  simp only [map_pow]
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
lemma series_swap (σ : Type) :
    ∃ φ : MvPolynomial σ ℝ⟦X⟧ →+* (MvPolynomial σ ℝ)⟦X⟧,
      (∀ p, φ (MvPolynomial.map C p) = C p) ∧ φ (MvPolynomial.C X) = X ∧
      (∀ q, constantCoeff (φ q) = MvPolynomial.map constantCoeff q) ∧
      ∀ (q : MvPolynomial σ ℝ⟦X⟧) n, (coeff n (φ q)).support ⊆ q.support := by
  classical
  let φ : MvPolynomial σ ℝ⟦X⟧ →+* (MvPolynomial σ ℝ)⟦X⟧ :=
    MvPolynomial.eval₂Hom (PowerSeries.map MvPolynomial.C) (fun i => C (MvPolynomial.X i))
  have hc (a : ℝ⟦X⟧) : φ (MvPolynomial.C a) = PowerSeries.map MvPolynomial.C a :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hx (i : σ) : φ (MvPolynomial.X i) = C (MvPolynomial.X i) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨φ,?_,by rw [hc,map_X],?_,?_⟩
  · intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.map_C,hc,map_C]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp => rw [map_mul,map_mul,hp,MvPolynomial.map_X,hx,map_mul]
  · intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [hc,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,MvPolynomial.map_C]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp => rw [map_mul,map_mul,hp,hx,constantCoeff_C,map_mul,MvPolynomial.map_X]
  intro q n
  have hm (s : σ →₀ ℕ) (a : ℝ⟦X⟧) :
      coeff n (φ (MvPolynomial.monomial s a)) = MvPolynomial.monomial s (coeff n a) := by
    rw [MvPolynomial.monomial_eq,MvPolynomial.monomial_eq,map_mul,hc]
    simp only [Finsupp.prod,map_prod,map_pow,hx]
    simp only [← map_pow,← map_prod,coeff_mul_C,coeff_map]
  conv_lhs => arg 1;arg 2;arg 2;rw [q.as_sum]
  rw [map_sum,map_sum]
  apply MvPolynomial.support_sum.trans
  intro s hs
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hs
  rw [hm] at h
  exact Finset.singleton_subset_iff.mpr hi (MvPolynomial.support_monomial_subset h)
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

lemma first_variation (D : R⟦X⟧) (P : Fin m → R⟦X⟧) (f g : R)
    (he : D^2*(C f+X*C (2*g)) = ∑ i, (P i)^2) :
    (constantCoeff D)^2*g + (coeff 1 D)*constantCoeff D*f =
      ∑ i, coeff 1 (P i) * constantCoeff (P i) := by
  have h := congrArg (coeff 1) he
  have hs (p : R⟦X⟧) : coeff 1 (p^2) = 2*(coeff 1 p*constantCoeff p) := by
    rw [sq,coeff_one_mul,two_mul]
  rw [coeff_one_mul,hs,map_add,map_add,coeff_one_mul,map_mul,map_pow,map_sum] at h
  simp only [constantCoeff_C,constantCoeff_X,zero_mul,add_zero,coeff_one_X,coeff_C,
    one_ne_zero,↓reduceIte,zero_add,one_mul,mul_zero,hs,← Finset.mul_sum] at h
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  linear_combination h
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise

/-- In the linearized identities, the starting solution is independent
of the direction and differentiation can only remove monomials. -/
theorem tangent (S : Finset (σ →₀ ℕ)) [DecidableEq σ]
    (hm : m ∈ pythagorasBounds (MvRatFunc σ ℝ)) :
    ∃ (f d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      IsSumSq f ∧ f.support ⊆ S+S ∧ d ≠ 0 ∧ d^2*f = ∑ i, p i^2 ∧
      ∀ g : MvPolynomial σ ℝ, g.support ⊆ S+S →
        ∃ (b : MvPolynomial σ ℝ) (u : Fin m → MvPolynomial σ ℝ),
          b.support ⊆ d.support ∧ (∀ i, (u i).support ⊆ (p i).support) ∧
          d^2*g + b*d*f = ∑ i, u i*p i := by
  obtain ⟨f,d,p,hf,hS,hd,hp,H⟩ := deform S hm
  obtain ⟨φ,hc,hx,hz,hs⟩ := series_swap σ
  refine ⟨f,d,p,hf,hS,hd,hp,?_⟩
  intro g hg
  have hh : (MvPolynomial.map C (2*g)).support ⊆ S+S := by
    apply (MvPolynomial.support_map_subset _ _).trans
    rw [two_mul]
    exact MvPolynomial.support_add.trans (Finset.union_subset hg hg)
  obtain ⟨D,P,hD,eD,hP,e⟩ := H _ hh
  have he := congrArg φ e
  rw [map_mul,map_pow,map_add,hc,map_mul,hx,hc,map_sum] at he
  simp only [map_pow] at he
  have a : constantCoeff (φ D) = d := (hz _).trans hD
  have c (i) : constantCoeff (φ (P i)) = p i := (hz _).trans (hP i).1
  refine ⟨coeff 1 (φ D),fun i => coeff 1 (φ (P i)),(hs _ _).trans eD.subset,
    fun i => (hs _ _).trans (hP i).2.subset,?_⟩
  simpa only [a,c,Function.comp_apply] using first_variation (φ D) (φ ∘ P) f g he
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial
lemma trim [DecidableEq σ] (f d g : MvPolynomial σ ℝ)
    (p u : Fin m → MvPolynomial σ ℝ) (b : MvPolynomial σ ℝ)
    (h : d^2*f = ∑ i, p i^2)
    (hb : b.support ⊆ d.support) (hu : ∀ i, (u i).support ⊆ (p i).support)
    (e : d^2*g+b*d*f = ∑ i, u i*p i)
    (s : σ →₀ ℕ) (hs : s ∈ d.support) :
    ∃ (c : MvPolynomial σ ℝ) (v : Fin m → MvPolynomial σ ℝ),
      c.support ⊆ d.support.erase s ∧ (∀ i, (v i).support ⊆ (p i).support) ∧
      d^2*g = ∑ i, v i*p i - c*(d*f) := by
  let r := MvPolynomial.coeff s b / MvPolynomial.coeff s d
  let z : MvPolynomial σ ℝ := MvPolynomial.C r
  have hsub (x y : MvPolynomial σ ℝ) (hy : y.support ⊆ x.support) :
      (y-z*x).support ⊆ x.support := by
    intro t ht
    by_contra he
    apply MvPolynomial.mem_support_iff.mp ht
    rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,MvPolynomial.notMem_support_iff.mp he,
      MvPolynomial.notMem_support_iff.mp (fun h => he (hy h)),mul_zero,sub_zero]
  refine ⟨b-z*d,fun i => u i-z*p i,?_,fun i => hsub _ _ (hu i),?_⟩
  · intro t ht
    refine Finset.mem_erase.mpr ⟨?_,hsub _ _ hb ht⟩
    intro H;subst t
    apply MvPolynomial.mem_support_iff.mp ht
    rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (MvPolynomial.mem_support_iff.mp hs)).symm
  have he : ∑ i, (u i-z*p i)*p i = (∑ i, u i*p i)-z*(∑ i, p i^2) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,← h,← e];ring
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial

lemma in_span (B : Submodule ℝ (MvPolynomial σ ℝ))
    (u p : MvPolynomial σ ℝ) (T : Finset (σ →₀ ℕ))
    (hu : u.support ⊆ T) (h : ∀ t ∈ T, monomial t 1 * p ∈ B) : u*p ∈ B := by
  rw [u.as_sum,Finset.sum_mul]
  apply B.sum_mem
  intro t ht
  have hm := B.smul_mem (MvPolynomial.coeff t u) (h _ (hu ht))
  rwa [MvPolynomial.smul_eq_C_mul,← mul_assoc,C_mul_monomial,mul_one] at hm

lemma many (S : Finset (σ →₀ ℕ)) (d : MvPolynomial σ ℝ) (hd : d ≠ 0)
    [Fintype ι] (b : ι → MvPolynomial σ ℝ)
    (h : ∀ s ∈ S, d^2*monomial s 1 ∈ Submodule.span ℝ (Set.range b)) :
    S.card ≤ Fintype.card ι := by
  let B := Submodule.span ℝ (Set.range b)
  have : Module.Finite ℝ B := Module.Finite.span_of_finite ℝ (Set.finite_range b)
  let v : ↥S → B := fun s => ⟨d^2*monomial s.val 1,h _ s.property⟩
  have he : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp B.subtype
    have l := (basisMonomials σ ℝ).linearIndependent.comp
      (fun s : ↥S => s.val) Subtype.val_injective
    rw [coe_basisMonomials] at l
    exact l.map' (LinearMap.mulLeft ℝ (d^2))
      (LinearMap.ker_eq_bot.mpr (fun _ _ e => mul_left_cancel₀ (pow_ne_zero 2 hd) e))
  have hc : Module.finrank ℝ B ≤ Fintype.card ι := finrank_range_le_card b
  simpa only [Fintype.card_coe] using he.fintype_card_le_finrank.trans hc
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial

lemma count [DecidableEq σ] (T : Finset (σ →₀ ℕ))
    (f d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ)
    (hd : d ≠ 0) (h : d^2*f = ∑ i, p i^2)
    (H : ∀ g : MvPolynomial σ ℝ, g.support ⊆ T →
        ∃ (b : MvPolynomial σ ℝ) (u : Fin m → MvPolynomial σ ℝ),
          b.support ⊆ d.support ∧ (∀ i, (u i).support ⊆ (p i).support) ∧
          d^2*g + b*d*f = ∑ i, u i*p i) :
    T.card+1 ≤ d.support.card + ∑ i, (p i).support.card := by
  obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hd
  let I := (Σ i : Fin m, ↥((p i).support)) ⊕ ↥(d.support.erase s)
  let a : I → MvPolynomial σ ℝ := Sum.elim
    (fun ij => monomial ij.2.val 1 * p ij.1) (fun t => monomial t.val 1 * (d*f))
  have hc : T.card ≤ Fintype.card I := by
    apply many T d hd a
    intro t ht
    obtain ⟨b,u,hb,hu,e⟩ := H (monomial t 1)
      (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr ht))
    obtain ⟨c,v,hc,hv,hg⟩ := trim f d _ p u b h hb hu e s hs
    rw [hg]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
    · apply in_span _ _ _ _ (hv i)
      exact fun z hz => Submodule.subset_span ⟨Sum.inl ⟨i,⟨z,hz⟩⟩,rfl⟩
    · apply in_span _ _ _ _ hc
      exact fun z hz => Submodule.subset_span ⟨Sum.inr ⟨z,hz⟩,rfl⟩
  simp only [I,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,
    Finset.card_erase_of_mem hs] at hc
  have : 0 < d.support.card := Finset.card_pos.mpr ⟨s,hs⟩
  omega
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise
open MvPolynomial

/-- The polynomial has full support, and the argument applies to every
presentation of that polynomial, including minimum length presentations. -/
theorem rich (S : Finset (σ →₀ ℕ)) [DecidableEq σ] :
    ∃ f : MvPolynomial σ ℝ, IsSumSq f ∧ f.support = S+S ∧
      ∀ (m : ℕ) (d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      d^2*f = ∑ i, p i^2 →
      ∀ G : MvPolynomial σ ℝ⟦X⟧, G.support ⊆ S+S →
        ∃ (D : MvPolynomial σ ℝ⟦X⟧) (P : Fin m → MvPolynomial σ ℝ⟦X⟧),
          MvPolynomial.map PowerSeries.constantCoeff D = d ∧ D.support = d.support ∧
          (∀ i, MvPolynomial.map PowerSeries.constantCoeff (P i) = p i ∧ (P i).support = (p i).support) ∧
          D^2 * (MvPolynomial.map PowerSeries.C f + MvPolynomial.C PowerSeries.X * G) = ∑ i, P i^2 := by
  obtain ⟨f,hs,hmf,hf⟩ := flexible S
  refine ⟨f,hs,Finset.Subset.antisymm hmf ?_,?_⟩
  · intro t ht
    obtain ⟨g,_,e⟩ := hf (monomial t 1)
      (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr ht))
    by_contra ht'
    have h := congrArg (MvPolynomial.coeff t) e
    rw [MvPolynomial.coeff_map,MvPolynomial.coeff_add,MvPolynomial.coeff_map,
      MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_pos rfl,
      MvPolynomial.notMem_support_iff.mp ht',map_zero,map_zero,zero_add,mul_one] at h
    exact PowerSeries.X_ne_zero h.symm
  intro m d p he G hG
  obtain ⟨g,hg,ha⟩ := hf G hG
  refine ⟨MvPolynomial.map g d,fun i => MvPolynomial.map g (p i),map_back g hg _,
    MvPolynomial.support_map_of_injective _ g.injective,fun i =>
      ⟨map_back g hg _,MvPolynomial.support_map_of_injective _ g.injective⟩,?_⟩
  rw [← ha,← map_pow,← map_mul,he,map_sum]
  simp only [map_pow]
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise
/-- A single SOS polynomial for each shape forces all its presentations to
have a full set of independent perturbations of the right hand side. -/
theorem rich_tangent (S : Finset (σ →₀ ℕ)) [DecidableEq σ] :
    ∃ f : MvPolynomial σ ℝ, IsSumSq f ∧ f.support = S+S ∧
      ∀ (m : ℕ) (d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      d^2*f = ∑ i, p i^2 →
      ∀ g : MvPolynomial σ ℝ, g.support ⊆ S+S →
        ∃ (b : MvPolynomial σ ℝ) (u : Fin m → MvPolynomial σ ℝ),
          b.support ⊆ d.support ∧ (∀ i, (u i).support ⊆ (p i).support) ∧
          d^2*g + b*d*f = ∑ i, u i*p i := by
  obtain ⟨f,hf,hS,hh⟩ := rich S
  obtain ⟨φ,hc,hx,hz,hs⟩ := series_swap σ
  refine ⟨f,hf,hS,?_⟩
  intro m d p hp
  have H := hh m d p hp
  intro g hg
  have hh : (MvPolynomial.map C (2*g)).support ⊆ S+S := by
    apply (MvPolynomial.support_map_subset _ _).trans
    rw [two_mul]
    exact MvPolynomial.support_add.trans (Finset.union_subset hg hg)
  obtain ⟨D,P,hD,eD,hP,e⟩ := H _ hh
  have he := congrArg φ e
  rw [map_mul,map_pow,map_add,hc,map_mul,hx,hc,map_sum] at he
  simp only [map_pow] at he
  have a : constantCoeff (φ D) = d := (hz _).trans hD
  have c (i) : constantCoeff (φ (P i)) = p i := (hz _).trans (hP i).1
  refine ⟨coeff 1 (φ D),fun i => coeff 1 (φ (P i)),(hs _ _).trans eD.subset,
    fun i => (hs _ _).trans (hP i).2.subset,?_⟩
  simpa only [a,c,Function.comp_apply] using first_variation (φ D) (φ ∘ P) f g he

/-- A lower bound for the total number of nonzero coefficients of
numerators and a common denominator, with no degree constraints. -/
theorem presentation_cost (S : Finset (σ →₀ ℕ)) [DecidableEq σ] :
    ∃ f : MvPolynomial σ ℝ, IsSumSq f ∧ f.support = S+S ∧
      ∀ (m : ℕ) (d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      d ≠ 0 → d^2*f = ∑ i, p i^2 →
      (S+S).card+1 ≤ d.support.card + ∑ i, (p i).support.card := by
  obtain ⟨f,hf,hS,h⟩ := rich_tangent S
  exact ⟨f,hf,hS,fun m d p hd hp => count _ f d p hd hp (h m d p hp)⟩
end
end PfisterJets

namespace GramSamples
open Finset Polynomial
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2.lean (via LTS Wiki)
-- Credit: @lettucrisp
/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)


end
end GramSamples
/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial
lemma shape (n : ℕ) (j : Fin (n+1)) :
    ∃ φ : MvPolynomial (Fin (n+1)) ℝ →+* Polynomial (MvRatFunc (Fin n) ℝ),
      ∀ p, (φ p).natDegree = p.degreeOf j := by
  let e := Equiv.swap j 0
  let a := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  let φ := (Polynomial.mapRingHom a).comp
    ((finSuccEquiv ℝ n).toRingEquiv.toRingHom.comp (rename e).toRingHom)
  refine ⟨φ,fun p => ?_⟩
  change ((finSuccEquiv ℝ n (rename e p)).map a).natDegree = _
  have ha : Function.Injective a := IsFractionRing.injective _ _
  rw [Polynomial.natDegree_map_eq_of_injective ha,natDegree_finSuccEquiv]
  have h := degreeOf_rename_of_injective (p := p) e.injective j
  rwa [show e j = 0 from Equiv.swap_apply_left _ _] at h

/-- There is no top degree cancellation among real polynomial squares,
in any variable. -/
lemma each_le {n : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    2 * (p i).degreeOf j ≤ (∑ k, p k^2).degreeOf j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨φ,hφ⟩ := shape n j
    rw [← hφ,← hφ,map_sum]
    simp only [map_pow]
    by_cases h : φ (p i) = 0
    · simp [h]
    have hn := GramSamples.sum_sq_ne_zero_and_natDegree
      (fun {_} => GramSamples.anisotropic_mvRatFunc n) (fun k => φ (p k)) ⟨i,h⟩
    rw [hn.2]
    exact Nat.mul_le_mul_left _ (le_sup (f := fun k => (φ (p k)).natDegree) (mem_univ i))
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise
variable {n : ℕ}

/-- All exponent vectors in an axis-parallel box. -/
noncomputable def box (n D : ℕ) : Finset (Fin n →₀ ℕ) :=
  univ.image (fun a : Fin n → Fin (D+1) => Finsupp.equivFunOnFinite.symm fun i => (a i).val)

lemma mem_box {D : ℕ} (s : Fin n →₀ ℕ) : s ∈ box n D ↔ ∀ j, s j ≤ D := by
  simp only [box,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩ j
    change (x j).val ≤ D
    exact Nat.le_of_lt_succ (x j).isLt
  intro h
  refine ⟨fun i => ⟨s i,Nat.lt_succ_of_le (h i)⟩,?_⟩
  exact Finsupp.equivFunOnFinite.symm_apply_apply s

lemma card_box (n D : ℕ) : (box n D).card = (D+1)^n := by
  unfold box
  rw [Finset.card_image_of_injective]
  · simp
  intro x y h
  funext j
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) j)

lemma double_box (n D : ℕ) : box n D + box n D = box n (2*D) := by
  ext x
  rw [mem_box]
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp h
    intro j
    rw [Finsupp.add_apply]
    have := (mem_box _).mp ha j
    have := (mem_box _).mp hb j
    omega
  intro h
  let a := Finsupp.equivFunOnFinite.symm (fun j => min (x j) D)
  let b := Finsupp.equivFunOnFinite.symm (fun j => x j - D)
  refine Finset.mem_add.mpr ⟨a,(mem_box _).mpr fun j => min_le_right _ _,
    b,(mem_box _).mpr ?_,?_⟩
  · intro j
    change x j - D ≤ D
    specialize h j
    omega
  ext j
  rw [Finsupp.add_apply]
  change min (x j) D + (x j - D) = x j
  omega
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open MvPolynomial
variable {n D l : ℕ}

lemma numerator_shape (f d : MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (hf : f.support ⊆ box n (2*D))
    (hd : ∀ j, d.degreeOf j ≤ l) (he : d^2*f = ∑ i, p i^2) (i : Fin m) :
    (p i).support ⊆ box n (D+l) := by
  intro s hs
  apply (mem_box _).mpr
  intro j
  have hb := each_le p i j
  rw [← he] at hb
  have hc := hb.trans (degreeOf_mul_le _ _ _)
  have ha : degreeOf j f ≤ 2*D := degreeOf_le_iff.mpr fun s h => (mem_box _).mp (hf h) j
  have := degreeOf_pow_le j d 2
  have := hd j
  have := monomial_le_degreeOf j hs
  omega

/-- There is one polynomial for each box, independent both of the
number of squares and of the proposed degree cap on a common denominator. -/
theorem box_cost (n D : ℕ) :
    ∃ f : MvPolynomial (Fin n) ℝ, IsSumSq f ∧ f.support = box n (2*D) ∧
      ∀ (m l : ℕ) (d : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ),
      d ≠ 0 → (∀ j, d.degreeOf j ≤ l) → d^2*f = ∑ i, p i^2 →
      (2*D+1)^n + 1 ≤ (l+1)^n + m*(D+l+1)^n := by
  obtain ⟨f,hf,hS,hh⟩ := presentation_cost (box n D)
  rw [double_box] at hS hh
  refine ⟨f,hf,hS,?_⟩
  intro m l d p hd hl he
  have h := hh m d p hd he
  rw [card_box] at h
  apply h.trans
  apply Nat.add_le_add
  · rw [← card_box]
    exact card_le_card fun x hx => (mem_box x).mpr fun j =>
      (monomial_le_degreeOf j hx).trans (hl j)
  have H : ∀ i, (p i).support.card ≤ (D+l+1)^n := by
    intro i
    rw [← card_box]
    exact card_le_card (numerator_shape f d p hS.subset hl he i)
  simpa using (Finset.sum_le_sum (s := univ) (fun i _ => H i))
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
/-- A convenient one-sided power difference bound. -/
lemma increment (x y b : ℕ) (hy : y ≤ x) (hb : x ≤ y + b) (n : ℕ) :
    x^n * x ≤ y^n * x + n*b*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    have h := Nat.mul_le_mul_left (y^n) hb
    have h' := Nat.mul_le_mul_right b (Nat.pow_le_pow_left hy n)
    have H : x^n * x ≤ y^n * y + (n+1)*b*x^n := by
      calc
        _ ≤ y^n * x + n*b*x^n := ih
        _ ≤ y^n*(y+b) + n*b*x^n := Nat.add_le_add_right h _
        _ = y^n*y + n*b*x^n + y^n*b := by ring
        _ ≤ y^n*y + n*b*x^n + x^n*b := Nat.add_le_add_left h' _
        _ = _ := by ring
    calc
      _ ≤ (y^n * y + (n+1)*b*x^n)*x := Nat.mul_le_mul_right x H
      _ = _ := by ring

lemma increment' (x y b : ℕ) (hy : y ≤ x) (hb : x ≤ y+b) (n : ℕ) :
    x^(n+1) ≤ y^(n+1) + (n+1)*b*x^n := by
  rw [pow_succ,pow_succ]
  calc
    _ ≤ y^n*x + n*b*x^n := increment _ _ _ hy hb n
    _ ≤ y^n*(y+b) + n*b*x^n := Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _
    _ = y^n*y + n*b*x^n + y^n*b := by ring
    _ ≤ y^n*y + n*b*x^n + x^n*b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hy n)) _
    _ = _ := by ring
end
end PfisterJets

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
lemma degree_growth {n D l m : ℕ} (hm : m < 2^n)
    (h : (2*D+1)^n + 1 ≤ (l+1)^n + m*(D+l+1)^n) :
    D < n*2^n*(l+1) := by
  cases n with
  | zero => simp at hm;subst m;simp at h
  | succ n =>
    let x := D+l+1
    have h₁ : (m+1)*x^(n+1) ≤ (2*x)^(n+1) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ hm
    have h₂ : (2*x)^(n+1) ≤ (2*D+1)^(n+1) + (n+1)*2^(n+1)*(l+1)*x^n := by
      calc
        _ ≤ (2*D+1)^(n+1) + (n+1)*(2*(l+1))*(2*x)^n :=
          increment' _ _ _ (by unfold x;omega) (by unfold x;omega) _
        _ = _ := by rw [mul_pow,pow_succ 2];ring
    have h₃ : (l+1)^(n+1) ≤ (l+1)*x^n := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold x;omega) n)
    by_contra! hle
    have h₄ := Nat.mul_le_mul_right (x^n) hle
    change (2*D+1)^(n+1) + 1 ≤ (l+1)^(n+1) + m*x^(n+1) at h
    have h₅ : (m+1)*x^(n+1) = m*x^(n+1) + D*x^n + (l+1)*x^n := by
      rw [pow_succ];unfold x;ring
    omega

/-- When m is strictly below Pfister's bound, one cannot represent all
box examples even with linearly growing denominator degree below this rate. -/
theorem costly (n D : ℕ) :
    ∃ f : MvPolynomial (Fin n) ℝ, IsSumSq f ∧ f.support = box n (2*D) ∧
      ∀ (m l : ℕ) (d : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ),
      m < 2^n → d ≠ 0 → (∀ j, d.degreeOf j ≤ l) → d^2*f = ∑ i, p i^2 →
      D < n*2^n*(l+1) := by
  obtain ⟨f,hf,hs,h⟩ := box_cost n D
  exact ⟨f,hf,hs,fun m l d p hm hd hl he => degree_growth hm (h m l d p hd hl he)⟩
end
end PfisterJets

