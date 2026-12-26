import Mathlib

/-!
# MO 99052. Generators of the ideal of a coordinatewise square
Coefficients may lie in a subfield of the field of point coordinates.
Apply the image theorem to the affine cone in the projective setting.
-/

noncomputable section
open MvPolynomial
namespace SquareImage
variable {σ ι k K : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [Field k] [Field K] [Algebra k K]
local notation "R" => MvPolynomial σ k

def part (t : Finset σ) : R := ∏ i ∈ t, X i

omit [Fintype σ] in
/-- Split every monomial into its parity vector and an even factor. -/
theorem splitMono (u : σ →₀ ℕ) (a : k) :
    ∃ (t : Finset σ) (q : R), monomial u a = expand 2 q * part t := by
  apply induction_on_monomial (motive := fun p : R =>
    ∃ (t : Finset σ) (q : R), p = expand 2 q * part t)
  · intro b
    exact ⟨∅, C b, by simp [part]⟩
  · rintro p i ⟨t, q, rfl⟩
    by_cases h : i ∈ t
    · refine ⟨t.erase i, q * X i, ?_⟩
      have ht : part t = part (k := k) (t.erase i) * X i :=
        (Finset.prod_erase_mul t X h).symm
      rw [ht, map_mul, expand_X]
      ring
    · refine ⟨insert i t, q, ?_⟩
      rw [part, part, Finset.prod_insert h]
      ring

theorem splitPolynomial (p : R) :
    ∃ c : Finset σ → R, ∑ t, expand 2 (c t) * part t = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨t, q, h⟩ := splitMono u a
    refine ⟨fun s => if s = t then q else 0, ?_⟩
    rw [Finset.sum_eq_single t]
    · simpa using h.symm
    · intro s _ hs
      simp [hs]
    · simp
  | add p q hp hq =>
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨d, rfl⟩ := hq
    exact ⟨fun t => c t + d t, by simp [add_mul, Finset.sum_add_distrib]⟩

variable (f : ι → MvPolynomial σ k)
local notation "D" => (ι → Finset σ → R)

/-- A polynomial syzygy, with the output coordinate placed first. -/
def relations : Submodule R (R × D) where
  carrier := {u | ∑ i, (∑ t, expand 2 (u.2 i t) * part t) * f i = expand 2 u.1}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    simp [add_mul, Finset.sum_add_distrib, hu, hv]
  smul_mem' := by
    intro a u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul,
      mul_assoc, ← Finset.mul_sum, hu]

theorem contraction (g : R) :
    expand 2 g ∈ Ideal.span (Set.range f) ↔ ∃ c : D, (g, c) ∈ relations f := by
  change expand 2 g ∈ Submodule.span R (Set.range f) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨b,hb⟩
    choose c hc using fun i => splitPolynomial (b i)
    refine ⟨c, ?_⟩
    change ∑ i, (∑ t, expand 2 (c i t) * part t) * f i = _
    simpa only [hc, smul_eq_mul] using hb
  · rintro ⟨c,hc⟩
    exact ⟨fun i => ∑ t, expand 2 (c i t) * part t, hc⟩

omit [DecidableEq σ] in
/-- The syzygy module has a finite set of generators. -/
theorem finite_relations : (relations f).FG :=
  IsNoetherian.noetherian _

/-- Project any generating set of syzygies to obtain the whole image ideal. -/
theorem image_generators (V : Set (σ → K))
    (hV : vanishingIdeal k V = Ideal.span (Set.range f))
    (G : Set (R × D)) (hG : Submodule.span R G = relations f) :
    vanishingIdeal k ((fun x => x ^ 2) '' V) = Ideal.span (Prod.fst '' G) := by
  change vanishingIdeal k _ =
    Submodule.span R ((LinearMap.fst R R D) '' G)
  rw [← Submodule.map_span, hG]
  ext g
  have h : g ∈ vanishingIdeal k ((fun x => x ^ 2) '' V) ↔
      expand 2 g ∈ vanishingIdeal k V := by
    simp [mem_vanishingIdeal_iff, aeval_expand]
  rw [h, hV, contraction, Submodule.mem_map]
  exact ⟨fun ⟨c,hc⟩ => ⟨(g,c),hc,rfl⟩, by
    rintro ⟨⟨a,b⟩,hab,he⟩
    change a = g at he
    exact ⟨b, he ▸ hab⟩⟩

end SquareImage
