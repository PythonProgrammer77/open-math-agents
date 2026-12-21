import TernaryStructure

/-! Signed line shifts act on the actual incidence row code. Their marked flags
can be transported and bounded by the maximum number of target lines per word. -/
open Configuration Finset Matrix
open scoped Classical
namespace SignedTwelve

noncomputable abbrev incidenceRows (P L : Type) [Membership P L] [Fintype L] :=
  LinearMap.range (ternaryMatrix P L)ᵀ.mulVecLin

noncomputable def lineGenerator {P L : Type} [Membership P L] [Fintype L] (l : L) :
    incidenceRows P L := by
  refine ⟨(ternaryMatrix P L) l, Pi.single l 1, ?_⟩
  exact Matrix.mulVec_single_one _ _

noncomputable def signedLineShift {P L : Type} [Membership P L] [Fintype L]
    (l : L) (s : K) : incidenceRows P L ≃ incidenceRows P L :=
  Equiv.addRight (s • lineGenerator l)

theorem signedLineShift_apply {P L : Type} [Membership P L] [Fintype L]
    (l : L) (s : K) (x : incidenceRows P L) (p : P) :
    (signedLineShift l s x).val p = x.val p + s * (if p ∈ l then 1 else 0) := rfl

theorem signedLineShift_three {P L : Type} [Membership P L] [Fintype L]
    (l : L) (s : K) (x : incidenceRows P L) :
    signedLineShift l s (signedLineShift l s (signedLineShift l s x)) = x := by
  apply Subtype.ext
  funext p
  simp only [signedLineShift_apply]
  generalize s * (if p ∈ l then 1 else 0) = a
  calc
    _ = x.val p + (3 : K) * a := by ring
    _ = _ := by rw [show (3 : K) = 0 by decide, zero_mul, add_zero]

noncomputable def markedShiftInjection {W L : Type} (src dst : Finset W)
    (A B : W → Finset L) (shift : L → W ≃ W)
    (lands : ∀ x ∈ src, ∀ l ∈ A x, shift l x ∈ dst ∧ l ∈ B (shift l x)) :
    (Σ x : ↥src, ↥(A x.val)) ↪ (Σ y : ↥dst, ↥(B y.val)) where
  toFun f := ⟨⟨shift f.2.val f.1.val, (lands _ f.1.property _ f.2.property).1⟩,
             ⟨f.2.val, (lands _ f.1.property _ f.2.property).2⟩⟩
  inj' := by
    rintro ⟨⟨x,hx⟩,⟨l,hl⟩⟩ ⟨⟨y,hy⟩,⟨m,hm⟩⟩ eq
    have em : l = m := congrArg (fun f : Σ z : ↥dst, ↥(B z.val) => f.2.val) eq
    subst m
    have ev : shift l x = shift l y :=
      congrArg (fun f : Σ z : ↥dst, ↥(B z.val) => f.1.val) eq
    have ex := (shift l).injective ev
    subst y
    rfl

theorem signed_transport_bound {U L T : Type} [Fintype U] [Fintype T]
    (V : T → Type) [∀ t, Fintype (V t)]
    (A : U → T → Finset L) (B : ∀ t, V t → Finset L)
    (move : ∀ t, (Σ x : U, ↥(A x t)) ↪ (Σ y : V t, ↥(B t y)))
    (weight cap : T → ℕ) (moment : ℕ)
    (source : ∀ x, ∑ t, weight t * (A x t).card = moment)
    (target : ∀ t y, (B t y).card ≤ cap t) :
    Fintype.card U * moment ≤ ∑ t, weight t * (Fintype.card (V t) * cap t) := by
  classical
  have perType (t : T) : ∑ x, (A x t).card ≤ Fintype.card (V t) * cap t := by
    have h := Fintype.card_le_of_injective (move t) (move t).injective
    simp only [Fintype.card_sigma, Fintype.card_coe] at h
    calc
      _ ≤ ∑ y, (B t y).card := h
      _ ≤ ∑ _y : V t, cap t := Finset.sum_le_sum (fun y _ => target t y)
      _ = _ := by simp
  calc
    _ = ∑ _x : U, moment := by simp
    _ = ∑ x : U, ∑ t, weight t * (A x t).card := by simp only [source]
    _ = ∑ t, weight t * ∑ x, (A x t).card := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun t _ => Nat.mul_le_mul_left _ (perType t))

end SignedTwelve
#print axioms SignedTwelve.signedLineShift_three
#print axioms SignedTwelve.markedShiftInjection
#print axioms SignedTwelve.signed_transport_bound
