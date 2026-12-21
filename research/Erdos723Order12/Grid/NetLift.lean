import AffineCompletion

/-! Integer marginals of all thirteen directions of an order-twelve affine chart. -/
namespace OrderTwelveGrid.NetLift

open scoped BigOperators

private abbrev Fiber (f : Reading) (d : Direction) (s : Symbol) :=
    {x : Cell // f d x = s}

private noncomputable def cross (f : Reading) (orth : Orthogonal f)
    (d e : Direction) (ne : d ≠ e) (s : Symbol) : Fiber f d s ≃ Symbol := by
  classical
  apply Equiv.ofBijective (fun x => f e x.val)
  constructor
  · intro x y eq
    exact Subtype.ext ((orth d e ne s (f e y.val)).unique ⟨x.prop, eq⟩ ⟨y.prop, rfl⟩)
  · intro t
    obtain ⟨x, h, _⟩ := orth d e ne s t
    exact ⟨⟨x, h.1⟩, h.2⟩

private theorem lineTotal (f : Reading) (orth : Orthogonal f)
    (a : Direction → Symbol → ℤ) (zero : ∀ j, ∑ t, a j t = 0)
    (d : Direction) (s : Symbol) :
    ∑ x : Fiber f d s, ∑ j, a j (f j x.val) = 12 * a d s := by
  classical
  rw [Finset.sum_comm]
  have h (j : Direction) : (∑ x : Fiber f d s, a j (f j x.val)) =
      if j = d then 12 * a d s else 0 := by
    split_ifs with eq
    · subst j
      have card : Fintype.card (Fiber f d s) = 12 :=
        (Fintype.card_congr (fiberEquiv f orth d s)).trans (Fintype.card_fin _)
      simp [fun (x : Fiber f d s) => x.prop, card]
    · let equiv := cross f orth d j (Ne.symm eq) s
      have b : (∑ x : Fiber f d s, a j (equiv x)) = ∑ t, a j t := equiv.sum_comp (a j)
      exact b.trans (zero j)
  simp_rw [h]
  simp

theorem fiberEvalTotal (f : Reading) (orth : Orthogonal f)
    (a : Direction → Symbol → ℤ) (zero : ∀ j, ∑ t, a j t = 0)
    (d : Direction) (s : Symbol) :
    (∑ x : {x : Cell // f d x = s}, ∑ j, a j (f j x.val)) = 12 * a d s :=
  lineTotal f orth a zero d s

/-- A relation modulo twelve has an integral point weighting with exactly the
    specified line marginals, up to the common constant. -/
theorem integerMarginals (f : Reading) (orth : Orthogonal f)
    (a : Direction → Symbol → ℤ) (zero : ∀ j, ∑ t, a j t = 0)
    (c : ℤ) (rel : ∀ x : Cell, 12 ∣ (∑ j, a j (f j x)) - c) :
    ∃ z : Cell → ℤ, (∀ d s, ∑ x : {x : Cell // f d x = s}, z x.val = a d s - c) ∧
      ∑ x, z x = -12 * c := by
  classical
  choose z hz using rel
  have margins (d : Direction) (s : Symbol) :
      ∑ x : Fiber f d s, z x.val = a d s - c := by
    have scaled := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fiber f d s)))
      rfl (fun x _ => hz x.val)
    have card : Fintype.card (Fiber f d s) = 12 :=
      (Fintype.card_congr (fiberEquiv f orth d s)).trans (Fintype.card_fin _)
    rw [Finset.sum_sub_distrib, lineTotal f orth a zero, ← Finset.mul_sum] at scaled
    simp only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] at scaled
    omega
  refine ⟨z, margins, ?_⟩
  let d : Direction := 0
  let e := Equiv.sigmaFiberEquiv (f d)
  have h : (∑ x : (s : Symbol) × Fiber f d s, z (e x)) = ∑ x, z x := e.sum_comp z
  rw [← h, Fintype.sum_sigma]
  change (∑ s : Symbol, ∑ x : Fiber f d s, z x.val) = _
  simp_rw [margins]
  simp [Finset.sum_sub_distrib, zero, Symbol]

/-- Summing the marginals through a point counts each other cell once. -/
theorem pointMarginals (f : Reading) (orth : Orthogonal f) (z : Cell → ℤ) (x : Cell) :
    (∑ d : Direction, ∑ y : Cell, if f d y = f d x then z y else 0) =
      12 * z x + ∑ y, z y := by
  classical
  rw [Finset.sum_comm]
  have mult (y : Cell) : (∑ d : Direction, if f d y = f d x then z y else 0) =
      (if y = x then 12 * z x else 0) + z y := by
    by_cases eq : y = x
    · subst y
      simp [Direction]
      ring
    · obtain ⟨j, hj, unique⟩ := joinOfOrthogonal f orth y x eq
      have h (d : Direction) : f d y = f d x ↔ d = j :=
        ⟨unique d, fun v => v ▸ hj⟩
      simp [h, eq]
  simp_rw [mult]
  rw [Finset.sum_add_distrib]
  simp

#print axioms integerMarginals
#print axioms pointMarginals

end OrderTwelveGrid.NetLift
