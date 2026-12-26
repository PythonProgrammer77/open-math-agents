import FormalConjectures.Paper.SerreUniformity

/-!
# A degree criterion for Serre uniformity

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: P. Lemos, Serre's uniformity conjecture for elliptic curves with
rational cyclic isogenies, introduction. https://arxiv.org/pdf/1702.01985#page=1

First, an elementary bound valid for all characteristic-zero fields:
there are at most p² points killed by an odd prime p. For a point P,
use T = 1/x(P) and write T x(nP) = A(T)/B(T) after cross multiplication.
The polynomials have degree at most 3n²-2 and B(0) = n² A(0) ≠ 0.
For p = 2m+1, compare n = m and n = m+1. A nonzero polynomial
of degree below 3p²/2 vanishes at the relevant T. Opposite points
share an x-coordinate. This rules out dimension three or more.

Next, let a nontrivial equivariant alternating multiplicative pairing be given.
It supplies the lower bound on dimension and the cyclotomic action.
An invariant line would give low degree x-coordinates. A pair of
coordinates giving a degree divisible by p supplies an element of order p
in the image, hence shears in two independent directions. Together these
facts give the full image without invoking a subgroup classification.
-/
namespace TorsionPlanes
noncomputable section

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma tangent_identity {x y : K} (h : W.toAffine.Nonsingular x y)
    (hn : y ≠ W.toAffine.negY x y) :
    W.toAffine.addX x x (W.toAffine.slope x x y y) *
      (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  have eq := (equation_iff _ _).mp h.1
  have he : 4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ = (y - W.toAffine.negY x y)^2 := by
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
    linear_combination -4 * eq
  rw [he, slope_of_Y_ne rfl hn, addX]
  field_simp [sub_ne_zero.mpr hn]
  simp only [WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,negY]
  linear_combination -(8*x + W.a₁^2 + 4*W.a₂) * eq

lemma secant_identity {x y z w : K} (h : W.toAffine.Nonsingular x y)
    (k : W.toAffine.Nonsingular z w) (hn : x ≠ z) :
    (W.toAffine.addX x z (W.toAffine.slope x z y w) +
      W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  have eq := (equation_iff _ _).mp h.1
  have eq' := (equation_iff _ _).mp k.1
  rw [slope_of_X_ne hn, slope_of_X_ne hn, addX, addX]
  field_simp [sub_ne_zero.mpr hn]
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
  linear_combination 2 * eq + 2 * eq'

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma double_identity (P : W.toAffine.Point) (hp : P ≠ 0) (h2 : P + P ≠ 0) :
    let x := P.xRep 0
    (P+P).xRep 0 * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have hn : y ≠ W.toAffine.negY x y := fun he => h2 (Point.add_self_of_Y_eq he)
    rw [Point.add_self_of_Y_ne hn]
    exact tangent_identity h hn

lemma both_identity (P Q : W.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P + Q ≠ 0) (hd : P - Q ≠ 0) :
    let x := P.xRep 0
    let z := Q.xRep 0
    ((P+Q).xRep 0 + (P-Q).xRep 0) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w k =>
      have hn : x ≠ z := by
        intro h'
        rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp h' with he | he
        · exact hd (sub_eq_zero.mpr he)
        · exact hs (eq_neg_iff_add_eq_zero.mp he)
      rw [Point.add_of_X_ne hn,sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hn]
      exact secant_identity h k hn

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma even_relation (x y t a b : K)
    (he : a = t*x*b)
    (hd : y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈) :
    a^4 - W.b₄*t^2*a^2*b^2 - 2*W.b₆*t^3*a*b^3 - W.b₈*t^4*b^4 =
    t*y*(4*a^3*b + W.b₂*t*a^2*b^2 + 2*W.b₄*t^2*a*b^3 + W.b₆*t^3*b^4) := by
  subst a
  linear_combination -(t^4*b^4)*hd

lemma odd_relation (x z y t a b c d : K)
    (he : a = t*x*b) (hf : c = t*z*d)
    (hd : (y + t⁻¹) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) (ht : t ≠ 0) :
    2*a*c*(a*d+b*c)+W.b₂*t*a*c*b*d+W.b₄*t^2*(a*d+b*c)*b*d+
      W.b₆*t^3*(b*d)^2-(a*d-b*c)^2 = t*y*(a*d-b*c)^2 := by
  subst a c
  have h : (t*y+1)*(x-z)^2 = t*(2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) := by
    rw [← hd, ← mul_assoc, mul_add, mul_inv_cancel₀ ht]
  linear_combination -(t^2*b^2*d^2)*h

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma even_polys (W : WeierstrassCurve K) (A B : K[X]) (m : ℕ)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) (n : ℕ)
    (h0 : A.eval 0 ≠ 0) (h1 : B.eval 0 = (n : K)^2 * A.eval 0) :
    ∃ U V : K[X], U.natDegree ≤ 4*m+4 ∧ V.natDegree ≤ 4*m+4 ∧
      U.eval 0 ≠ 0 ∧ V.eval 0 = (↑(2*n) : K)^2 * U.eval 0 ∧
      ∀ x y t : K, A.eval t = t*x*B.eval t →
        y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) = x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ →
          U.eval t = t*y*V.eval t := by
  refine ⟨A^4-C W.b₄*X^2*A^2*B^2-2*C W.b₆*X^3*A*B^3-C W.b₈*X^4*B^4,
    4*A^3*B+C W.b₂*X*A^2*B^2+2*C W.b₄*X^2*A*B^3+C W.b₆*X^3*B^4, ?_,?_,?_,?_,?_⟩
  · compute_degree
    omega
  · compute_degree
    omega
  · simp [h0]
  · simp [h1]
    ring
  · intro x y t hx hy
    simpa only [eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add] using
      even_relation (W := W) x y t _ _ hx hy

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma odd_polys (W : WeierstrassCurve K) (A B D F : K[X]) (m l : ℕ)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m)
    (hd : D.natDegree ≤ l) (hf : F.natDegree ≤ l) (n : ℕ)
    (h0 : A.eval 0 ≠ 0) (h1 : B.eval 0 = (n : K)^2 * A.eval 0)
    (h2 : D.eval 0 ≠ 0) (h3 : F.eval 0 = (↑(n+1) : K)^2 * D.eval 0) :
    ∃ U V : K[X], U.natDegree ≤ 2*m+2*l+3 ∧ V.natDegree ≤ 2*m+2*l+3 ∧
      U.eval 0 ≠ 0 ∧ V.eval 0 = (↑(2*n+1) : K)^2 * U.eval 0 ∧
      ∀ x z y t : K, A.eval t = t*x*B.eval t → D.eval t = t*z*F.eval t →
        (y + t⁻¹) * (x-z)^2 = 2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ →
          t ≠ 0 → U.eval t = t*y*V.eval t := by
  let U := 2*A*D*(A*F+B*D)+C W.b₂*X*A*D*B*F+C W.b₄*X^2*(A*F+B*D)*B*F+
    C W.b₆*X^3*(B*F)^2-(A*F-B*D)^2
  have hu : U.eval 0 = A.eval 0 ^ 2 * D.eval 0 ^ 2 := by
    simp [U,h1,h3]
    ring
  refine ⟨U,(A*F-B*D)^2, ?_,?_,?_,?_,?_⟩
  · unfold U
    compute_degree
    omega
  · compute_degree
    omega
  · rw [hu]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h2)
  · simp [hu,h1,h3]
    ring
  · intro x z y t hx hz hy ht
    simpa only [U,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add] using
      odd_relation (W := W) x z y t _ _ _ _ hx hz hy ht

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma odd_multiples (P : W.toAffine.Point) (n : ℕ) (hn : 0 < n)
    (h : ∀ i : ℕ, 0 < i → i ≤ 2*n+1 → i • P ≠ 0) :
    let x := (n • P).xRep 0
    let z := ((n+1) • P).xRep 0
    (((2*n+1) • P).xRep 0 + P.xRep 0) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  have h₁ : n • P + (n+1) • P = (2*n+1) • P := by
    rw [← add_smul,show n+(n+1) = 2*n+1 by omega]
  have h₂ : n • P - (n+1) • P = -P := by rw [succ_nsmul]; abel
  have r := both_identity (n • P) ((n+1) • P)
    (h _ hn (by omega)) (h _ (by omega) (by omega))
    (by rw [h₁]; exact h _ (by omega) le_rfl)
    (by rw [h₂,neg_ne_zero]; simpa using h 1 (by decide) (by omega))
  rw [h₁,h₂,Point.xRep_neg] at r
  exact r

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- Multiplication on reciprocal coordinates, with slack in the degree bound.
The normalization at zero certifies that different positive multiples
are distinguished identically in characteristic zero. -/
lemma polys_for_multiples (W : WeierstrassCurve K) (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : K[X], A.natDegree ≤ 3*n^2-2 ∧ B.natDegree ≤ 3*n^2-2 ∧
      A.eval 0 ≠ 0 ∧ B.eval 0 = (n : K)^2 * A.eval 0 ∧
      ∀ (P : W.toAffine.Point), (∀ i : ℕ, 0 < i → i ≤ n → i • P ≠ 0) →
        ∀ t : K, t ≠ 0 → t⁻¹ = P.xRep 0 →
          A.eval t = t*(n • P).xRep 0*B.eval t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨1,1,by simp,by simp,by simp,by simp,?_⟩
      intro P _ t ht he
      rw [one_smul,← he,mul_inv_cancel₀ ht,one_mul]
    rcases (show ∃ k : ℕ, 1 ≤ k ∧ (n = 2*k ∨ n = 2*k+1) from ⟨n/2,by omega,by omega⟩)
      with ⟨k,hk,he⟩
    obtain ⟨A,B,ha,hb,ha0,hb0,hr⟩ := ih k (by omega) hk
    rcases he with rfl | rfl
    · obtain ⟨U,V,hu,hv,hu0,hv0,huv⟩ := even_polys W A B _ ha hb k ha0 hb0
      have hd : 4*(3*k^2-2)+4 ≤ 3*(2*k)^2-2 := by
        rw [mul_pow]
        have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
        omega
      refine ⟨U,V,hu.trans hd,hv.trans hd,hu0,hv0,?_⟩
      intro P h t ht he
      have h' := h k hk (by omega)
      rw [mul_smul,two_smul]
      exact huv _ _ _ (hr P (fun i hi hil => h i hi (by omega)) t ht he)
        (double_identity _ h' (by simpa only [mul_smul,two_smul] using h (2*k) (by omega) le_rfl))
    · obtain ⟨D,F,hd,hf,hd0,hf0,hr'⟩ := ih (k+1) (by omega) (by omega)
      obtain ⟨U,V,hu,hv,hu0,hv0,huv⟩ := odd_polys W A B D F _ _ ha hb hd hf k ha0 hb0 hd0 hf0
      have hbnd : 2*(3*k^2-2)+2*(3*(k+1)^2-2)+3 ≤ 3*(2*k+1)^2-2 := by
        rw [add_sq,add_sq,mul_pow]
        have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
        omega
      refine ⟨U,V,hu.trans hbnd,hv.trans hbnd,hu0,hv0,?_⟩
      intro P h t ht he
      exact huv _ _ _ _ (hr P (fun i hi hil => h i hi (by omega)) t ht he)
        (hr' P (fun i hi hil => h i hi (by omega)) t ht he)
        (by rw [he]; exact odd_multiples P k hk h) ht

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- A polynomial of degree less than 3p²/2 vanishes at all reciprocal
nonzero x-coordinates of nonzero p-torsion, for odd prime p. -/
lemma collision_poly [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ f : K[X], f ≠ 0 ∧ 2*f.natDegree+5 ≤ 3*p^2 ∧
      ∀ P : W.toAffine.Point, P ≠ 0 → p • P = 0 → P.xRep 0 ≠ 0 →
        f.eval (P.xRep 0)⁻¹ = 0 := by
  obtain ⟨n,rfl⟩ := hp.odd_of_ne_two (by omega)
  have hn : 1 ≤ n := by omega
  obtain ⟨A,B,ha,hb,ha0,hb0,hr⟩ := polys_for_multiples W n hn
  obtain ⟨D,F,hd,hf,hd0,hf0,hs⟩ := polys_for_multiples W (n+1) (by omega)
  refine ⟨A*F-D*B,?_,?_,?_⟩
  · intro he
    have hh := congrArg (eval 0) he
    have h0 : ((2:K)*n+1)*A.eval 0*D.eval 0 = 0 := by
      simp only [eval_sub,eval_mul,hb0,hf0,eval_zero,Nat.cast_add,Nat.cast_one] at hh
      linear_combination hh
    have hne : (2:K)*n+1 ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hne ha0) hd0 h0
  · have hle : (A*F-D*B).natDegree ≤ (3*n^2-2)+(3*(n+1)^2-2) :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le ha hf)
        (by rw [add_comm]; exact natDegree_mul_le_of_le hd hb))
    rw [add_sq, mul_pow]
    rw [add_sq] at hle
    have : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    omega
  · intro P hP hpP hx
    have : Fact (2*n+1).Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime hpP hP
    have hl (i : ℕ) (hi : 0 < i) (hi' : i ≤ n+1) : i • P ≠ 0 := by
      rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
      exact Nat.not_dvd_of_pos_of_lt hi (by omega)
    have he : (n+1) • P = -(n • P) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← add_smul,show n+1+n = 2*n+1 by omega,hpP]
    rw [eval_sub,eval_mul,eval_mul,
      hr P (fun i hi hi' => hl i hi (by omega)) _ (inv_ne_zero hx) (inv_inv _),
      hs P hl _ (inv_ne_zero hx) (inv_inv _),he,Point.xRep_neg]
    ring

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

omit [Field K] in
lemma signed_fibers {A : Type} [AddCommGroup A] (S : Set K) (hs : S.Finite)
    (g : A → K) (hg : ∀ x, x ≠ 0 → g x ∈ S)
    (hinj : ∀ x y, x ≠ 0 → y ≠ 0 → g x = g y → x = y ∨ x = -y) :
    Finite A ∧ Nat.card A ≤ 2*S.ncard + 1 := by
  let := hs.fintype
  let : LinearOrder A := IsWellOrder.linearOrder WellOrderingRel
  let f : A → Option (Bool × S) :=
    fun a => if h : a = 0 then none else some (decide (a ≤ -a),⟨g a,hg a h⟩)
  have hi : Function.Injective f := by
    intro x y h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp [f,hx,hy] at h
    by_cases hy : y = 0
    · simp [f,hx,hy] at h
    simp only [f,dif_neg hx,dif_neg hy,Option.some.injEq,Prod.mk.injEq] at h
    rcases hinj x y hx hy (congrArg Subtype.val h.2) with he | he
    · exact he
    subst x
    have h' : -y ≤ y ↔ y ≤ -y := by simpa using h.1
    rcases le_total y (-y) with ha | ha
    · exact le_antisymm (h'.mpr ha) ha
    · exact le_antisymm ha (h'.mp ha)
  refine ⟨Finite.of_injective _ hi,?_⟩
  have h := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option, Fintype.card_prod,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  exact h

lemma opposite_of_x {P Q : W.toAffine.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some a b ha => exact Point.X_eq_iff.mp h

lemma no_third_direction [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T < p^3 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  obtain ⟨f,hf,hd,hr⟩ := collision_poly W p hp hp2
  have h : ∀ P : T, P ≠ 0 → (P.val.xRep 0)⁻¹ ∈ insert 0 (f.rootSet K) := by
    intro P hP
    by_cases hx : P.val.xRep 0 = 0
    · simp [hx]
    refine Set.mem_insert_of_mem _ ((mem_rootSet_of_ne hf).mpr ?_)
    simpa using hr P.val (fun hz => hP (Subtype.ext hz))
      (AddSubgroup.torsionBy.nsmul_iff.mp P.property) hx
  obtain ⟨hfi,hc⟩ := signed_fibers _ ((f.rootSet_finite K).insert 0)
    (fun P : T => (P.val.xRep 0)⁻¹) h (by
      intro P Q hP hQ he
      exact (opposite_of_x (fun hz => hP (Subtype.ext hz)) (fun hz => hQ (Subtype.ext hz))
        (inv_injective he)).imp Subtype.ext (fun e => Subtype.ext e))
  refine ⟨hfi,?_⟩
  have hi := Set.ncard_insert_le (0 : K) (f.rootSet K)
  have hj := f.ncard_rootSet_le K
  have ht : 3*p^2 ≤ p^3 := by simpa only [pow_succ' p 2] using Nat.mul_le_mul_right (p^2) (show 3 ≤ p by omega)
  change Nat.card T < _
  omega

end

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma plane_coords (hc : Nat.card V = p^2)
    (hi : LinearIndependent (ZMod p) ![v,w]) (x : V) :
    ∃ a b : ZMod p, a • v + b • w = x := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  let f : ZMod p × ZMod p → V := fun z => z.1 • v + z.2 • w
  have h : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩ (he : a • v + b • w = c • v + d • w)
      have h := LinearIndependent.pair_iff.mp hi (a-c) (b-d) (by
        rw [sub_smul, sub_smul]
        calc
          _ = a • v + b • w - (c • v + d • w) := by abel
          _ = 0 := sub_eq_zero.mpr he)
      exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
    · rw [Nat.card_prod, Nat.card_zmod, hc, sq]
  obtain ⟨⟨a,b⟩,ha⟩ := h.surjective x
  exact ⟨a,b,ha⟩

lemma plane_ext (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,w])
    {f g : V ≃ₗ[ZMod p] V} (h : f v = g v) (k : f w = g w) : f = g := by
  ext x
  obtain ⟨a,b,rfl⟩ := plane_coords hc hi x
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, k]

lemma fixed_axis (hc : Nat.card V = p^2)
    (f : V ≃ₗ[ZMod p] V) (hf : orderOf f = p) : ∃ x : V, x ≠ 0 ∧ f x = x := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  have h : IsPGroup p (Subgroup.zpowers f) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hf, pow_one])
  obtain ⟨x,hx,h0⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point V
    (by rw [hc,sq]; exact dvd_mul_right _ _) (a := 0)
    (fun g => show (g.val : V ≃ₗ[ZMod p] V) 0 = 0 from map_zero _)
  exact ⟨x,Ne.symm h0,hx ⟨f,Subgroup.mem_zpowers f⟩⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- Powers of an element of order p fixing v give every shear along v. -/
lemma all_shears (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,w])
    (f : V ≃ₗ[ZMod p] V) (hf : orderOf f = p) (hv : f v = v) (c : ZMod p) :
    ∃ n : ℕ, (f ^ n) v = v ∧ (f ^ n) w = w + c • v := by
  obtain ⟨a,b,he⟩ := plane_coords hc hi (f w)
  have hpow (n : ℕ) : ∃ t : ZMod p, (f ^ n) w = t • v + b ^ n • w := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t + b^n * a, ?_⟩
      rw [pow_succ', LinearEquiv.mul_apply, ht, map_add, map_smul, map_smul, hv, ← he,
        smul_add, smul_smul, smul_smul, add_smul, pow_succ, add_assoc]
  obtain ⟨t, ht⟩ := hpow p
  have hfp : f ^ p = 1 := by simpa only [hf] using pow_orderOf_eq_one f
  rw [hfp, ZMod.pow_card] at ht
  have hb : b = 1 := by
    have r := LinearIndependent.pair_iff.mp hi t (b - 1) (by
      rw [sub_smul, one_smul, ← add_sub_assoc]
      exact sub_eq_zero.mpr ht.symm)
    exact sub_eq_zero.mp r.2
  rw [hb, one_smul, add_comm] at he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    have r : f = 1 := plane_ext hc hi hv he.symm
    rw [r,orderOf_one] at hf
    exact hp.out.ne_one hf.symm
  have h (n : ℕ) : (f ^ n) v = v ∧ (f ^ n) w = w + ((n : ZMod p)*a) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih.1, hv, ih.2,
        map_add, map_smul, hv, ← he, Nat.cast_succ, add_mul, one_mul, add_smul]
      exact ⟨rfl, by abel⟩
  refine ⟨(c/a).val, ?_⟩
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha] using h (c/a).val

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma finite_linear_aut [Finite V] : Finite (V ≃ₗ[ZMod p] V) :=
  Finite.of_injective (fun f : V ≃ₗ[ZMod p] V => (f : V → V))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

lemma shear_pair (hc : Nat.card V = p^2) (G : Subgroup (V ≃ₗ[ZMod p] V))
    (hd : p ∣ Nat.card G) (hl : ∀ x : V, x ≠ 0 → ∃ g ∈ G, ∀ t : ZMod p, t • x ≠ g x) :
    ∃ v w : V, LinearIndependent (ZMod p) ![v,w] ∧
      (∀ c : ZMod p, ∃ g ∈ G, g v = v ∧ g w = w + c • v) ∧
      (∀ c : ZMod p, ∃ g ∈ G, g w = w ∧ g v = v + c • w) := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  have := finite_linear_aut (p := p) (V := V)
  obtain ⟨f,hf'⟩ := exists_prime_orderOf_dvd_card' p hd
  have hf := (Subgroup.orderOf_coe f).trans hf'
  obtain ⟨v,hv,hfix⟩ := fixed_axis hc f.val hf
  obtain ⟨g,hg,hg'⟩ := hl v hv
  have hi := (LinearIndependent.pair_iff' hv).mpr hg'
  refine ⟨v,g v,hi,?_,?_⟩
  · intro c
    obtain ⟨n,h,k⟩ := all_shears hc hi _ hf hfix c
    exact ⟨_,G.pow_mem f.property n,h,k⟩
  · intro c
    have hj : LinearIndependent (ZMod p) ![g v,v] :=
      linearIndependent_fin2.mpr ⟨hv,hg'⟩
    have ho : orderOf (g * f.val * g⁻¹) = p := ((MulAut.conj g).orderOf_eq f.val).trans hf
    have hx : (g * f.val * g⁻¹) (g v) = g v := by
      change g (f.val (g.symm (g v))) = g v
      rw [LinearEquiv.symm_apply_apply, hfix]
    obtain ⟨n,h,k⟩ := all_shears hc hj _ ho hx c
    exact ⟨_,G.pow_mem (G.mul_mem (G.mul_mem hg f.property) (G.inv_mem hg)) n,h,k⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- On the right, the two families of elementary matrices suffice to
prescribe the first vector of a moving frame. -/
lemma move_first (R : V → V → Prop)
    (h₁ : ∀ x y, R x y → ∀ c : ZMod p, R (x + c • y) y)
    (h₂ : ∀ x y, R x y → ∀ c : ZMod p, R x (y + c • x))
    (h : R v w) (a b : ZMod p) (hne : a • v + b • w ≠ 0) :
    ∃ y, R (a • v + b • w) y := by
  by_cases hb : b = 0
  · subst b
    rw [zero_smul,add_zero] at hne ⊢
    have ha : a ≠ 0 := by intro hz; simp [hz] at hne
    have h' := h₁ _ _ (h₂ _ _ (h₁ _ _ h 1) (a⁻¹-1)) (-a)
    have he : v + (1 : ZMod p) • w + (-a) • (w + (a⁻¹-1) • (v + (1 : ZMod p) • w)) = a • v := by
      rw [smul_add, smul_smul, mul_sub, neg_mul, mul_inv_cancel₀ ha, mul_one]
      module
    rw [he] at h'
    exact ⟨_,h'⟩
  · have h' := h₁ _ _ (h₂ _ _ h ((a-1)/b)) b
    have he : v + b • (w + ((a-1)/b) • v) = a • v + b • w := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hb, sub_smul, one_smul]
      abel
    rw [he] at h'
    exact ⟨_,h'⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma pair_map (hi : LinearIndependent (ZMod p) ![v,w]) (f : V ≃ₗ[ZMod p] V) :
    LinearIndependent (ZMod p) ![f v,f w] := by
  refine LinearIndependent.pair_iff.mpr fun a b h => LinearIndependent.pair_iff.mp hi a b ?_
  apply f.injective
  rw [map_add, map_smul, map_smul, h, map_zero]

/-- A pairing whose fibers at nonzero vectors are affine lines plays
the role of the determinant. -/
lemma full_plane (hc : Nat.card V = p^2) (G : Subgroup (V ≃ₗ[ZMod p] V))
    (hd : p ∣ Nat.card G) (hl : ∀ x : V, x ≠ 0 → ∃ g ∈ G, ∀ t : ZMod p, t • x ≠ g x)
    {K : Type} (e : V → V → K)
    (h₁ : ∀ x y (c : ZMod p), e (x + c • y) y = e x y)
    (h₂ : ∀ x y (c : ZMod p), e x (y + c • x) = e x y)
    (h₃ : ∀ x y z, x ≠ 0 → e x y = e x z → ∃ t : ZMod p, y = z + t • x)
    (hs : ∀ x y u z, LinearIndependent (ZMod p) ![x,y] → LinearIndependent (ZMod p) ![u,z] →
      ∃ g ∈ G, e (g x) (g y) = e u z)
    (f : V ≃ₗ[ZMod p] V) : f ∈ G := by
  obtain ⟨v,w,hi,hv,hw⟩ := shear_pair hc G hd hl
  obtain ⟨g,hg,he⟩ := hs _ _ _ _ hi (pair_map hi f)
  let R : V → V → Prop := fun x y => (∃ k ∈ G, k v = x ∧ k w = y) ∧ e x y = e (f v) (f w)
  have ra : ∀ x y, R x y → ∀ c : ZMod p, R (x + c • y) y := by
    rintro _ _ ⟨⟨k,hk,rfl,rfl⟩,he'⟩ c
    obtain ⟨u,hu,huw,huv⟩ := hw c
    refine ⟨⟨k*u,G.mul_mem hk hu,?_,?_⟩,(h₁ _ _ c).trans he'⟩
    · rw [LinearEquiv.mul_apply, huv, map_add, map_smul]
    · rw [LinearEquiv.mul_apply, huw]
  have rb : ∀ x y, R x y → ∀ c : ZMod p, R x (y + c • x) := by
    rintro _ _ ⟨⟨k,hk,rfl,rfl⟩,he'⟩ c
    obtain ⟨u,hu,huv,huw⟩ := hv c
    refine ⟨⟨k*u,G.mul_mem hk hu,?_,?_⟩,(h₂ _ _ c).trans he'⟩
    · rw [LinearEquiv.mul_apply, huv]
    · rw [LinearEquiv.mul_apply, huw, map_add, map_smul]
  have hf : f v ≠ 0 := (f.map_eq_zero_iff).not.mpr (hi.ne_zero 0)
  obtain ⟨a,b,hab⟩ := plane_coords hc (pair_map hi g) (f v)
  have h := move_first R ra rb (v := g v) (w := g w) ⟨⟨g,hg,rfl,rfl⟩,he⟩ a b
    (by rwa [hab])
  rw [hab] at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨t,ht⟩ := h₃ _ _ _ hf hy.2.symm
  obtain ⟨k,hk,hkv,hkw⟩ := (rb _ _ hy t).1
  exact plane_ext hc hi hkv (hkw.trans ht.symm) ▸ hk

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

/-- Nontrivial alternating pairings in dimension two detect every basis.
No choice of generator of the group of roots of unity is required. -/
lemma alt_facts (hc : Nat.card V = p^2) (e : V → V → Ω)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z)
    (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1) :
    (∀ x y (c : ZMod p), e (x + c • y) y = e x y) ∧
    (∀ x y (c : ZMod p), e x (y + c • x) = e x y) ∧
    (∀ x y z, x ≠ 0 → e x y = e x z → ∃ t : ZMod p, y = z + t • x) ∧
    (∀ x y, LinearIndependent (ZMod p) ![x,y] → IsPrimitiveRoot (e x y) p) := by
  have alt (x y : V) : e x y * e y x = 1 := by
    have h := ha (x+y)
    rw [h₁, h₂, h₂, ha, ha, one_mul, mul_one] at h
    exact h
  have hne (x y : V) := left_ne_zero_of_mul_eq_one (alt x y)
  have zero₁ (x : V) : e 0 x = 1 := by
    apply mul_left_cancel₀ (hne x x)
    rw [← h₁,add_zero,mul_one]
  have zero₂ (x : V) : e x 0 = 1 := by
    apply mul_left_cancel₀ (hne x x)
    rw [← h₂,add_zero,mul_one]
  have nat₁ (x y : V) (n : ℕ) : e (n • x) y = e x y ^ n := by
    induction n with
    | zero => rw [zero_smul,zero₁,pow_zero]
    | succ n ih => rw [succ_nsmul,h₁,ih,pow_succ]
  have nat₂ (x y : V) (n : ℕ) : e x (n • y) = e x y ^ n := by
    induction n with
    | zero => rw [zero_smul,zero₂,pow_zero]
    | succ n ih => rw [succ_nsmul,h₂,ih,pow_succ]
  have sm₁ (x y : V) (c : ZMod p) : e (c • x) y = e x y ^ c.val := by
    rw [← nat₁, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have sm₂ (x y : V) (c : ZMod p) : e x (c • y) = e x y ^ c.val := by
    rw [← nat₂, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have det (x y : V) (hi : LinearIndependent (ZMod p) ![x,y]) : e x y ≠ 1 := by
    intro he
    have hy := alt x y
    rw [he,one_mul] at hy
    obtain ⟨u,z,hu⟩ := hn
    obtain ⟨a,b,rfl⟩ := plane_coords hc hi u
    obtain ⟨c,d,rfl⟩ := plane_coords hc hi z
    exact hu (by simp only [h₁,h₂,sm₁,sm₂,ha,he,hy,one_pow,one_mul])
  refine ⟨fun x y c => ?_,fun x y c => ?_,?_,?_⟩
  · rw [h₁,sm₁,ha,one_pow,mul_one]
  · rw [h₂,sm₂,ha,one_pow,mul_one]
  · intro x y z hx he
    by_contra! h
    have hi := (LinearIndependent.pair_iff' hx (y := y-z)).mpr (fun c hc' =>
      h c (by rw [hc']; abel))
    apply det x _ hi
    apply mul_right_cancel₀ (hne x z)
    rw [← h₂, sub_add_cancel, one_mul, he]
  · intro x y hi
    apply IsPrimitiveRoot.iff_orderOf.mpr
    refine orderOf_eq_prime ?_ (det x y hi)
    rw [← nat₁, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,zero_smul,zero₁]

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

lemma alg_rat : Algebra.IsAlgebraic ℚ Ω := by
  convert AlgebraicClosure.isAlgebraic ℚ using 1
  rfl
  exact Subsingleton.elim _ _

lemma orbit_poly (x : Ω) :
    MulAction.orbit Γ x = (minpoly ℚ x).rootSet Ω := by
  have := alg_rat
  have : IsAlgClosure ℚ Ω := ⟨inferInstance,alg_rat⟩
  ext y
  rw [← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x),
    IsConjRoot.comm, isConjRoot_iff_exists_algEquiv]
  rfl

lemma orbit_size (x : Ω) :
    (MulAction.orbit Γ x).ncard = (minpoly ℚ x).natDegree := by
  have := alg_rat
  have : IsAlgClosure ℚ Ω := ⟨inferInstance,alg_rat⟩
  classical
  rw [orbit_poly, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree
    (Algebra.IsSeparable.isSeparable ℚ x) (IsAlgClosed.splits _)

lemma degree_dvd_image {G : Type} [Group G] (ρ : Γ →* G)
    (x : Ω) (hx : ∀ σ : Γ, ρ σ = 1 → σ x = x) :
    (minpoly ℚ x).natDegree ∣ Nat.card ρ.range := by
  rw [← orbit_size, ← MulAction.index_stabilizer, ← Subgroup.index_ker]
  exact Subgroup.index_dvd_of_le (fun σ hσ => hx σ hσ)

lemma primitive_move {x y : Ω} (hx : IsPrimitiveRoot x p) (hy : IsPrimitiveRoot y p) :
    ∃ σ : Γ, σ x = y := by
  have := alg_rat
  have : IsAlgClosure ℚ Ω := ⟨inferInstance,alg_rat⟩
  apply isConjRoot_iff_exists_algEquiv.mp
  exact (hy.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat
    hp.out.pos)).symm.trans (hx.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos))

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)
/-- If the line is invariant, its nonzero points occur in opposite
pairs with the same coordinate, bounding every coordinate degree. -/
lemma line_degree (hp2 : 2 < p) (ρ : Γ →* (V ≃ₗ[ZMod p] V)) (X : V → Ω)
    (hs : ∀ (σ : Γ) x, σ (X x) = X (ρ σ x)) (hn : ∀ x, X (-x) = X x)
    (hv : v ≠ 0) (hl : ∀ g ∈ ρ.range, ∃ t : ZMod p, t • v = g v) :
    2 * (minpoly ℚ (X v)).natDegree ≤ p-1 := by
  have h : ∀ y : MulAction.orbit Γ (X v), ∃ t : (ZMod p)ˣ, X ((t : ZMod p) • v) = y.val := by
    intro y
    obtain ⟨σ,he⟩ := MulAction.mem_orbit_iff.mp y.property
    obtain ⟨t,ht⟩ := hl _ (MonoidHom.mem_range.mpr ⟨σ,rfl⟩)
    have ht0 : t ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at ht
      exact hv ((ρ σ).map_eq_zero_iff.mp ht.symm)
    exact ⟨Units.mk0 t ht0, (congrArg X ht).trans ((hs σ v).symm.trans he)⟩
  choose t ht using h
  let f : Bool × MulAction.orbit Γ (X v) → (ZMod p)ˣ :=
    fun z => if z.1 then -t z.2 else t z.2
  have hf (b : Bool) (y : MulAction.orbit Γ (X v)) :
      X ((f (b,y) : ZMod p) • v) = y.val := by
    cases b <;> simp [f,neg_smul,hn,ht]
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hinj : Function.Injective f := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have he' : y = z := Subtype.ext (by rw [← hf b y,← hf c z,he])
    subst z
    have ht' : -t y ≠ t y := by
      intro hh
      have h0 : -(t y : ZMod p) = (t y : ZMod p) := congrArg Units.val hh
      apply (mul_ne_zero h2 (t y).ne_zero)
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact h0
    cases b <;> cases c <;> simp_all only [f, Bool.false_eq_true, ↓reduceIte, Ne.symm ht']
  have hb := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod,Nat.card_units,Nat.card_zmod,Nat.card_coe_set_eq,orbit_size,
    Nat.card_eq_fintype_card,Fintype.card_bool] at hb
  exact hb

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

/-- A criterion wholly in terms of the degrees of algebraic numbers,
once the basic geometry supplies the pairing and the point count. -/
lemma full_of_degrees (hp2 : 2 < p) (hc : Nat.card V = p^2)
    (ρ : Γ →* (V ≃ₗ[ZMod p] V))
    (e : V → V → Ω) (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z)
    (he : ∀ (σ : Γ) x y, σ (e x y) = e (ρ σ x) (ρ σ y))
    (X : V → Ω)
    (hs : ∀ (σ : Γ) x, σ (X x) = X (ρ σ x)) (hneg : ∀ x, X (-x) = X x)
    (hl : ∀ x, x ≠ 0 → p ≤ 2 * (minpoly ℚ (X x)).natDegree)
    (hd : ∃ (x y : V) (n : ℕ), p ∣ (minpoly ℚ (X x + n * X y)).natDegree) :
    Function.Surjective ρ := by
  obtain ⟨x,y,n,hd⟩ := hd
  have hcard : p ∣ Nat.card ρ.range := hd.trans (degree_dvd_image ρ _ (by
    intro σ hσ
    rw [map_add, map_mul, map_natCast, hs, hs, hσ]
    rfl))
  have hir : ∀ x : V, x ≠ 0 → ∃ g ∈ ρ.range, ∀ t : ZMod p, t • x ≠ g x := by
    intro u hu
    by_contra! h
    have hle := line_degree hp2 ρ X hs hneg hu h
    have hge := hl u hu
    omega
  obtain ⟨a,b,c,d⟩ := alt_facts hc e h₁ h₂ ha hn
  intro f
  apply MonoidHom.mem_range.mp
  refine full_plane hc _ hcard hir e a b c ?_ f
  intro u z i j huz hij
  obtain ⟨σ,hσ⟩ := primitive_move (d _ _ huz) (d _ _ hij)
  exact ⟨ρ σ,⟨σ,rfl⟩,(he σ u z).symm.trans hσ⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)
open SerreUniformity WeierstrassCurve Affine
open scoped Classical
local notation "T(" E "," n ")" => (AddSubgroup.torsionBy (Point (WeierstrassCurve.toAffine (WeierstrassCurve.baseChange (E : WeierstrassCurve ℚ) Ω))) (↑(n : ℕ) : ℤ) : Type)

lemma torsion_action (E : WeierstrassCurve ℚ) (n : ℕ) :
    letI : Module (ZMod n) T(E,n) := AddSubgroup.torsionBy.zmodModule
    ∃ ρ : Γ →* (T(E,n) ≃ₗ[ZMod n] T(E,n)), ∀ σ P,
      (ρ σ P).val = Point.map (W' := E) σ.toAlgHom P.val := by
  let : Module (ZMod n) T(E,n) := AddSubgroup.torsionBy.zmodModule
  let F (σ : Γ) : T(E,n) →+ T(E,n) :=
    { toFun := fun x => ⟨Point.map (W' := E) σ.toAlgHom x.val,
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero (Point.map (W' := E) σ.toAlgHom))
      map_add' := fun x y => Subtype.ext (map_add (Point.map (W' := E) σ.toAlgHom) x.val y.val) }
  have one (x : T(E,n)) : F 1 x = x := by
    apply Subtype.ext
    change Point.map (W' := E) (1 : Γ).toAlgHom x.val = x.val
    cases x.val with
    | zero => rfl
    | some a b h => rfl
  have mul (σ τ : Γ) (x : T(E,n)) : F (σ*τ) x = F σ (F τ x) := by
    apply Subtype.ext
    exact (Point.map_map (W' := E) τ.toAlgHom σ.toAlgHom x.val).symm
  have inv (σ : Γ) (x : T(E,n)) : F σ⁻¹ (F σ x) = x := by rw [← mul, inv_mul_cancel, one]
  have inv' (σ : Γ) (x : T(E,n)) : F σ (F σ⁻¹ x) = x := by rw [← mul, mul_inv_cancel, one]
  let A (σ : Γ) : T(E,n) ≃+ T(E,n) :=
    { F σ with invFun := F σ⁻¹, left_inv := inv σ, right_inv := inv' σ }
  let ρ : Γ →* (T(E,n) ≃ₗ[ZMod n] T(E,n)) :=
    { toFun := fun σ => (A σ).toLinearEquiv (ZMod.map_smul (A σ))
      map_one' := LinearEquiv.ext one
      map_mul' := fun σ τ => LinearEquiv.ext (mul σ τ) }
  exact ⟨ρ,fun _ _ => rfl⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)
open scoped Classical

lemma rank_le_two [Finite V] (h : Nat.card V < p^3) :
    Module.finrank (ZMod p) V ≤ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    pow_lt_pow_iff_right₀ hp.out.one_lt] at h
  omega

lemma points_le_sq {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (hp2 : 2 < p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T ≤ p^2 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  obtain ⟨hf,hc⟩ := no_third_direction W p hp.out hp2
  refine ⟨hf,?_⟩
  have h := rank_le_two (p := p) (V := T) hc
  change Nat.card T ≤ _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos h

lemma card_from_pairing [Finite V] (hc : Nat.card V ≤ p^2) (e : V → V → Ω)
    (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z) :
    Nat.card V = p^2 := by
  obtain ⟨x,y,hxy⟩ := hn
  have he (z : V) : e 0 z = 1 ∧ e z 0 = 1 := by
    constructor
    · have h := h₁ z 0 z
      simpa [ha] using h.symm
    · have h := h₂ z z 0
      simpa [ha] using h.symm
  have hx : x ≠ 0 := fun hz => hxy (hz.symm ▸ (he y).1)
  have hi : LinearIndependent (ZMod p) ![x,y] := by
    apply (LinearIndependent.pair_iff' hx).mpr
    intro a h
    apply hxy
    rw [← h,← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    induction a.val with
    | zero => rw [zero_smul,(he x).2]
    | succ n ih => rw [succ_nsmul,h₂,ha,ih,mul_one]
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  refine le_antisymm hc ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos h

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)
open SerreUniformity WeierstrassCurve Affine
open scoped Classical
local notation "T(" E "," n ")" => (AddSubgroup.torsionBy (Point (WeierstrassCurve.toAffine (WeierstrassCurve.baseChange (E : WeierstrassCurve ℚ) Ω))) (↑(n : ℕ) : ℤ) : Type)

lemma xrep_galois (E : WeierstrassCurve ℚ) (σ : Γ) (P : (E.baseChange Ω).toAffine.Point) :
    σ (P.xRep 0) = (Point.map (W' := E) σ.toAlgHom P).xRep 0 := by
  cases P with
  | zero => exact map_one σ
  | some x y h => rfl

/-- The geometric hypotheses here hold for all elliptic curves, including
CM curves. Only the two arithmetic statements involve the exceptional set. -/
lemma torsion_criterion (E : WeierstrassCurve ℚ) (hp2 : 2 < p)
    (geom : ∃ e : T(E,p) → T(E,p) → Ω,
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : Γ) P Q (P' Q' : T(E,p)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q')
    (low : ∀ P : T(E,p), P ≠ 0 → p ≤ 2 * (minpoly ℚ (P.val.xRep 0)).natDegree)
    (high : ∃ (P Q : T(E,p)) (n : ℕ),
      p ∣ (minpoly ℚ (P.val.xRep 0 + n * Q.val.xRep 0)).natDegree) :
    HasFullTorsionAction E p := by
  let : Module (ZMod p) T(E,p) := AddSubgroup.torsionBy.zmodModule
  obtain ⟨ρ,hρ⟩ := torsion_action E p
  obtain ⟨e,ha,hn,h₁,h₂,he⟩ := geom
  obtain ⟨hfin,hbound⟩ := points_le_sq (p := p) (E.baseChange Ω) hp2
  have hc := card_from_pairing (p := p) hbound e ha hn h₁ h₂
  have hs : Function.Surjective ρ := by
    refine full_of_degrees hp2 hc ρ e ha hn h₁ h₂ (fun σ P Q => he σ P Q _ _
      (hρ _ _) (hρ _ _)) (fun P => P.val.xRep 0) ?_ ?_ low high
    · intro σ P
      rw [hρ]
      exact xrep_galois E σ _
    · intro P
      exact congrFun (Point.xRep_neg P.val) 0
  intro f
  obtain ⟨σ,hσ⟩ := hs (f.toLinearEquiv (ZMod.map_smul f))
  refine ⟨σ,fun P => ?_⟩
  rw [← hρ, hσ]
  rfl

end

end
end TorsionPlanes
