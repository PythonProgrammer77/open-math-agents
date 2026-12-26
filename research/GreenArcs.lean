import FormalConjectures.GreensOpenProblems.«68»

/-!
# A low degree equation through an affine arc

Lean proof by @PythonProgrammer77 (Codex, GPT-6).
Reference: S. Ball and M. Lavrauw, Planar arcs, arXiv:1705.10940,
especially the idea in Lemma 16 of interpolating the tangent forms
and extracting first order identities. See also the lemma of tangents
of Segre. Application to Problem 68 of B. Green.

For an arc A of n ≥ 3 points in the affine plane over a prime field
of odd order p, write n+t=p+2. We prove t is positive and give a
nonzero polynomial of degree ≤ t+1 vanishing on every point of A.

Part 1. If A determines polynomials of degree ≤ t+1, interpolate the
tangent forms as a family of polynomials P_y. The Euler identity for
homogeneity about y then extends from A to the entire plane as the
defect has degree ≤ t+1 in y. Restrict to a line through y. Since
0 < t < p, the identity forces a pure power in the line parameter.
At the midpoint of two points of A this forces the sign (-1)^t.

Part 2. Normalize the products of the t missing directions at each
point. Compare values at the two ends of a secant by multiplying by
the signed areas of all the triangles on that secant. The resulting
reciprocity has the opposite sign. We also exclude t=0 directly by
applying this reciprocity to three distinct points.
-/

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

lemma reconstruction (A : Finset V)
    (hd : ∀ F : R, F.totalDegree ≤ t → (∀ a : A, eval a.val F = 0) → F = 0) :
    ∃ B : A → R, (∀ i, (B i).totalDegree ≤ t) ∧
      ∀ F : R, F.totalDegree ≤ t → ∑ i : A, (eval i.val F) • B i = F := by
  let W := restrictTotalDegree (Fin 2) K t
  let f : W →ₗ[K] (A → K) := LinearMap.pi fun i =>
    (aeval i.val).toLinearMap.comp W.subtype
  have hf (F : W) (i : A) : f F i = eval i.val F.val := by
    change aeval i.val F.val = _
    rw [aeval_eq_eval]
  have hker : f.ker = ⊥ := by
    rw [eq_bot_iff]
    intro F hF
    apply Subtype.ext
    have h := LinearMap.mem_ker.mp hF
    exact hd F.val ((mem_restrictTotalDegree _ _ _).mp F.property) (fun i => by rw [← hf,h];rfl)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  let L := W.subtype.comp g
  refine ⟨fun i => L (Pi.single i 1),fun i =>
    (mem_restrictTotalDegree _ _ _).mp (g _).property,?_⟩
  intro F hF
  let P : W := ⟨F,(mem_restrictTotalDegree _ _ _).mpr hF⟩
  have he : ∑ i : A, eval i.val F • (Pi.single i (1:K) : A → K) = f P := by
    rw [← univ_sum_single (f P)]
    apply sum_congr rfl
    intro i _
    rw [hf]
    ext j
    by_cases e : i = j
    · subst j; simp [P]
    simp [Ne.symm e]
  have hh : L (f P) = F := by
    change ((g.comp f) P).val = F
    rw [hg]
    rfl
  rw [← he,map_sum] at hh
  simpa only [map_smul] using hh

def radial (y x : V) (F : R) : K :=
  (x 0-y 0)*eval x (pderiv 0 F) + (x 1-y 1)*eval x (pderiv 1 F)

lemma radial_smul (y x : V) (c : K) (F : R) :
    radial y x (c • F) = c*radial y x F := by
  simp only [radial,Algebra.smul_def,algebraMap_eq,pderiv_C_mul,map_mul,eval_C]
  ring

lemma radial_sum {ι : Type} (s : Finset ι) (y x : V) (F : ι → R) :
    radial y x (∑ i ∈ s, F i) = ∑ i ∈ s, radial y x (F i) := by
  simp only [radial,map_sum,mul_sum,sum_add_distrib]

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

lemma transfer (A : Finset V)
    (hd : ∀ F : R, F.totalDegree ≤ t+1 → (∀ a : A, eval a.val F = 0) → F = 0)
    (T : A → R) (hT : ∀ a, (T a).totalDegree ≤ t)
    (hE : ∀ a x, radial a.val x (T a) = (t:K)*eval x (T a))
    (c : K) (hS : ∀ a b : A, eval b.val (T a) = c*eval a.val (T b)) (y : V) :
    ∃ H : R, H.totalDegree ≤ t ∧ (∀ a : A, eval a.val H = eval y (T a)) ∧
      ∀ x : V, radial y x H = (t:K)*eval x H := by
  obtain ⟨B,hB,hrec⟩ := reconstruction (t := t) A (fun F hf => hd F (Nat.le_succ_of_le hf))
  let P (z : V) : R := ∑ a : A, eval z (T a) • B a
  have hs (b : A) : P b.val = c • T b := by
    unfold P
    simp_rw [fun a : A => hS a b,mul_smul,← Finset.smul_sum]
    rw [hrec _ (hT b)]
  have ev (u : V) (F : R) (r : K) : eval u (r • F) = r * eval u F := by
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,eval_C]
  refine ⟨P y,totalDegree_finsetSum_le (fun i _ =>
    (totalDegree_smul_le _ _).trans (hB i)),?_,?_⟩
  · intro a
    let F := ∑ i : A, eval a.val (B i) • T i
    have he (z : V) : eval z F = eval a.val (P z) := by
      simp only [F,P,map_sum,ev,mul_comm]
    have hF : F - T a = 0 := by
      apply hd
      · apply (totalDegree_sub _ _).trans
        exact max_le (totalDegree_finsetSum_le (fun i _ =>
          ((totalDegree_smul_le _ _).trans (hT i)).trans (Nat.le_succ t)))
          (Nat.le_succ_of_le (hT _))
      intro b
      rw [map_sub,he,hs,ev,hS a b,sub_self]
    rw [← he,sub_eq_zero.mp hF]
  intro x
  let E (i : A) : R :=
    (C (x 0) - X 0)*C (eval x (pderiv 0 (B i))) +
    (C (x 1) - X 1)*C (eval x (pderiv 1 (B i))) -
    C ((t:K)*eval x (B i))
  have hdeg (i) : (E i).totalDegree ≤ 1 := by
    have hl (j : Fin 2) : ((C (x j) - X j)*C (eval x (pderiv j (B i)))).totalDegree ≤ 1 := by
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,add_zero]
      exact (totalDegree_sub _ _).trans (by simp)
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (hl 0) (hl 1))) (by rw [totalDegree_C];decide))
  let F := ∑ i : A, T i * E i
  have eq (z : V) : eval z F = radial z x (P z) - (t:K)*eval x (P z) := by
    simp only [F,P,map_sum,map_mul,radial_sum,radial_smul,ev,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [E,map_add,map_mul,map_sub,eval_C,eval_X,radial]
    ring
  have hF : F = 0 := by
    apply hd
    · exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans
        (Nat.add_le_add (hT i) (hdeg i))
    intro a
    rw [eq,hs,radial_smul,ev,hE]
    ring
  have hy := eq y
  rw [hF,map_zero] at hy
  exact sub_eq_zero.mp hy.symm

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

def along (y v : V) : R →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (y i) + Polynomial.C (v i)*Polynomial.X)

lemma along_eval (y v : V) (s : K) (F : R) :
    Polynomial.eval s (along y v F) = eval (y+s • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [along]
  | add P Q hP hQ => rw [map_add,Polynomial.eval_add,hP,hQ,map_add]
  | mul_X P i hP =>
    rw [map_mul,Polynomial.eval_mul,hP,map_mul]
    simp [along,mul_comm (v i) s]

lemma radial_mul (y x : V) (F G : R) : radial y x (F*G) =
    radial y x F * eval x G + eval x F * radial y x G := by
  simp only [radial,pderiv_mul,map_add,map_mul]
  ring

lemma along_diff (y v : V) (s : K) (F : R) :
    s * Polynomial.eval s (Polynomial.derivative (along y v F)) =
      radial y (y+s • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [along,radial]
  | add P Q hP hQ =>
    rw [map_add,map_add,Polynomial.eval_add,mul_add,hP,hQ]
    simp only [radial,map_add]
    ring
  | mul_X P i hP =>
    have hx : s * Polynomial.eval s (Polynomial.derivative (along y v (X i))) =
        radial y (y+s • v) (X i) := by
      fin_cases i <;> simp [along,radial,pderiv_X]
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,along_eval,along_eval,radial_mul,← hP,← hx]
    ring

lemma along_degree (y v : V) (F : R) : (along y v F).natDegree ≤ F.totalDegree := by
  let g := fun i => Polynomial.C (y i) + Polynomial.C (v i)*Polynomial.X
  have hg (i) : (g i).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  change (eval₂ Polynomial.C g F).natDegree ≤ _
  rw [eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hx := MvPolynomial.le_totalDegree hi
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
  rw [Fin.prod_univ_two]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (hg 0)) (Nat.mul_le_mul_left _ (hg 1))).trans
    (by rw [mul_one,mul_one];exact hx)

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

open Polynomial in
lemma euler_line (G : Polynomial (ZMod p)) (ht : t < p) (ht' : 0 < t) (hd : G.natDegree ≤ t)
    (h : ∀ s, s * (Polynomial.derivative G).eval s = (t:ZMod p) * G.eval s) :
    G.eval (-1) = (-1 : ZMod p)^t * G.eval 1 := by
  let H := Polynomial.X * derivative G - Polynomial.C (t:ZMod p) * G
  have hz : H = 0 := by
    by_contra hn
    have hh : H.natDegree ≤ t := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le _ ((Polynomial.natDegree_C_mul_le _ _).trans hd)
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_X]
      have := natDegree_derivative_le G
      omega
    have he : (univ : Finset (ZMod p)).card ≤ H.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro s _
      apply (Polynomial.mem_roots hn).mpr
      simp only [Polynomial.IsRoot,H,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h,sub_self]
    rw [card_univ,ZMod.card] at he
    omega
  have eq : G = Polynomial.monomial t (G.coeff t) := by
    ext i
    rw [Polynomial.coeff_monomial]
    by_cases hi : t = i
    · rw [if_pos hi,hi]
    rw [if_neg hi]
    by_cases hlt : t < i
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hlt)
    have hc := congrArg (fun F : Polynomial (ZMod p) => F.coeff i) (sub_eq_zero.mp hz)
    have he : G.coeff i * (i : ZMod p) = G.coeff i * (t:ZMod p) := by
      change (Polynomial.X * derivative G).coeff i = (Polynomial.C (t:ZMod p) * G).coeff i at hc
      rw [Polynomial.coeff_C_mul,mul_comm (t:ZMod p)] at hc
      cases i with
      | zero => simpa only [coeff_X_mul_zero,Nat.cast_zero,mul_zero] using hc
      | succ j => simpa only [Polynomial.coeff_X_mul,coeff_derivative,Nat.cast_succ] using hc
    by_contra hn
    exact hi (((ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_left_cancel₀ hn he)).eq_of_lt_of_lt
      (by omega) ht).symm
  rw [eq]
  simp only [Polynomial.eval_monomial,one_pow,one_mul,mul_comm]

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

local notation "E" => (Fin 2 → ZMod p)
local notation "S" => MvPolynomial (Fin 2) (ZMod p)

lemma centered (ht : t < p) (ht' : 0 < t) (y v : E) (F : S) (hd : F.totalDegree ≤ t)
    (h : ∀ x, radial y x F = (t:ZMod p)*eval x F) :
    eval (y-v) F = (-1:ZMod p)^t * eval (y+v) F := by
  have eq := euler_line (along y v F) ht ht' ((along_degree y v F).trans hd)
    (fun s => by rw [along_diff,along_eval,h])
  simpa only [along_eval,one_smul,neg_smul,sub_eq_add_neg] using eq

lemma escape (ht : t < p) (ht' : 0 < t) (hp' : (2:ZMod p) ≠ 0)
    (A : Finset E) (T : A → S) (hT : ∀ a, (T a).totalDegree ≤ t)
    (hE : ∀ a x, radial a.val x (T a) = (t:ZMod p)*eval x (T a))
    (hS : ∀ a b : A, eval b.val (T a) = -((-1:ZMod p)^t)*eval a.val (T b))
    (hL : ∀ a : A, ∀ x : E, ∀ r : ZMod p,
      eval (a.val+r • (x-a.val)) (T a) = r^t*eval x (T a))
    (a b : A) (hne : eval a.val (T b) ≠ 0) :
    ∃ F : S, F ≠ 0 ∧ F.totalDegree ≤ t+1 ∧ ∀ x ∈ A, eval x F = 0 := by
  by_contra! hf
  have hd : ∀ F : S, F.totalDegree ≤ t+1 → (∀ x : A, eval x.val F = 0) → F = 0 := by
    intro F hF he
    by_contra h
    obtain ⟨x,hx,hn⟩ := hf F h hF
    exact hn (he ⟨x,hx⟩)
  let r := (2:ZMod p)⁻¹
  let y := a.val + r • (b.val - a.val)
  let v := r • (b.val - a.val)
  have he : y = b.val + r • (a.val - b.val) := by
    ext i
    simp only [y,r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    field_simp
    ring
  obtain ⟨H,hH,hv,hr⟩ := transfer A hd T hT hE _ hS y
  have hh := centered ht ht' y v H hH hr
  have ha : y-v = a.val := add_sub_cancel_right _ _
  have hb : y+v = b.val := by
    rw [he]
    unfold v
    rw [add_assoc,← smul_add,sub_add_sub_cancel,sub_self,smul_zero,add_zero]
  rw [ha,hb,hv,hv,show eval y (T a) = _ from hL a b.val r,he,hL,hS a b] at hh
  have hn : (2:ZMod p)*((-1:ZMod p)^t)*(r^t)*eval a.val (T b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp' (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      (pow_ne_zero _ (inv_ne_zero hp'))) hne
  exact hn (by linear_combination -hh)

end
end ArcForms

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

lemma slope_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (u b : ZMod p) : (A.filter fun a => a 1 - u*a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 1 - u*a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0,b],![1,u],fun a h => ⟨a 0,?_⟩⟩
  change a 1 - u*a 0 = b at h
  change a = a 0 • ![1,u] + ![0,b]
  ext i
  fin_cases i <;> simp
  linear_combination h

lemma of_fibers {A : Finset (Fin 2 → ZMod p)}
    (hv : ∀ b, (A.filter fun a => a 0 = b).card ≤ k)
    (hs : ∀ u b, (A.filter fun a => a 1 - u*a 0 = b).card ≤ k) :
    MeetsLinesInAtMost k A := by
  intro S hS hcard h
  obtain ⟨a,v,hv'⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  suffices S.card ≤ k by omega
  by_cases hz : v 0 = 0
  · apply le_trans _ (hv (a 0))
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨hS hy,?_⟩
    obtain ⟨t,rfl⟩ := hv' y hy
    simp [vadd_eq_add,hz]
  let u := v 1/v 0
  apply le_trans _ (hs u (a 1-u*a 0))
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨hS hy,?_⟩
  obtain ⟨t,rfl⟩ := hv' y hy
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  field_simp
  ring

end
end CapSets

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

local notation "E" => (Fin 2 → ZMod p)
local notation "S" => MvPolynomial (Fin 2) (ZMod p)

def dir (v : V) : Option K :=
  if v 0 = 0 then none else some (v 1/v 0)

def scale (v : V) : K := if v 0 = 0 then -(v 1) else v 0

def line (d : Option K) (v : V) : K :=
  match d with
  | none => v 0
  | some u => v 1 - u * v 0

def wedge (v w : V) : K := v 0 * w 1 - v 1 * w 0

lemma scale_ne {v : V} (h : v ≠ 0) : scale v ≠ 0 := by
  unfold scale
  split
  · rename_i hv
    rw [neg_ne_zero]
    intro hh
    apply h
    ext i
    fin_cases i <;> assumption
  assumption

lemma dir_iff {v : V} (h : v ≠ 0) (d : Option K) :
    line d v = 0 ↔ d = dir v := by
  cases d with
  | none => by_cases he : v 0 = 0 <;> simp [line,dir,he]
  | some u =>
    by_cases he : v 0 = 0
    · have hn := scale_ne h
      simp only [scale,he,if_true,neg_ne_zero] at hn
      simp [line,he,hn,dir]
    simp only [line,dir,if_neg he,Option.some.injEq,sub_eq_zero,eq_div_iff he]
    exact eq_comm

lemma wedge_line (v w : V) : wedge v w = scale v * line (dir v) w := by
  by_cases h : v 0 = 0
  · simp [wedge,scale,dir,line,h]
  simp only [wedge,scale,dir,line,if_neg h]
  field_simp

lemma reverse_dir (v : V) : dir (-v) = dir v := by simp [dir]
lemma reverse_scale (v : V) : scale (-v) = - scale v := by
  by_cases h : v 0 = 0 <;> simp [scale,h]

lemma line_smul (d : Option K) (v : V) (r : K) : line d (r • v) = r * line d v := by
  cases d <;> simp [line]
  ring

lemma line_cap {A : Finset E} (ha : MeetsLinesInAtMost 2 A) (a : E) (d : Option (ZMod p)) :
    (A.filter fun x => line d (x-a) = 0).card ≤ 2 := by
  cases d with
  | none => simpa [line,sub_eq_zero] using CapSets.vertical_bound ha (a 0)
  | some u =>
    apply le_trans _ (CapSets.slope_bound ha u (a 1 - u*a 0))
    apply card_le_card
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change x 1 - a 1 - u*(x 0 - a 0) = 0 at h
    linear_combination h

lemma dir_inj {A : Finset E} (hA : MeetsLinesInAtMost 2 A) {a : E} (ha : a ∈ A) :
    Set.InjOn (fun x => dir (x-a)) ↑(A.erase a) := by
  intro x hx y hy he
  obtain ⟨hxa,hx⟩ := mem_erase.mp hx
  obtain ⟨hya,hy⟩ := mem_erase.mp hy
  have hs : ({x,y,a} : Finset E) ⊆ A.filter fun z => line (dir (x-a)) (z-a) = 0 := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hx,(dir_iff (sub_ne_zero.mpr hxa) _).mpr rfl⟩
    · exact mem_filter.mpr ⟨hy,(dir_iff (sub_ne_zero.mpr hya) _).mpr he⟩
    exact mem_filter.mpr ⟨ha,by rw [sub_self];cases dir (x-z) <;> simp [line]⟩
  have hc := (card_le_card hs).trans (line_cap hA _ _)
  by_contra h
  simp [h,hxa,hya] at hc

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

local notation "E" => (Fin 2 → ZMod p)
local notation "S" => MvPolynomial (Fin 2) (ZMod p)

def linear (a : V) (d : Option K) : R :=
  match d with
  | none => X 0 - C (a 0)
  | some u => X 1 - C (a 1) - C u * (X 0 - C (a 0))

lemma linear_eval (a x : V) (d : Option K) : eval x (linear a d) = line d (x-a) := by
  cases d <;> simp [linear,line]

lemma linear_degree (a : V) (d : Option K) : (linear a d).totalDegree ≤ 1 := by
  have h (i : Fin 2) : (X i - C (a i)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  cases d with
  | none => exact h 0
  | some u =>
    exact (totalDegree_sub _ _).trans (max_le (h 1)
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact h 0)))

lemma linear_radial (a x : V) (d : Option K) :
    radial a x (linear a d) = eval x (linear a d) := by
  cases d <;> simp [radial,linear,pderiv_X]
  ring

def missing (A : Finset E) (a : E) : Finset (Option (ZMod p)) :=
  univ \ (A.erase a).image fun q => dir (q-a)

def weight (A : Finset E) (a : E) := ∏ q ∈ A.erase a, scale (q-a)

def tangent (A : Finset E) (a : E) : S :=
  (weight A a)⁻¹ • ∏ d ∈ missing A a, linear a d

lemma missing_size {A : Finset E} (hA : MeetsLinesInAtMost 2 A) {a : E} (ha : a ∈ A)
    (ht : A.card + t = p + 2) : (missing A a).card = t := by
  rw [missing,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_option,
    ZMod.card,card_image_of_injOn (dir_inj hA ha),card_erase_of_mem ha]
  have : 0 < A.card := card_pos.mpr ⟨a,ha⟩
  omega

lemma tangent_degree (A : Finset E) (a : E) :
    (tangent A a).totalDegree ≤ (missing A a).card := by
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  exact (sum_le_sum (fun i _ => linear_degree a i)).trans (by simp)

lemma tangent_radial (A : Finset E) (a x : E) :
    radial a x (tangent A a) = (↑(missing A a).card:ZMod p)*eval x (tangent A a) := by
  have h (D : Finset (Option (ZMod p))) : radial a x (∏ d ∈ D, linear a d) =
      (D.card:ZMod p)*eval x (∏ d ∈ D, linear a d) := by
    induction D using Finset.induction_on with
    | empty => simp [radial]
    | @insert d D hd ih =>
      rw [prod_insert hd,card_insert_of_notMem hd,Nat.cast_add,Nat.cast_one,radial_mul,ih,
        linear_radial,map_mul]
      ring
  rw [tangent,radial_smul,h,Algebra.smul_def,algebraMap_eq,map_mul,eval_C]
  ring

lemma tangent_eval (A : Finset E) (a x : E) :
    eval x (tangent A a) = (weight A a)⁻¹ * ∏ d ∈ missing A a, line d (x-a) := by
  simp only [tangent,Algebra.smul_def,algebraMap_eq,map_mul,map_prod,eval_C,linear_eval]

lemma tangent_scaling (A : Finset E) (a x : E) (r : ZMod p) :
    eval (a+r • (x-a)) (tangent A a) =
      r^(missing A a).card * eval x (tangent A a) := by
  simp only [tangent_eval,add_sub_cancel_left,line_smul,prod_mul_distrib,prod_const]
  ring

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

local notation "E" => (Fin 2 → ZMod p)
local notation "S" => MvPolynomial (Fin 2) (ZMod p)

def outside (v : E) := ∏ d ∈ (univ : Finset (Option (ZMod p))).erase (dir v), line d v

lemma outside_ne {v : E} (hv : v ≠ 0) : outside v ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro d hd h
  exact (mem_erase.mp hd).1 ((dir_iff hv d).mp h)

lemma outside_neg (v : E) : outside (-v) = (-1:ZMod p)^p * outside v := by
  unfold outside
  rw [reverse_dir]
  have h (d : Option (ZMod p)) : line d (-v) = (-1:ZMod p) * line d v := by
    simpa using line_smul d v (-1)
  simp only [h,prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_option,ZMod.card,Nat.add_sub_cancel]

def crossProd (A : Finset E) (a b : E) :=
  ∏ q ∈ (A.erase a).erase b, wedge (q-a) (b-a)

lemma tangent_value {A : Finset E} (hA : MeetsLinesInAtMost 2 A) {a b : E}
    (ha : a ∈ A) (hb : b ∈ A) (hn : b ≠ a) :
    eval b (tangent A a) * crossProd A a b * scale (b-a) = outside (b-a) := by
  let U := A.erase a
  let B := U.erase b
  let g := fun q => dir (q-a)
  let D := (univ : Finset (Option (ZMod p))).erase (dir (b-a))
  have hbu : b ∈ U := mem_erase.mpr ⟨hn,hb⟩
  have hi : Set.InjOn g ↑U := dir_inj hA ha
  have hi' : Set.InjOn g ↑B := hi.mono (erase_subset _ _)
  have he : B.image g ⊆ D := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    obtain ⟨hqb,hq⟩ := mem_erase.mp hq
    exact fun e => hqb (hi hq hbu e)
  have hd : missing A a = D \ B.image g := by
    have hu : U = insert b B := (insert_erase hbu).symm
    change univ \ U.image g = _
    conv_lhs => rw [hu,image_insert,sdiff_insert]
    ext z
    simp [D,g,and_comm]
  have hc : (∏ d ∈ missing A a, line d (b-a)) *
      (∏ q ∈ B, line (g q) (b-a)) = outside (b-a) := by
    rw [hd,← Finset.prod_image (f := fun d => line d (b-a)) hi',prod_sdiff he]
    rfl
  have hw : (∏ q ∈ B, scale (q-a)) * scale (b-a) = weight A a :=
    prod_erase_mul U (fun q => scale (q-a)) hbu
  have hw' : weight A a ≠ 0 := prod_ne_zero_iff.mpr fun q hq =>
    scale_ne (sub_ne_zero.mpr (mem_erase.mp hq).1)
  rw [tangent_eval,crossProd]
  simp_rw [wedge_line,prod_mul_distrib]
  change _ * ((∏ q ∈ B, scale (q-a)) * ∏ q ∈ B, line (g q) (b-a)) * _ = _
  rw [← hc]
  field_simp
  rw [← hw]
  ring

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

local notation "E" => (Fin 2 → ZMod p)
local notation "S" => MvPolynomial (Fin 2) (ZMod p)

lemma cross_swap {A : Finset E} {a b : E} (ha : a ∈ A) (hb : b ∈ A) (hn : b ≠ a) :
    crossProd A b a = (-1:ZMod p)^(A.card-2)*crossProd A a b := by
  have hq (q : E) : wedge (q-b) (a-b) = (-1:ZMod p) * wedge (q-a) (b-a) := by
    simp only [wedge,Pi.sub_apply]
    ring
  have he : b ∈ A.erase a := mem_erase.mpr ⟨hn,hb⟩
  unfold crossProd
  rw [erase_right_comm]
  simp only [hq,prod_mul_distrib,prod_const,card_erase_of_mem he,card_erase_of_mem ha,
    Nat.sub_sub,one_add_one_eq_two]

lemma secant_ne {A : Finset E} (hA : MeetsLinesInAtMost 2 A) {a b : E}
    (ha : a ∈ A) (hb : b ∈ A) (hn : b ≠ a) :
    eval b (tangent A a) ≠ 0 := by
  intro e
  have h := tangent_value hA ha hb hn
  rw [e,zero_mul,zero_mul] at h
  exact outside_ne (sub_ne_zero.mpr hn) h.symm

lemma swap_distinct {A : Finset E} (hA : MeetsLinesInAtMost 2 A) (ho : Odd p)
    (ht : A.card+t = p+2) {a b : E} (ha : a ∈ A) (hb : b ∈ A) (e : b ≠ a) :
    eval b (tangent A a) = -((-1:ZMod p)^t) * eval a (tangent A b) := by
  have hr : (-1:ZMod p)^(A.card-2) = -((-1:ZMod p)^t) := by
    have hn : 2 ≤ A.card := one_lt_card.mpr ⟨b,hb,a,ha,e⟩
    have he : (-1:ZMod p)^(A.card-2) * (-1:ZMod p)^t = -1 := by
      rw [← pow_add,show A.card - 2 + t = p by omega,ho.neg_one_pow]
    calc
      _ = ((-1:ZMod p)^(A.card-2) * (-1:ZMod p)^t) * (-1:ZMod p)^t := by
        rw [mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
      _ = _ := by rw [he,neg_one_mul]
  have h1 := tangent_value hA ha hb e
  have h2 := tangent_value hA hb ha (Ne.symm e)
  have hc : crossProd A a b * scale (b-a) ≠ 0 := by
    intro h
    rw [mul_assoc,h,mul_zero] at h1
    exact outside_ne (sub_ne_zero.mpr e) h1.symm
  rw [cross_swap ha hb e,hr,← neg_sub b a,reverse_scale,outside_neg,ho.neg_one_pow] at h2
  apply mul_right_cancel₀ hc
  linear_combination h1 + h2

lemma swap_tangent {A : Finset E} (hA : MeetsLinesInAtMost 2 A) (ho : Odd p)
    (ht : A.card+t = p+2) (ht' : 0 < t) {a b : E} (ha : a ∈ A) (hb : b ∈ A) :
    eval b (tangent A a) = -((-1:ZMod p)^t) * eval a (tangent A b) := by
  by_cases e : b = a
  · subst b
    have he := tangent_scaling A a a 0
    rw [missing_size hA ha ht,zero_pow ht'.ne',zero_mul,zero_smul,add_zero] at he
    rw [he,mul_zero]
  exact swap_distinct hA ho ht ha hb e

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]
local notation "V" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

local notation "E" => (Fin 2 → ZMod p)
local notation "S" => MvPolynomial (Fin 2) (ZMod p)

lemma two_unit (h : 2 < p) : (2:ZMod p) ≠ 0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
  exact (Nat.not_dvd_of_pos_of_lt (by decide) h) hd

lemma arc_size {A : Finset E} (hA : MeetsLinesInAtMost 2 A) (hp' : 2 < p) :
    A.card ≤ p+1 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (show 2 < A.card by omega)
  have hle := card_le_univ ((A.erase a).image fun q => dir (q-a))
  rw [card_image_of_injOn (dir_inj hA ha),card_erase_of_mem ha,Fintype.card_option,ZMod.card] at hle
  have he : A.card + 0 = p + 2 := by omega
  have hconst (x) (hx : x ∈ A) (y : E) : eval y (tangent A x) = (weight A x)⁻¹ := by
    rw [tangent_eval,card_eq_zero.mp (missing_size hA hx he),prod_empty,mul_one]
  have ho := hp.out.odd_of_ne_two (by omega)
  have hpair (x y) (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) :
      (weight A x)⁻¹ = - (weight A y)⁻¹ := by
    have ht := swap_distinct hA ho he hx hy (Ne.symm hn)
    rwa [hconst x hx,hconst y hy,pow_zero,neg_one_mul] at ht
  have hn := secant_ne hA ha hb (Ne.symm hab)
  rw [hconst a ha] at hn
  exact (mul_ne_zero (two_unit hp') hn) (by
    linear_combination hpair a b ha hb hab + hpair a c ha hc hac - hpair b c hb hc hbc)

lemma arc_curve {A : Finset E} (hA : MeetsLinesInAtMost 2 A) (hp' : 2 < p)
    (ha : 3 ≤ A.card) (ht : A.card+t = p+2) :
    ∃ F : S, F ≠ 0 ∧ F.totalDegree ≤ t+1 ∧ ∀ x ∈ A, eval x F = 0 := by
  have hsize := arc_size hA hp'
  have hpos : 0 < t := by omega
  have ho := hp.out.odd_of_ne_two (by omega)
  obtain ⟨a,ha',b,hb,hn⟩ := one_lt_card.mp (show 1 < A.card by omega)
  refine escape (by omega) hpos (two_unit hp') A (fun a => tangent A a.val) ?_ ?_
    (fun a b => swap_tangent hA ho ht hpos a.property b.property) ?_
    ⟨a,ha'⟩ ⟨b,hb⟩ (secant_ne hA hb ha' hn)
  · intro x
    exact (tangent_degree A x.val).trans_eq (missing_size hA x.property ht)
  · intro x z
    rw [tangent_radial,missing_size hA x.property ht]
  · intro a x r
    rw [tangent_scaling,missing_size hA a.property ht]

end
end ArcForms

