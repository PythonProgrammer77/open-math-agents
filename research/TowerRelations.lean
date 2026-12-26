import OMAStatements.S_mo_243113
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Regular.ProjectiveDimension
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open OMA.S_mo_243113 IsLocalRing
noncomputable section
namespace OMA.R_mo_243113_R3
/-!
## Relations in a tower

We use the finite-stage formulation of the Mittag-Leffler condition.
Projection to a fixed earlier ring eventually sees no change in the
relations on a finite row. We impose it only on complete towers.
-/

/-- Stabilization of images of relation modules in complete towers. -/
def H1 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i+1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∀ (n : ℕ) (a : Fin n → projLimRing S ψ) (i : ℕ),
      ∃ j ≥ i, ∀ k ≥ j, ∀ x : Fin n → projLimRing S ψ,
        (∑ l, (a l).val j * (x l).val j) = 0 →
        ∃ y : Fin n → projLimRing S ψ,
          (∑ l, (a l).val k * (y l).val k) = 0 ∧ ∀ l, (y l).val i = (x l).val i

namespace Relations
variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
lemma below {a b : projLimRing R φ} {k : ℕ} (e : ((Pi.evalRingHom R k).comp (projLimRing R φ).subtype) a = ((Pi.evalRingHom R k).comp (projLimRing R φ).subtype) b)
    {j : ℕ} (hj : j ≤ k) : ((Pi.evalRingHom R j).comp (projLimRing R φ).subtype) a = ((Pi.evalRingHom R j).comp (projLimRing R φ).subtype) b :=
  Nat.decreasingInduction (motive := fun i _ => a.1 i = b.1 i)
    (fun i _ h => by rw [← a.2 i, ← b.2 i, h]) e hj
-- Generalizes the compatible lift in the PID case by @bigdegenenergy.
-- Prescribed conditions need only hold on a tail. Extend downwards by projection.
lemma thread (φ : ∀ i : ℕ, R (i + 1) →+* R i) (k : ℕ) (P : ∀ i, R i → Prop)
    (h0 : ∃ a, P k a)
    (hs : ∀ i ≥ k, ∀ a, P i a → ∃ b, P (i+1) b ∧ φ i b = a) :
    ∃ x : projLimRing R φ, ∀ i ≥ k, P i (((Pi.evalRingHom R i).comp (projLimRing R φ).subtype) x) := by
  classical
  obtain ⟨a, ha⟩ := h0
  let s (i : ℕ) (x : R i) := if h : k ≤ i ∧ P i x then
    (hs i h.1 x h.2).choose else 0
  let x (j : ℕ) : R j := if h : k ≤ j then Nat.leRecOn h (s _) a else
    Nat.decreasingInduction (fun i _ => φ i) a (by omega : j ≤ k)
  have ini : x k = a := by simp [x, Nat.leRecOn_self]
  have step (i : ℕ) (hi : k ≤ i) : x (i+1) = s i (x i) := by
    simp [x, hi, hi.trans (Nat.le_succ i), Nat.leRecOn_succ]
  have hx (i : ℕ) (hi : k ≤ i) : P i (x i) := by
    induction i, hi using Nat.le_induction with
    | base => rwa [ini]
    | succ i hi ih =>
      rw [step i hi, show s i (x i) = _ from dif_pos (And.intro hi ih)]
      exact (hs i hi (x i) ih).choose_spec.1
  refine ⟨⟨x, fun i => ?_⟩, hx⟩
  rcases lt_trichotomy (i + 1) k with h | rfl | h
  · simp only [x, dif_neg (show ¬k ≤ i by omega), dif_neg (show ¬k ≤ i + 1 by omega)]
    exact (Nat.decreasingInduction_succ_left _ _ _ _).symm
  · simp [x, Nat.leRecOn_self]
  · have hi := Nat.le_of_lt_succ h
    rw [step i hi, show s i (x i) = _ from dif_pos (And.intro hi (hx i hi))]
    exact (hs i hi _ (hx i hi)).choose_spec.2

lemma onto (hs : ∀ i, Function.Surjective (φ i)) (k : ℕ) :
    Function.Surjective (((Pi.evalRingHom R k).comp (projLimRing R φ).subtype)) := by
  intro a
  obtain ⟨x,hx⟩ := thread φ k (fun i b => ∀ e : i = k, e ▸ b = a)
    ⟨a, by simp⟩ (by
      intro i hi b _
      obtain ⟨c,hc⟩ := hs i b
      exact ⟨c, fun h => False.elim (by omega),hc⟩)
  exact ⟨x, hx k le_rfl rfl⟩

lemma lower {x y : projLimRing R φ} {i j : ℕ} (h : i ≤ j) (e : x.val j = y.val j) :
    x.val i = y.val i :=
  below (a := x) (b := y) (k := j) e h

lemma dot {n : ℕ} (a x : Fin n → projLimRing R φ) (i : ℕ) :
    (∑ l, a l * x l : projLimRing R φ).val i = ∑ l, (a l).val i * (x l).val i := by
  let p := (Pi.evalRingHom R i).comp (projLimRing R φ).subtype
  exact (map_sum p (fun l => a l * x l) Finset.univ).trans
    (Finset.sum_congr rfl fun l _ => map_mul p (a l) (x l))

/-- Compatible solutions with a prescribed finite prefix. -/
lemma liftRow {n : ℕ} {a : Fin n → projLimRing R φ} {b : projLimRing R φ}
    (ml : ∀ i : ℕ, ∃ j ≥ i, ∀ k ≥ j, ∀ x : Fin n → projLimRing R φ,
        (∑ l, (a l).val j * (x l).val j) = 0 →
        ∃ y : Fin n → projLimRing R φ,
          (∑ l, (a l).val k * (y l).val k) = 0 ∧ ∀ l, (y l).val i = (x l).val i)
    (i : ℕ) (z : Fin n → projLimRing R φ)
    (hz : ∀ k : ℕ, ∃ y : Fin n → projLimRing R φ,
        (∑ l, (a l).val k * (y l).val k) = b.val k ∧ ∀ l, (y l).val i = (z l).val i) :
    ∃ y : Fin n → projLimRing R φ,
      (∑ l, a l * y l) = b ∧ ∀ l, (y l).val i = (z l).val i := by
  classical
  let X := Fin n → projLimRing R φ
  let E (k : ℕ) (y : X) := (∑ l, (a l).val k * (y l).val k) = b.val k
  have down {k m : ℕ} (h : m ≤ k) {y : X} (e : E k y) : E m y := by
    unfold E at *
    rw [← dot] at *
    exact lower (x := ∑ l, a l * y l) (y := b) h e
  let W (m : ℕ) (x : X) := ∀ k : ℕ, ∃ y : X, E k y ∧ ∀ l, (y l).val m = (x l).val m
  have init : W i z := hz
  have step (m : ℕ) (x : X) (hx : W m x) :
      ∃ y : X, W (m+1) y ∧ ∀ l, (y l).val m = (x l).val m := by
    obtain ⟨j, -, hj⟩ := ml (m+1)
    obtain ⟨y, hy, e⟩ := hx j
    refine ⟨y, ?_, e⟩
    intro k
    obtain ⟨u, hu, -⟩ := hx (max k j)
    have d : (∑ l, (a l).val j * ((y - u) l).val j) = 0 := by
      change (∑ l, (a l).val j * ((y l).val j - (u l).val j)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib, show _ = _ from hy,
        show _ = _ from down (le_max_right k j) hu, sub_self]
    obtain ⟨v, hv, ev⟩ := hj _ (le_max_right k j) (y-u) d
    refine ⟨v+u, down (le_max_left k j) ?_, fun l => ?_⟩
    · change (∑ l, (a l).val _ * ((v l).val (max k j) + (u l).val (max k j))) = _
      simp only [mul_add, Finset.sum_add_distrib, hv, zero_add]
      exact hu
    · change (v l).val (m+1) + (u l).val (m+1) = _
      rw [ev]
      exact sub_add_cancel _ _
  let seq : ∀ m, {x : X // W m x} := fun m =>
    if h : i ≤ m then
      Nat.leRecOn h
        (fun {m} (p : {x : X // W m x}) => (⟨_, (step m p.val p.property).choose_spec.1⟩ : {x : X // W (m+1) x})) (⟨z,init⟩ : {x : X // W i x})
    else ⟨z, fun k => by
      obtain ⟨u,hu,e⟩ := hz k
      exact ⟨u,hu,fun l => lower (x := u l) (y := z l) (by omega : m ≤ i) (e l)⟩⟩
  have si : (seq i).val = z := by simp [seq, Nat.leRecOn_self]
  have same (m : ℕ) (l : Fin n) : ((seq (m+1)).val l).val m = ((seq m).val l).val m := by
    by_cases h : i ≤ m
    · have hstep : (seq (m+1)).val = (step m (seq m).val (seq m).property).choose := by
        simp [seq, h, h.trans (Nat.le_succ m), Nat.leRecOn_succ]
      rw [hstep]
      exact (step m _ (seq m).property).choose_spec.2 l
    · by_cases h' : m+1 = i
      · rw [h',si];simp [seq,h]
      · simp [seq,h,show ¬ i ≤ m+1 by omega]
  let y : X := fun l => ⟨fun m => ((seq m).val l).val m,
    fun m => (((seq (m+1)).val l).property m).trans (same m l)⟩
  refine ⟨y, Subtype.ext (funext fun m => ?_), fun l => ?_⟩
  · obtain ⟨u,hu,e⟩ := (seq m).property m
    rw [dot]
    simp only [E, e] at hu
    exact hu
  · change ((seq i).val l).val i = _
    rw [si]

end Relations

namespace Relations
section Split
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A] [Module.Flat A B] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

/-- On any finitely generated submodule containing 1 a flat local
algebra admits a linear retraction to the base. -/
lemma retract (M : Submodule A B) (hm : M.FG) (one : M) (h1 : one.val = 1) :
    ∃ f : M →ₗ[A] A, f one = 1 := by
  have : Module.Finite A M := Module.Finite.iff_fg.mpr hm
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  obtain ⟨k,p,g,e⟩ := Module.Flat.exists_factorization_of_finitePresentation M.subtype
  have he : g (p one) = 1 := by rw [← LinearMap.comp_apply, ← e];exact h1
  have h : ∃ i, IsUnit (p one i) := by
    by_contra! h
    have hmem : g (p one) ∈ maximalIdeal B := by
      let b := Finsupp.basisSingleOne (R := A) (ι := Fin k)
      rw [← b.sum_repr (p one), map_sum]
      apply Ideal.sum_mem
      intro i _
      rw [map_smul, Algebra.smul_def]
      apply Ideal.mul_mem_right
      change algebraMap A B (p one i) ∈ maximalIdeal B
      exact fun hu => h i (isUnit_of_map_unit (algebraMap A B) _ hu)
    rw [he] at hmem
    exact hmem isUnit_one
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp hi
  exact ⟨a • ((Finsupp.lapply i).comp p),ha⟩

/-- Reflect a simultaneous finite linear system. -/
lemma reflect {k n : ℕ} (v : Fin n → Fin k → A) (x : Fin n → A)
    (y : Fin k → B) (e : ∀ i, (∑ j, v i j • y j) = algebraMap A B (x i)) :
    ∃ z : Fin k → A, ∀ i, (∑ j, v i j * z j) = x i := by
  let M := Submodule.span A (insert (1:B) (Set.range y))
  let one : M := ⟨1,Submodule.subset_span (Set.mem_insert 1 _)⟩
  let u (j : Fin k) : M := ⟨y j,Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  obtain ⟨f,hf⟩ := retract M (Submodule.fg_span ((Set.finite_range _).insert 1)) one rfl
  refine ⟨fun j => f (u j), fun i => ?_⟩
  have h : (∑ j, v i j • u j) = x i • one := by
    apply Subtype.ext
    rw [Submodule.coe_sum,Submodule.coe_smul_of_tower]
    simpa only [Submodule.coe_smul_of_tower, u, one, Algebra.smul_def, mul_one] using e i
  have he := congrArg f h
  simpa only [map_sum,map_smul,hf,smul_eq_mul,mul_one] using he

end Split
end Relations

namespace Relations
variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
  [∀ i, Algebra (R i) (S i)] [∀ i, Module.Flat (R i) (S i)]

/-- A relation over the larger tower at j is, at any earlier stage i,
a linear combination of reductions of relations valid at j in the
original tower. -/
lemma descend (hs : ∀ i, Function.Surjective (φ i)) (ht : ∀ i, Function.Surjective (ψ i))
    (f : projLimRing R φ →+* projLimRing S ψ)
    (hf : ∀ x i, (f x).val i = algebraMap (R i) (S i) (x.val i))
    {i j : ℕ} (hij : i ≤ j) {n : ℕ} (a : Fin n → projLimRing R φ)
    (x : Fin n → projLimRing S ψ) (h : (∑ l, (f (a l)).val j * (x l).val j) = 0) :
    ∃ (k : ℕ) (u : Fin n → Fin k → projLimRing R φ) (y : Fin k → S i),
      (∀ l, (x l).val i = ∑ t, (u l t).val i • y t) ∧
      ∀ t, (∑ l, (a l).val j * (u l t).val j) = 0 := by
  have he : (∑ l, (a l).val j • (x l).val j) = 0 := by
    simpa only [hf, Algebra.smul_def] using h
  obtain ⟨k,p,z,eq,hp⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun l => (a l).val j) (x := fun l => (x l).val j) he
  choose u hu using fun l t => onto hs j (p l t)
  choose y hy using fun t => onto ht j (z t)
  change ∀ l t, (u l t).val j = p l t at hu
  change ∀ t, (y t).val j = z t at hy
  refine ⟨k,u,fun t => (y t).val i,fun l => ?_,fun t => ?_⟩
  · have e : (x l).val j = (∑ t, f (u l t) * y t : projLimRing S ψ).val j := by
      rw [dot (fun t => f (u l t)) y j]
      simpa only [hf,hu,hy,Algebra.smul_def] using eq l
    have e' := lower (x := x l) (y := ∑ t, f (u l t) * y t) hij e
    rw [dot (fun t => f (u l t)) y i] at e'
    simpa only [hf,Algebra.smul_def] using e'
  · simpa only [hu] using hp t

variable [∀ i, IsNoetherianRing (R i)] [∀ i, IsLocalRing (S i)]
  [∀ i, IsLocalHom (algebraMap (R i) (S i))]

lemma reflectML (hs : ∀ i, Function.Surjective (φ i)) (ht : ∀ i, Function.Surjective (ψ i))
    (f : projLimRing R φ →+* projLimRing S ψ)
    (hf : ∀ x i, (f x).val i = algebraMap (R i) (S i) (x.val i))
    {n : ℕ} (a : Fin n → projLimRing R φ)
    (ml : ∀ i : ℕ, ∃ j ≥ i, ∀ k ≥ j, ∀ x : Fin n → projLimRing S ψ,
        (∑ l, (f (a l)).val j * (x l).val j) = 0 →
        ∃ y : Fin n → projLimRing S ψ,
          (∑ l, (f (a l)).val k * (y l).val k) = 0 ∧ ∀ l, (y l).val i = (x l).val i) :
    ∀ i : ℕ, ∃ j ≥ i, ∀ k ≥ j, ∀ x : Fin n → projLimRing R φ,
        (∑ l, (a l).val j * (x l).val j) = 0 →
        ∃ y : Fin n → projLimRing R φ,
          (∑ l, (a l).val k * (y l).val k) = 0 ∧ ∀ l, (y l).val i = (x l).val i := by
  intro i
  obtain ⟨j,hij,hj⟩ := ml i
  refine ⟨j,hij,?_⟩
  intro k hjk x hx
  obtain ⟨y,hy,ey⟩ := hj k hjk (fun l => f (x l)) (by
    simpa only [hf,map_sum,map_mul,map_zero] using congrArg (algebraMap (R j) (S j)) hx)
  obtain ⟨m,u,v,ev,hu⟩ := descend hs ht f hf (hij.trans hjk) a y hy
  obtain ⟨z,hz⟩ := reflect (fun l t => (u l t).val i) (fun l => (x l).val i) v
    (fun l => (ev l).symm.trans ((ey l).trans (hf (x l) i)))
  choose w hw using fun t => onto hs i (z t)
  change ∀ t, (w t).val i = z t at hw
  refine ⟨fun l => ∑ t, u l t * w t, ?_, ?_⟩
  · change (∑ l, (a l).val k * (∑ t, u l t * w t : projLimRing R φ).val k) = 0
    simp only [dot,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hu,zero_mul,Finset.sum_const_zero]
  · intro l
    rw [dot (u l) w i]
    simpa only [hw] using hz l
end Relations

namespace Relations
variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
  [∀ i, Algebra (R i) (S i)] [∀ i, Module.Flat (R i) (S i)]
  [∀ i, IsNoetherianRing (R i)] [∀ i, IsRegularLocalRing (S i)]
  [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
  [∀ i, IsLocalHom (algebraMap (R i) (S i))]

variable (h : H1) (hs : ∀ i, Function.Surjective (φ i)) (ht : ∀ i, Function.Surjective (ψ i))
    (f : projLimRing R φ →+* projLimRing S ψ)
    (hf : ∀ x i, (f x).val i = algebraMap (R i) (S i) (x.val i))
include h hs ht hf

lemma contract (I : Ideal (projLimRing R φ)) (hi : I.FG) (b : projLimRing R φ)
    (hb : f b ∈ I.map f) : b ∈ I := by
  obtain ⟨n,a,ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hi
  subst I
  rw [Ideal.map_span, ← Set.range_comp] at hb
  obtain ⟨x,hx⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  have exist (k : ℕ) : ∃ y : Fin n → projLimRing R φ,
      (∑ l, (a l).val k * (y l).val k) = b.val k := by
    have e : (∑ l, (a l).val k • (x l).val k) = algebraMap (R k) (S k) (b.val k) := by
      have eq := congrArg (fun t : projLimRing S ψ => t.val k) hx
      change (∑ l, x l * (f ∘ a) l : projLimRing S ψ).val k = (f b).val k at eq
      rw [dot] at eq
      simpa only [Function.comp_apply,hf,Algebra.smul_def,mul_comm] using eq
    obtain ⟨z,hz⟩ := reflect (fun (_ : Fin 1) l => (a l).val k)
      (fun _ => b.val k) (fun l => (x l).val k) (fun _ => e)
    choose y hy using fun l => onto hs k (z l)
    change ∀ l, (y l).val k = z l at hy
    exact ⟨y,by simpa only [hy] using hz 0⟩
  have ml := reflectML hs ht f hf a (h S ψ ht n (fun l => f (a l)))
  obtain ⟨j,-,hj⟩ := ml 0
  obtain ⟨u,hu⟩ := exist j
  have start (k : ℕ) : ∃ y : Fin n → projLimRing R φ,
      (∑ l, (a l).val k * (y l).val k) = b.val k ∧ ∀ l, (y l).val 0 = (u l).val 0 := by
    obtain ⟨w,hw⟩ := exist (max k j)
    have ew : (∑ l, (a l).val j * (w l).val j) = b.val j := by
      rw [← dot] at hw ⊢
      exact lower (x := ∑ l, a l * w l) (y := b) (le_max_right k j) hw
    obtain ⟨v,hv,ev⟩ := hj _ (le_max_right k j) (u-w) (by
      change (∑ l, (a l).val j * ((u l).val j - (w l).val j)) = 0
      simp only [mul_sub,Finset.sum_sub_distrib,hu,ew,sub_self])
    refine ⟨v+w, ?_, fun l => ?_⟩
    · rw [← dot]
      apply lower (x := ∑ l, a l * (v+w) l) (y := b) (le_max_left k j)
      rw [dot]
      change (∑ l, (a l).val _ * ((v l).val (max k j) + (w l).val (max k j))) = _
      simp only [mul_add,Finset.sum_add_distrib,hv,zero_add,hw]
    · change (v l).val 0 + (w l).val 0 = _
      rw [ev]
      exact sub_add_cancel _ _
  obtain ⟨y,hy,-⟩ := liftRow ml 0 u start
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨y, by simpa only [mul_comm] using hy⟩

lemma approximate {n : ℕ} (a : Fin n → projLimRing R φ)
    (x : Fin n → projLimRing S ψ) (hx : (∑ l, f (a l) * x l) = 0) (i : ℕ) :
    ∃ (k : ℕ) (u : Fin n → Fin k → projLimRing R φ) (y : Fin k → S i),
      (∀ l, (x l).val i = ∑ t, (u l t).val i • y t) ∧
      ∀ t, (∑ l, a l * u l t) = 0 := by
  have ml := reflectML hs ht f hf a (h S ψ ht n (fun l => f (a l)))
  obtain ⟨j,hij,hj⟩ := ml i
  obtain ⟨k,u,y,ey,hu⟩ := descend hs ht f hf hij a x (by
    rw [← dot (fun l => f (a l)) x j,hx];rfl)
  have lift (t : Fin k) : ∃ z : Fin n → projLimRing R φ,
      (∑ l, a l * z l) = 0 ∧ ∀ l, (z l).val i = (u l t).val i := by
    apply liftRow (b := 0) ml i (fun l => u l t)
    intro r
    obtain ⟨z,hz,ez⟩ := hj (max r j) (le_max_right r j) (fun l => u l t) (hu t)
    refine ⟨z,?_,ez⟩
    rw [← dot] at hz ⊢
    exact lower (x := ∑ l, a l * z l) (y := 0) (le_max_left r j) hz
  choose z hz ez using lift
  refine ⟨k,fun l t => z t l,y,fun l => ?_,hz⟩
  simpa only [ez] using ey l

end Relations

end OMA.R_mo_243113_R3
end
