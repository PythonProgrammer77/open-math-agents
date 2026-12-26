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
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Noetherian

open OMA.S_mo_243113 IsLocalRing
noncomputable section
namespace OMA.R_mo_243113_R3
/-!
# Testing stabilization on projections of two-generator colon ideals

Credit: @PythonProgrammer77 and Codex (GPT-6), for MathOverflow 243113.

H1 here is the all-row stabilization test of the first version of
TowerRelations. The final R3 reduction calls the equivalent test
Colons by the name H1 instead. Take a row of n+1 coefficients, form
the homogeneous polynomial of degree n in X and Y, and multiply by
a homogeneous form with reversed coefficients. Modulo the (n+1)st
powers of X and Y we read the dot product at bidegree (n,n).
Conversely an arbitrary annihilator gives a relation by reading its
coefficients in degree n. The towers with both power series variables
adjoined still satisfy every hypothesis.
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
end Relations
namespace ThreeTerms
open PowerSeries
section Variables
variable {A : Type} [CommRing A] [IsLocalRing A]

lemma maxPS (z : PowerSeries A) :
    z ∈ maximalIdeal (PowerSeries A) ↔ constantCoeff z ∈ maximalIdeal A :=
  not_congr PowerSeries.isUnit_iff_constantCoeff

/-- The maximal-ideal filtration on a power series ring. -/
lemma order (n : ℕ) (z : PowerSeries A) :
    z ∈ maximalIdeal (PowerSeries A) ^ n ↔
    ∀ d : ℕ, coeff d z ∈ maximalIdeal A ^ (n-d) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    constructor
    · intro hz d
      rw [← Ideal.smul_eq_mul] at hz
      refine Submodule.smul_induction_on (p := fun x =>
        coeff d x ∈ maximalIdeal A ^ (n+1-d)) hz ?_ ?_
      · intro a ha b hb
        change coeff d (a*b) ∈ _
        rw [coeff_mul]
        refine Ideal.sum_mem _ fun ⟨i,j⟩ hij => ?_
        have eq : i+j=d := Finset.mem_antidiagonal.mp hij
        by_cases h : i = 0
        · subst i
          rw [coeff_zero_eq_constantCoeff]
          have t := Ideal.mul_mem_mul ((maxPS _).mp ha) ((ih b).mp hb j)
          rw [← pow_succ'] at t
          exact Ideal.pow_le_pow_right (by omega : n+1-d ≤ n-j+1) t
        · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega : n+1-d ≤ n-j)
            ((ih b).mp hb j))
      · intro x y hx hy
        rw [map_add]
        exact add_mem hx hy
    · intro hz
      rw [eq_X_mul_shift_add_const z]
      apply add_mem
      · apply Ideal.mul_mem_mul
        · rw [maxPS,constantCoeff_X];exact zero_mem _
        apply (ih _).mpr
        intro d
        simpa only [coeff_mk, Nat.add_sub_add_right] using hz (d+1)
      · rw [← pow_succ']
        have le : (maximalIdeal A).map (C : A →+* PowerSeries A) ≤
            maximalIdeal (PowerSeries A) := by
          apply Ideal.map_le_iff_le_comap.mpr
          intro x hx
          rw [Ideal.mem_comap,maxPS,constantCoeff_C]
          exact hx
        have h : constantCoeff z ∈ maximalIdeal A ^ (n+1) := by
          simpa only [coeff_zero_eq_constantCoeff,Nat.sub_zero] using hz 0
        have hm := Ideal.mem_map_of_mem (C : A →+* PowerSeries A) h
        rw [Ideal.map_pow] at hm
        exact Ideal.pow_right_mono le _ hm

lemma completePS (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
  have : IsHausdorff (maximalIdeal (PowerSeries A)) (PowerSeries A) :=
    IsHausdorff.of_le_jacobson _ _ (maximalIdeal_le_jacobson _)
  have : IsPrecomplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
    constructor
    intro f h
    have lim (d : ℕ) : ∃ b : A, ∀ n : ℕ, coeff d (f (n+d)) - b ∈ maximalIdeal A ^ n := by
      have c : IsPrecomplete (maximalIdeal A) A := inferInstance
      obtain ⟨b,hb⟩ := c.prec (f := fun n => coeff d (f (n+d))) (by
        intro m n mn
        have hd := h (Nat.add_le_add_right mn d)
        rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,order] at hd
        rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
        simpa only [map_sub, Nat.add_sub_cancel] using hd d)
      exact ⟨b,fun n => by simpa only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] using hb n⟩
    choose b hb using lim
    refine ⟨PowerSeries.mk b,fun n => ?_⟩
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,order]
    intro d
    rw [map_sub,coeff_mk]
    by_cases e : d ≤ n
    · simpa only [Nat.sub_add_cancel e] using hb d (n-d)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge e)]
  exact IsAdicComplete.mk

lemma regularPS (A : Type) [CommRing A] [IsRegularLocalRing A] :
    IsRegularLocalRing (PowerSeries A) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime
    (P := maximalIdeal (PowerSeries A))
  rw [map_maximalIdeal_of_surjective _ constantCoeff_surj] at h
  refine le_trans ?_ (ringKrullDim_succ_le_ringKrullDim_powerseries (R := A))
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast h

end Variables
section Encoding
variable {A : Type} [CommRing A]

lemma mono (n : ℕ) (x : A) : monomial n x = X^n * C x := by
  rw [X_pow_eq]
  have e : C x = monomial 0 x := by ext i; rw [coeff_C,coeff_monomial]
  rw [e,monomial_mul_monomial,Nat.add_zero,one_mul]

lemma select {n : ℕ} (x : Fin (n+1) → A) (i : Fin (n+1)) :
    coeff i.val (coeff (n-i.val)
      (∑ j : Fin (n+1), monomial (n-j.val) (monomial j.val (x j)))) = x i := by
  rw [map_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_monomial,if_neg (by omega : n-i.val ≠ n-j.val)]
  · simp

lemma readRow {n : ℕ} (a : Fin (n+1) → A) (z : PowerSeries (PowerSeries A)) :
    coeff n (coeff n ((∑ i, monomial i.val (monomial (n-i.val) (a i))) * z)) =
      ∑ i : Fin (n+1), a i * coeff i.val (coeff (n-i.val) z) := by
  rw [Finset.sum_mul,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le : i.val ≤ n := by omega
  rw [mono, mul_assoc,coeff_X_pow_mul',if_pos le,coeff_C_mul,mono,mul_assoc,
    coeff_X_pow_mul',if_pos (Nat.sub_le _ _),coeff_C_mul,Nat.sub_sub_self le]

lemma readZero {n : ℕ} (a : Fin (n+1) → A) (u v z : PowerSeries (PowerSeries A))
    (h : X^(n+1) * u + C (X^(n+1)) * v +
      (∑ i, monomial i.val (monomial (n-i.val) (a i))) * z = 0) :
    (∑ i : Fin (n+1), a i * coeff i.val (coeff (n-i.val) z)) = 0 := by
  have e := congrArg (fun w : PowerSeries (PowerSeries A) => coeff n (coeff n w)) h
  simpa only [map_add,coeff_X_pow_mul',if_neg (Nat.not_succ_le_self n),
    coeff_C_mul,map_zero, zero_add,readRow] using e

set_option maxHeartbeats 720000 in
lemma makeZero {n : ℕ} (a x : Fin (n+1) → A) (h : (∑ i, a i*x i) = 0) :
    ∃ u v : PowerSeries (PowerSeries A), X^(n+1) * u + C (X^(n+1)) * v +
      (∑ i, monomial i.val (monomial (n-i.val) (a i))) *
        (∑ i, monomial (n-i.val) (monomial i.val (x i))) = 0 := by
  let J : Ideal (PowerSeries (PowerSeries A)) :=
    Ideal.span {X^(n+1)} ⊔ Ideal.span {C (X^(n+1))}
  let p (i : Fin (n+1)) := monomial i.val (monomial (n-i.val) (a i))
  let q (i : Fin (n+1)) := monomial (n-i.val) (monomial i.val (x i))
  have off (i j : Fin (n+1)) (hij : i ≠ j) : p i * q j ∈ J := by
    rw [show p i * q j = monomial (i.val+(n-j.val)) (monomial (n-i.val+j.val) (a i*x j)) by
      simp only [p,q,monomial_mul_monomial]]
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · apply (le_sup_right : Ideal.span {C (X^(n+1))} ≤ J)
      rw [Ideal.mem_span_singleton,mono,mono,map_mul,map_pow,map_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by omega : n+1 ≤ n-i.val+j.val)) _) _
    · apply (le_sup_left : Ideal.span {X^(n+1)} ≤ J)
      rw [Ideal.mem_span_singleton,mono]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have diag : (∑ i, p i * q i) = 0 := by
    have e (i) : p i * q i = monomial n (monomial n (a i*x i)) := by
      simp only [p,q,monomial_mul_monomial,Nat.add_sub_of_le (show i.val ≤ n by omega),
        Nat.sub_add_cancel (show i.val ≤ n by omega)]
    simp only [e,← map_sum,h,map_zero]
  have mem : (∑ i, p i) * (∑ j, q j) ∈ J := by
    rw [← sub_zero ((∑ i, p i) * (∑ j, q j)),← diag,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum,← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact Ideal.sum_mem _ fun j hj => off i j (Finset.mem_erase.mp hj).1.symm
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp mem
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp hv
  refine ⟨-r,-s,?_⟩
  change _ + _ + (∑ i, p i) * (∑ j, q j) = 0
  rw [← e,hr,hs,mul_neg,mul_neg,← neg_add,neg_add_cancel]

end Encoding
/-- Stabilization of the projections of colon ideals (a,b):c. -/
def Colons : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i+1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∀ (a b c : projLimRing S ψ) (i : ℕ),
      ∃ j ≥ i, ∀ k ≥ j, ∀ x : projLimRing S ψ,
        c.val j * x.val j ∈ Ideal.span {a.val j, b.val j} →
        ∃ y : projLimRing S ψ, c.val k * y.val k ∈ Ideal.span {a.val k, b.val k} ∧
          y.val i = x.val i

lemma relation {A : Type} [CommRing A] (a b z : A) :
    z ∈ Ideal.span {a,b} ↔ ∃ u v, a*u + b*v + z = 0 := by
  rw [Ideal.span_insert,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨-u,-v,by rw [mul_neg,mul_neg,← neg_add,neg_add_cancel]⟩
  · rintro ⟨u,v,e⟩
    refine ⟨_,Ideal.mem_span_singleton.mpr ⟨-u,rfl⟩,_,Ideal.mem_span_singleton.mpr ⟨-v,rfl⟩,?_⟩
    rw [mul_neg,mul_neg,← neg_add,eq_neg_of_add_eq_zero_left e,neg_neg]

theorem colons_suffice (h : Colons) : H1 := by
  intro S _ _ _ ψ hs n a i
  cases n with
  | zero =>
    refine ⟨i,le_rfl,fun k _ x _ => ⟨x,by simp,fun _ => rfl⟩⟩
  | succ n =>
    let D (i : ℕ) := PowerSeries (S i)
    let T (i : ℕ) := PowerSeries (D i)
    have : ∀ i, IsRegularLocalRing (D i) := fun i => regularPS (S i)
    have : ∀ i, IsAdicComplete (maximalIdeal (D i)) (D i) := fun i => completePS (S i)
    have : ∀ i, IsRegularLocalRing (T i) := fun i => regularPS (D i)
    have : ∀ i, IsAdicComplete (maximalIdeal (T i)) (T i) := fun i => completePS (D i)
    let φ (i : ℕ) : T (i+1) →+* T i := PowerSeries.map (PowerSeries.map (ψ i))
    have ht (i : ℕ) : Function.Surjective (φ i) :=
      PowerSeries.map_surjective _ (PowerSeries.map_surjective _ (hs i))
    let A := projLimRing T φ
    let p : A := ⟨fun _ => X^(n+1),fun j => by simp only [φ,T,D,map_pow,PowerSeries.map_X]⟩
    let q : A := ⟨fun _ => C (X^(n+1)),fun j => by simp only [φ,T,D,map_pow,PowerSeries.map_X,PowerSeries.map_C]⟩
    let r : A := ⟨fun j => ∑ l : Fin (n+1), monomial l.val (monomial (n-l.val) ((a l).val j)),
      fun j => by
        simp only [φ,T,D,map_sum,mono,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C]
        exact Finset.sum_congr rfl fun l _ => by rw [(a l).property j]⟩
    obtain ⟨j,hij,hj⟩ := h T φ ht p q r i
    refine ⟨j,hij,?_⟩
    intro k hjk x hx
    let z : A := ⟨fun j => ∑ l : Fin (n+1), monomial (n-l.val) (monomial l.val ((x l).val j)),
      fun j => by
        simp only [φ,T,D,map_sum,mono,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C]
        exact Finset.sum_congr rfl fun l _ => by rw [(x l).property j]⟩
    obtain ⟨u,v,e⟩ := makeZero (n := n) (fun l => (a l).val j) (fun l => (x l).val j) hx
    obtain ⟨y,hy,ey⟩ := hj k hjk z ((relation _ _ _).mpr ⟨u,v,e⟩)
    obtain ⟨u',v',eq⟩ := (relation _ _ _).mp hy
    let out (l : Fin (n+1)) : projLimRing S ψ := ⟨fun m =>
      coeff l.val (coeff (n-l.val) (y.val m)), fun m => by
        change ψ m (coeff l.val (coeff (n-l.val) (y.val (m+1)))) = coeff l.val (coeff (n-l.val) (y.val m))
        rw [← y.property m]
        simp only [φ,T,D,coeff_map]⟩
    refine ⟨out,?_,?_⟩
    · exact readZero (n := n) (fun l => (a l).val k) u' v' (y.val k) eq
    · intro l
      change coeff l.val (coeff (n-l.val) (y.val i)) = _
      rw [ey]
      exact select (n := n) (fun l => (x l).val i) l

theorem colons_of_rows (h : H1) : Colons := by
  intro S _ _ _ ψ hs a b c i
  obtain ⟨j,hij,hj⟩ := h S ψ hs 3 ![a,b,c] i
  refine ⟨j,hij,?_⟩
  intro k hjk x hx
  obtain ⟨u,v,e⟩ := (relation _ _ _).mp hx
  obtain ⟨U,hU⟩ := Relations.onto hs j u
  obtain ⟨V,hV⟩ := Relations.onto hs j v
  change U.val j = u at hU
  change V.val j = v at hV
  obtain ⟨y,hy,ey⟩ := hj k hjk ![U,V,x] (by
    rw [Fin.sum_univ_three]
    change a.val j * U.val j + b.val j * V.val j + c.val j * x.val j = 0
    rw [hU,hV]; exact e)
  rw [Fin.sum_univ_three] at hy
  exact ⟨y 2,(relation _ _ _).mpr ⟨(y 0).val k,(y 1).val k,hy⟩,ey 2⟩

theorem colon_iff : Colons ↔ H1 := ⟨colons_suffice,colons_of_rows⟩
end ThreeTerms
end OMA.R_mo_243113_R3
end
