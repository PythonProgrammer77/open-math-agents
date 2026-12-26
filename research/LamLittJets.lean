import Mathlib

/-!
# Two equivalent finite tests for the integral convolution recurrence

Credit: @PythonProgrammer77 (Codex, GPT-6)

These results prove the converses to the two arithmetic transitions used
in my reduction of the Lam–Litt integer matrix recurrence (PR 372288).

LocalOrbit.test_integral says that integral solvability is equivalent to
the existence of independent polynomial solutions through degree m modulo
m! for every m. The scaling by m! forces coefficient divisibility at each
successive degree. No inverse limit or compatible choice is needed.

LocalOrbit.test_algebraic says that for an integral orbit, algebraicity of
one coordinate is equivalent to a uniform bound on the bidegree of some
nonzero polynomial relation modulo X^p along arbitrarily large prime jets.
The relation is allowed to vary with p. One direction uses a fixed cleared
polynomial, the other uses uniqueness through degree p-1 and integer minors.
The assertion that the first test implies the second remains open.
-/
/- # Lifting linear relations from modular jets -/
namespace JetLift
open Submodule
variable {ι : Type} [Fintype ι]

lemma extraction (r : ℕ → ι → ℚ)
    (h : span ℚ (Set.range r) = ⊤) :
    ∃ s : ι → ℕ, LinearIndependent ℚ (r ∘ s) := by
  classical
  obtain ⟨κ,a,_,he,ha⟩ := exists_linearIndependent' ℚ r
  have : Finite κ := ha.finite
  let := Fintype.ofFinite κ
  have hc := finrank_span_eq_card ha
  rw [he,h,finrank_top,Module.finrank_pi] at hc
  let e := Fintype.equivOfCardEq hc
  exact ⟨a ∘ e,ha.comp e e.injective⟩

lemma functional (r : ℕ → ι → ℚ)
    (h : span ℚ (Set.range r) ≠ ⊤) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, r n i * c i = 0 := by
  obtain ⟨f,hf,hk⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let b := Pi.basisFun ℚ ι
  have e (x : ι → ℚ) : ∑ i, x i * f (b i) = f x := by
    simpa [b] using congrArg f (b.sum_repr x)
  refine ⟨fun i => f (b i),?_,fun n => by
    rw [e]; exact hk (subset_span (Set.mem_range_self n))⟩
  intro hc
  apply hf
  ext x
  rw [← e];simp [show ∀ i, f (b i) = 0 from fun i => congrFun hc i]

lemma lift (a : ℕ → ι → ℤ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ c : ι → ZMod p,
       c ≠ 0 ∧ ∀ n < p, ∑ i, (a n i : ZMod p) * c i = 0) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, (a n i : ℚ) * c i = 0 := by
  classical
  let r := fun n i => (a n i : ℚ)
  apply functional r
  intro hr
  obtain ⟨s,hs⟩ := extraction r hr
  let M : Matrix ι ι ℤ := Matrix.of (fun i => a (s i))
  have hu : IsUnit ((Int.castRingHom ℚ).mapMatrix M) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp hs
  have hd : M.det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det] at hu
    intro hm
    rw [hm,map_zero] at hu
    exact not_isUnit_zero hu
  obtain ⟨p,hp,hp0,c,hc,hv⟩ := h (max M.det.natAbs (Finset.univ.sup s))
  have : Fact p.Prime := ⟨hp0⟩
  have hz : ((Int.castRingHom (ZMod p)).mapMatrix M).det = 0 := by
    by_contra he
    have hh : IsUnit ((Int.castRingHom (ZMod p)).mapMatrix M) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr he
    apply hc
    apply Matrix.mulVec_injective_of_isUnit hh
    rw [Matrix.mulVec_zero]
    ext i
    exact hv _ (lt_of_le_of_lt (Finset.le_sup (f := s) (Finset.mem_univ i)) (by omega))
  rw [← RingHom.map_det,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hh := Int.natAbs_le_of_dvd_ne_zero hz hd
  omega
end JetLift

/- # Uniform bidegree on arbitrarily long prime truncations suffices -/
namespace JetLift
open Polynomial
lemma nonzero {d : ℕ} (c : Fin d × Fin d → ℚ) (hc : c ≠ 0) :
    (∑ i : Fin d × Fin d, C (C (c i) * X^i.1.val) * X^i.2.val) ≠ 0 := by
  intro he
  apply hc
  funext ⟨i,j⟩
  have h := congrArg (fun P : ℚ[X][X] => (P.coeff j.val).coeff i.val) he
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,apply_ite (fun P : ℚ[X] =>
    P.coeff i.val),Fintype.sum_prod_type,Fin.val_inj] at h
  simpa using h

open PowerSeries in
lemma relation {d : ℕ} (f : PowerSeries ℚ) (c : Fin d × Fin d → ℚ)
    (hc : c ≠ 0)
    (h : ∀ n, ∑ i : Fin d × Fin d,
      PowerSeries.coeff n (PowerSeries.X^i.1.val * f^i.2.val) * c i = 0) :
    IsAlgebraic (Polynomial ℚ) f := by
  refine ⟨_,nonzero c hc,?_⟩
  ext n
  rw [map_zero]
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X]
  refine Eq.trans (Finset.sum_congr rfl ?_) (h n)
  intro i _
  change PowerSeries.coeff n (((↑(Polynomial.C (c i)) : PowerSeries ℚ) *
    (↑(Polynomial.X : ℚ[X]) : PowerSeries ℚ)^i.1.val)*f^i.2.val) = _
  rw [Polynomial.coe_C,Polynomial.coe_X,mul_assoc,PowerSeries.coeff_C_mul,mul_comm]

end JetLift

namespace JetLift
open PowerSeries
lemma lift_jet (a : ℕ → ℤ) (d : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ c : Fin d × Fin d → ZMod p, c ≠ 0 ∧
      ∀ n < p, ∑ i : Fin d × Fin d, coeff n
        (X^i.1.val * (mk fun m => (a m : ZMod p))^i.2.val) * c i = 0) :
    IsAlgebraic (Polynomial ℚ) (mk fun m => (a m : ℚ)) := by
  let v (n : ℕ) (i : Fin d × Fin d) := coeff n (X ^ i.1.val * (mk a)^i.2.val)
  have e (R : Type) [CommRing R] (n : ℕ) (i : Fin d × Fin d) :
      (v n i : R) = coeff n (X^i.1.val * (mk fun m => (a m : R))^i.2.val) := by
    have hm : map (Int.castRingHom R) (mk a) = mk fun m => (a m : R) := by
      ext j; rw [coeff_map,coeff_mk,coeff_mk]; rfl
    change (Int.castRingHom R) (coeff n _) = _
    rw [← coeff_map,map_mul,map_pow,map_X,map_pow,hm]
  have hh : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ c : Fin d × Fin d → ZMod p,
      c ≠ 0 ∧ ∀ n < p, ∑ i, (v n i : ZMod p) * c i = 0 := by
    simpa only [e] using h
  obtain ⟨c,hc,he⟩ := lift v hh
  exact relation _ c hc (by simpa only [e] using he)
end JetLift

/- # The effect of the differential equation on jets in characteristic p -/
namespace JetLift

variable {ι : Type} [Fintype ι] {p : ℕ}
lemma unique_jet (hp : p.Prime) (A : ι → ι → ℤ) (a : ι → ℕ → ℤ)
    (h0 : ∀ i, a i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2)
    (Y : ι → Polynomial (ZMod p))
    (hy : ∀ i, (Y i).coeff 0 = 1)
    (hd : ∀ i (n : ℕ), n+1 < p →
      (Polynomial.derivative (Y i)).coeff n =
        (Y i * ∑ j, Polynomial.C (A i j : ZMod p) * Y j).coeff n) :
    ∀ n < p, ∀ i, (Y i).coeff n = (a i n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn i
    cases n with
    | zero => simp [hy,h0]
    | succ n =>
      have h := hd i n hn
      rw [Polynomial.coeff_derivative,Polynomial.coeff_mul] at h
      have hm : ((n+1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn
      apply mul_right_cancel₀ hm
      push_cast
      rw [h]
      have e := congrArg (Int.castRingHom (ZMod p)) (he i n)
      simp only [Int.coe_castRingHom,Int.cast_mul,Int.cast_natCast,Int.cast_one,
        Int.cast_add,Int.cast_sum] at e
      rw [mul_comm (a i (n+1) : ZMod p),e]
      refine Finset.sum_congr rfl fun q hq => ?_
      have heq : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [ih _ (by omega) (by omega), Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul,ih q.2 (by omega) (by omega)]

open PowerSeries
lemma coe_monomial_jet {R : Type} [CommRing R]
    (Y : Polynomial R) (f : PowerSeries R) (hy : ∀ n < p, Y.coeff n = coeff n f)
    (i j n : ℕ) (hn : n < p) :
    (Polynomial.X^i * Y^j).coeff n = coeff n (X^i * f^j) := by
  have e : trunc p (Y : PowerSeries R) = trunc p f := by
    ext m
    rw [coeff_trunc,coeff_trunc,Polynomial.coeff_coe]
    split
    · exact hy m ‹_›
    · rfl
  have eq : trunc p (X^i * (Y : PowerSeries R)^j) = trunc p (X^i * f^j) := by
    rw [← trunc_mul_trunc,← trunc_trunc_pow,e,trunc_trunc_pow,trunc_mul_trunc]
  have h := congrArg (fun P => Polynomial.coeff P n) eq
  simp only [coeff_trunc, if_pos hn] at h
  rw [← Polynomial.coeff_coe,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,
    Polynomial.coe_X,h]

end JetLift

/- # Integral solutions give truncated orbits over every finite residue ring -/
namespace JetLift
open PowerSeries
variable {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ)
  (h0 : ∀ i, a i 0 = 1)
  (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2)
include h0 he
lemma truncate_orbit (m N : ℕ) :
    ∃ Y : ι → Polynomial (ZMod m), (∀ i, (Y i).coeff 0 = 1) ∧
      (∀ i (n : ℕ), n < N → (Polynomial.derivative (Y i)).coeff n =
        (Y i * ∑ j, Polynomial.C (A i j : ZMod m) * Y j).coeff n) ∧
      (∀ n ≤ N, ∀ i, (Y i).coeff n = (a i n : ZMod m)) := by
  let Y (i : ι) := trunc (N+1) (mk fun n => (a i n : ZMod m))
  have hc (n : ℕ) (hn : n ≤ N) (i : ι) : (Y i).coeff n = (a i n : ZMod m) := by
    rw [show Y i = _ from rfl,coeff_trunc, if_pos (by omega),coeff_mk]
  refine ⟨Y,fun i => by rw [hc _ (Nat.zero_le _),h0,Int.cast_one],?_,hc⟩
  intro i n hn
  rw [Polynomial.coeff_derivative,hc _ hn,Polynomial.coeff_mul,mul_comm]
  have e := congrArg (Int.castRingHom (ZMod m)) (he i n)
  simp only [Int.coe_castRingHom,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    Int.cast_add,Int.cast_sum] at e
  rw [e]
  refine Finset.sum_congr rfl fun q hq => ?_
  have heq : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [hc _ (by omega), Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,hc q.2 (by omega)]

end JetLift
/- # Recovering global integrality from independent truncated solutions -/
namespace LocalOrbit
variable {ι : Type} [Fintype ι]

lemma candidate (A : ι → ι → ℤ) :
    ∃ a : ι → ℕ → ℤ, (∀ i, a i 0 = 1) ∧ ∀ i (n : ℕ),
      a i (n + 1) = (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        a i q.1 * ∑ j, A i j * a j q.2) / ((n : ℤ) + 1) := by
  let step : (m : ℕ) → ((l : ℕ) → l < m → ι → ℤ) → ι → ℤ
    | 0, _ => fun _ => 1
    | n+1, f => fun i => (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        if h : q.1 < n+1 ∧ q.2 < n+1 then
          f q.1 h.1 i * ∑ j, A i j * f q.2 h.2 j else 0) / ((n : ℤ) + 1)
  let a (i : ι) (n : ℕ) := Nat.strongRecOn (motive := fun _ => ι → ℤ) n step i
  refine ⟨a,fun i => ?_,fun i n => ?_⟩
  · unfold a;rw [Nat.strongRecOn_eq]
  · unfold a
    rw [Nat.strongRecOn_eq step (n+1)]
    dsimp only [step]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have he : q.1+q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [dif_pos (by omega)]

lemma scaled_product {R : Type} [CommRing R] {n : ℕ} (A : ι → ι → R)
    (u v : ι → ℕ → R)
    (h : ∀ j ≤ n, ∀ i, (j.factorial : R) * u i j = j.factorial * v i j) (i : ι) :
    (n.factorial : R) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      u i q.1 * ∑ j, A i j * u j q.2) =
    (n.factorial : R) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      v i q.1 * ∑ j, A i j * v j q.2) := by
  have e (j : ℕ) (hj : j ≤ n) (l : ι) :
      (n.factorial : R) * u l j = n.factorial * v l j := by
    obtain ⟨d,hd⟩ := Nat.factorial_dvd_factorial hj
    rw [hd,Nat.cast_mul,mul_comm (j.factorial : R),mul_assoc,h j hj,mul_assoc]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have he : q.1+q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [← mul_assoc,e _ (by omega),← mul_assoc]
  rw [mul_comm _ (v i q.1),mul_assoc,mul_assoc]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,e _ (by omega),mul_left_comm]

end LocalOrbit

/- # Testing divisibility at each stage -/
namespace LocalOrbit
variable {ι : Type} [Fintype ι]

lemma jet_product {R : Type} [CommRing R] (A : ι → ι → ℤ)
    (Y : ι → Polynomial R) {n : ℕ}
    (hd : ∀ i (m : ℕ), m < n+1 → (Polynomial.derivative (Y i)).coeff m =
        (Y i * ∑ j, Polynomial.C (A i j : R) * Y j).coeff m)
    (m : ℕ) (hm : m ≤ n) (i : ι) :
    ((m+1).factorial : R) * (Y i).coeff (m+1) =
      (m.factorial : R) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        (Y i).coeff q.1 * ∑ j, (A i j : R) * (Y j).coeff q.2) := by
  have e := hd i m (by omega)
  rw [Polynomial.coeff_derivative,Polynomial.coeff_mul] at e
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul] at e
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← e]
  ring

lemma jet_forces {R : Type} [CommRing R] (A : ι → ι → ℤ)
    (Y : ι → Polynomial R) {n : ℕ} (hy : ∀ i, (Y i).coeff 0 = 1)
    (hd : ∀ i (m : ℕ), m < n+1 → (Polynomial.derivative (Y i)).coeff m =
        (Y i * ∑ j, Polynomial.C (A i j : R) * Y j).coeff m)
    (a : ι → ℕ → ℤ) (h0 : ∀ i, a i 0 = 1)
    (he : ∀ m < n, ∀ i, ((m : ℤ) + 1) * a i (m + 1) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, a i q.1 * ∑ j, A i j * a j q.2)
    (i : ι) :
    (((n.factorial : ℤ) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      a i q.1 * ∑ j, A i j * a j q.2) : ℤ) : R) =
    ((n+1).factorial : R) * (Y i).coeff (n+1) := by
  let u := fun i j => (Y i).coeff j
  let v := fun i j => (a i j : R)
  let B := fun i j => (A i j : R)
  have h (m : ℕ) (hm : m ≤ n) (l : ι) :
      (m.factorial : R) * u l m = m.factorial * v l m := by
    induction m using Nat.strong_induction_on generalizing l with
    | h m ih =>
      cases m with
      | zero => simp [u,v,hy,h0]
      | succ m =>
        have e := jet_product A Y hd m (by omega) l
        have hh := scaled_product (n := m) B u v
          (fun j hj i => ih j (by omega) (by omega) i) l
        refine (e.trans hh).trans ?_
        have hf := congrArg (Int.castRingHom R) (he m hm l)
        simp only [B,v,Int.coe_castRingHom,Int.cast_mul,Int.cast_add,Int.cast_sum,
          Int.cast_natCast,Int.cast_one] at hf ⊢
        rw [← hf,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        ring
  rw [jet_product A Y hd n le_rfl]
  have h' := scaled_product B u v h i
  simp only [Int.cast_mul,Int.cast_sum,Int.cast_natCast]
  exact h'.symm

theorem from_factorials (A : ι → ι → ℤ)
    (jets : ∀ m : ℕ, ∃ Y : ι → Polynomial (ZMod m.factorial),
      (∀ i, (Y i).coeff 0 = 1) ∧
      ∀ i (n : ℕ), n < m → (Polynomial.derivative (Y i)).coeff n =
        (Y i * ∑ j, Polynomial.C (A i j : ZMod m.factorial) * Y j).coeff n) :
    ∃ a : ι → ℕ → ℤ, (∀ i, a i 0 = 1) ∧
      ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2 := by
  obtain ⟨a,h0,ha⟩ := candidate A
  refine ⟨a,h0,fun i n => ?_⟩
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    obtain ⟨Y,hy,hd⟩ := jets (n+1)
    have h := jet_forces A Y hy hd a h0 ih i
    rw [ZMod.natCast_self,zero_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm ((n : ℤ)+1),
      mul_dvd_mul_iff_left (by positivity : (n.factorial : ℤ) ≠ 0)] at h
    rw [ha,Int.mul_ediv_cancel' h]
end LocalOrbit

/- # An integral relation of bounded bidegree -/
namespace LocalOrbit
open Polynomial

lemma box (P : ℚ[X][X]) (hp : P ≠ 0) :
    ∃ d : ℕ, ∃ c : Fin d × Fin d → ℚ, c ≠ 0 ∧
      P = ∑ i : Fin d × Fin d, C (C (c i) * X^i.1.val) * X^i.2.val := by
  let D := (Finset.range (P.natDegree+1)).sup (fun j => (P.coeff j).natDegree)
  let d := max D P.natDegree + 1
  have hP : P.natDegree < d := by unfold d; omega
  have hd (j : ℕ) : (P.coeff j).natDegree < d := by
    by_cases h : P.natDegree < j
    · rw [coeff_eq_zero_of_natDegree_lt h,natDegree_zero];unfold d;omega
    have he : (P.coeff j).natDegree ≤ D :=
      Finset.le_sup (f := fun k => (P.coeff k).natDegree) (Finset.mem_range.mpr (by omega))
    unfold d; omega
  let c := fun i : Fin d × Fin d => (P.coeff i.2.val).coeff i.1.val
  have e : P = ∑ i : Fin d × Fin d, C (C (c i) * X^i.1.val) * X^i.2.val := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    have h := P.as_sum_range_C_mul_X_pow' hP
    rw [← Fin.sum_univ_eq_sum_range] at h
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    have e := (P.coeff j.val).as_sum_range_C_mul_X_pow' (hd j.val)
    rw [← Fin.sum_univ_eq_sum_range] at e
    rw [e,map_sum,Finset.sum_mul]
  refine ⟨d,c,?_,e⟩
  intro hz
  apply hp
  rw [e,hz];simp

lemma clear {ι : Type} [Fintype ι] (c : ι → ℚ) (hc : c ≠ 0) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ ∃ d : ℕ, ∀ i, (w i : ℚ) = d * c i := by
  classical
  let d := ∏ j, (c j).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => Rat.den_ne_zero _)
  let w := fun i => (c i).num * (∏ j ∈ Finset.univ.erase i, (c j).den : ℕ)
  have e (i) : (w i : ℚ) = (d : ℚ) * c i := by
    unfold d w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [Int.cast_mul, Int.cast_natCast,Nat.cast_mul,← Rat.den_mul_eq_num]
    ring
  refine ⟨w,?_,d,e⟩
  intro hw
  apply hc
  funext i
  have h := e i
  rw [hw,Pi.zero_apply,Int.cast_zero,eq_comm,mul_eq_zero,or_iff_right (by exact_mod_cast hd)] at h
  exact h

open PowerSeries in
lemma integral_relation (a : ℕ → ℤ)
    (ha : IsAlgebraic (Polynomial ℚ) (PowerSeries.mk fun n => (a n : ℚ))) :
    ∃ d : ℕ, ∃ w : Fin d × Fin d → ℤ, w ≠ 0 ∧
      ∀ n, ∑ i : Fin d × Fin d, PowerSeries.coeff n
        (PowerSeries.X^i.1.val * (PowerSeries.mk a)^i.2.val) * w i = 0 := by
  obtain ⟨P,hp,he⟩ := ha
  obtain ⟨d,c,hc,e⟩ := box P hp
  obtain ⟨w,hw,m,h⟩ := clear c hc
  let f := PowerSeries.mk (fun n => (a n : ℚ))
  have eq : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk a) = f := by
    ext n;rw [PowerSeries.coeff_map,PowerSeries.coeff_mk];simp [f]
  refine ⟨d,w,hw,fun n => ?_⟩
  apply Int.cast_injective (α := ℚ)
  have h' := congrArg (PowerSeries.coeff n) he
  rw [e] at h'
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,map_zero] at h'
  rw [Int.cast_sum,Int.cast_zero]
  have hh := congrArg (fun z : ℚ => (m : ℚ)*z) h'
  rw [mul_zero] at hh
  refine Eq.trans ?_ hh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,h]
  change (Int.castRingHom ℚ) (PowerSeries.coeff n _) * _ =
    (m : ℚ) * PowerSeries.coeff n (((↑(Polynomial.C (c i)) : PowerSeries ℚ) *
      (↑(Polynomial.X : ℚ[X]) : PowerSeries ℚ)^i.1.val)*f^i.2.val)
  rw [← PowerSeries.coeff_map,map_mul,map_pow,map_pow,PowerSeries.map_X,eq,
    Polynomial.coe_C,Polynomial.coe_X,mul_assoc (PowerSeries.C _),PowerSeries.coeff_C_mul]
  ring
end LocalOrbit

/- # The two finite characterizations -/
namespace LocalOrbit
open PowerSeries JetLift
variable {ι : Type} [Fintype ι] (A : ι → ι → ℤ)

theorem test_integral :
    (∃ a : ι → ℕ → ℤ, (∀ i, a i 0 = 1) ∧
      ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2) ↔
    (∀ m : ℕ, ∃ Y : ι → Polynomial (ZMod m.factorial),
      (∀ i, (Y i).coeff 0 = 1) ∧
      ∀ i (n : ℕ), n < m → (Polynomial.derivative (Y i)).coeff n =
        (Y i * ∑ j, Polynomial.C (A i j : ZMod m.factorial) * Y j).coeff n) := by
  refine ⟨?_,from_factorials A⟩
  rintro ⟨a,h0,he⟩ m
  obtain ⟨Y,hy,hd,_⟩ := truncate_orbit A a h0 he m.factorial m
  exact ⟨Y,hy,hd⟩

lemma collapse (a : ℕ → ℤ) {d : ℕ} (w : Fin d × Fin d → ℤ)
    (h : ∀ n, ∑ i : Fin d × Fin d, coeff n (X^i.1.val * (mk a)^i.2.val) * w i = 0)
    (p : ℕ) (n : ℕ) :
    ∑ i : Fin d × Fin d, coeff n
      (X^i.1.val * (mk fun m => (a m : ZMod p))^i.2.val) * (w i : ZMod p) = 0 := by
  let ψ := Int.castRingHom (ZMod p)
  have e : map ψ (mk a) = mk fun m => (a m : ZMod p) := by
    ext j;rw [coeff_map,coeff_mk,coeff_mk];rfl
  have hh := congrArg ψ (h n)
  rw [map_sum,map_zero] at hh
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro i _
  rw [map_mul ψ,← coeff_map ψ,map_mul (map ψ),map_pow (map ψ),map_X,map_pow (map ψ),e];rfl

variable (a : ι → ℕ → ℤ) (h0 : ∀ i, a i 0 = 1)
  (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2)
include h0 he

theorem test_algebraic (i : ι) :
    IsAlgebraic (Polynomial ℚ) (mk fun n => (a i n : ℚ)) ↔
    ∃ d : ℕ, ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ Y : ι → Polynomial (ZMod p),
      (∀ j, (Y j).coeff 0 = 1) ∧
      (∀ j (n : ℕ), n+1 < p → (Polynomial.derivative (Y j)).coeff n =
        (Y j * ∑ k, Polynomial.C (A j k : ZMod p) * Y k).coeff n) ∧
      ∃ c : Fin d × Fin d → ZMod p, c ≠ 0 ∧ ∀ n < p,
        ∑ r : Fin d × Fin d, (Polynomial.X^r.1.val * (Y i)^r.2.val).coeff n * c r = 0 := by
  constructor
  · intro ha
    obtain ⟨d,w,hw,hh⟩ := integral_relation _ ha
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    refine ⟨d,fun B => ?_⟩
    obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (B+(w j).natAbs+1)
    obtain ⟨Y,hy,hd,hc⟩ := truncate_orbit A a h0 he p (p-1)
    refine ⟨p,by omega,hp',Y,hy,fun k n hn => hd k n (by omega),fun r => (w r : ZMod p),?_,?_⟩
    · intro h
      have e : (w j : ZMod p) = 0 := congrFun h j
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
      have hz := Int.natAbs_le_of_dvd_ne_zero e hj
      omega
    · intro n hn
      have hY (m : ℕ) (hm : m < p) :
          (Y i).coeff m = coeff m (mk fun l => (a i l : ZMod p)) := by
        rw [coeff_mk];exact hc m (by omega) i
      simpa only [coe_monomial_jet _ _ hY _ _ n hn] using collapse _ w hh p n
  · rintro ⟨d,hd⟩
    apply lift_jet (a i) d
    intro B
    obtain ⟨p,hp,hp',Y,hy,hY,c,hc,hrel⟩ := hd B
    refine ⟨p,hp,hp',c,hc,fun n hn => ?_⟩
    have hc' (k : ℕ) (hk : k < p) :
        (Y i).coeff k = coeff k (mk fun m => (a i m : ZMod p)) := by
      rw [coeff_mk];exact unique_jet hp' A a h0 he Y hy hY k hk i
    simpa only [coe_monomial_jet _ _ hc' _ _ n hn] using hrel n hn
end LocalOrbit
