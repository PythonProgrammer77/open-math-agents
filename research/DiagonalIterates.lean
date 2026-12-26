import OMAStatements.S_mo_105966

/-!
# One dilation per prime suffices for algebraicity under a degree bound

Credit: @PythonProgrammer77 (Codex, GPT-6). Includes my DiagonalLift
with its local model from DiagonalForward and determinants from #372288.
Source: MathOverflow 105966, van der Poorten on diagonals.

For arbitrarily large good primes suppose the reduction y has bounded
algebraic degree and satisfies y(X^n) = u(X,y)/v(X,y) for some n > 1,
with degrees in y at most L < n and degrees in X at most C(n-L).
Then the rational series is algebraic. Only C and the algebraic degree
bound have to be uniform. The same argument works for any rational series.

The m-fold iteration has bidegree at most (C(n^m-L^m), L^m). Reduce its
powers against the equation of y. Even an arbitrarily large cost per
step at this prime can be absorbed by increasing m. The dimension count
then gives a relation of uniformly bounded bidegree.
-/

namespace DiagonalBounds
open OMA.S_mo_105966 Filter PowerSeries

section
lemma good_prime {p : ℕ} (hp : p.Prime) [Fact p.Prime] : ∃ S : Subring ℚ,
    (∀ x : ℚ, x ∈ S ↔ ¬ p ∣ x.den) ∧
      ∃ φ : S →+* ZMod p, ∀ x : S, φ x = ((x:ℚ):ZMod p) := by

  let S : Subring ℚ := {
    carrier := {r : ℚ | r.den.Coprime p}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by intro x hx;simpa only [Set.mem_ofPred_eq,Rat.neg_den] using hx
    add_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.add_den_dvd x y)
    mul_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.mul_den_dvd x y) }
  have hs (x : ℚ) : x ∈ S ↔ ¬p ∣ x.den := by
    change x.den.Coprime p ↔ _
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  have hd (x : S) : ((x:ℚ).den:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp ((hs _).mp x.property)
  let φ : S →+* ZMod p := {
    toFun := fun x => ((x:ℚ):ZMod p)
    map_zero' := by simp
    map_one' := by simp
    map_add' := fun x y => Rat.cast_add_of_ne_zero (hd x) (hd y)
    map_mul' := fun x y => Rat.cast_mul_of_ne_zero (hd x) (hd y) }
  exact ⟨S,hs,φ,fun _ => rfl⟩

lemma misses (x : ℚ) : ∀ᶠ p : ℕ in atTop, ¬ p ∣ x.den := by
  filter_upwards [eventually_gt_atTop x.den] with p hp
  exact fun h => hp.not_ge (Nat.le_of_dvd x.den_pos h)

lemma avoids (x : ℚ) (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.num.natAbs,misses x] with p hp hd
  intro h

  rw [Rat.cast_def]
  refine div_ne_zero ?_ (mt (ZMod.natCast_eq_zero_iff ..).mp hd)
  intro hz
  have := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz) (Rat.num_ne_zero.mpr hx)
  omega

lemma specialize {p : ℕ} [Fact p.Prime] (f : PowerSeries ℚ)
    (S : Subring ℚ) (φ : S →+* ZMod p) (hφ : ∀ x, φ x = ((x:ℚ):ZMod p))
    (g : PowerSeries S) (hg : PowerSeries.map S.subtype g = f) :
    PowerSeries.map φ g = red p f := by

  ext n
  rw [red,coeff_mk,coeff_map,hφ,← hg,coeff_map,Rat.cast_def,div_eq_mul_inv]
  rfl

end

section
open Polynomial

lemma alg_iff (f : PowerSeries ℚ) :
    (∃ d, AlgDegLE ℚ f d) ↔ IsAlgebraic (Polynomial ℚ) f := by
  have e (F : ℚ[X][X]) : (F.map coeToPowerSeries.ringHom).eval f = aeval f F := by
    rw [eval_map,aeval_def]
    rfl
  constructor
  · rintro ⟨_,F,hF,_,he⟩
    exact ⟨F,hF,by rwa [← e]⟩
  rintro ⟨F,hF,he⟩
  exact ⟨_,F,hF,le_rfl,by rwa [e]⟩

end

section
section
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
lemma lift_matrix (a : ℕ → ι → ℚ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ ∃ _ : Fact p.Prime, ∃ c : ι → ZMod p, c ≠ 0 ∧
       ∃ (S : Subring ℚ) (φ : S →+* ZMod p), (∀ x, φ x = ((x:ℚ):ZMod p)) ∧
       ∃ b : ℕ → ι → S, (∀ n i, (b n i : ℚ) = a n i) ∧
         ∀ n ≤ B, ∑ i, φ (b n i) * c i = 0) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, a n i * c i = 0 := by
  classical
  apply functional a
  intro hr
  obtain ⟨s,hs⟩ := extraction a hr
  let M : Matrix ι ι ℚ := Matrix.of (fun i => a (s i))
  have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hs
  have hd : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨N,hN⟩ := eventually_atTop.mp (avoids M.det hd)
  obtain ⟨p,hp,hprime,c,hc,S,φ,hφ,b,hb,hv⟩ := h (max N (Finset.univ.sup s))
  let W : Matrix ι ι S := Matrix.of (fun i => b (s i))
  have heq : S.subtype.mapMatrix W = M := by
    ext i j
    exact hb _ _
  have hn : (φ.mapMatrix W).det ≠ 0 := by
    rw [← RingHom.map_det,hφ]
    have hw : S.subtype W.det = M.det := by rw [RingHom.map_det,heq]
    change ((S.subtype W.det:ℚ):ZMod p) ≠ 0
    rw [hw]
    exact hN p (by omega)
  have hh : IsUnit (φ.mapMatrix W) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  apply hc
  apply Matrix.mulVec_injective_of_isUnit hh
  rw [Matrix.mulVec_zero]
  ext i
  exact hv _ (le_trans (Finset.le_sup (f := s) (Finset.mem_univ i)) (le_max_right _ _))

end

end

section
section
open Polynomial
lemma nonzero {d e : ℕ} (c : Fin d × Fin e → ℚ) (hc : c ≠ 0) :
    (∑ i : Fin d × Fin e, Polynomial.C (Polynomial.C (c i) * Polynomial.X^i.1.val) * Polynomial.X^i.2.val) ≠ 0 := by
  intro he
  apply hc
  funext ⟨i,j⟩
  have h := congrArg (fun P : ℚ[X][X] => (P.coeff j.val).coeff i.val) he
  simp only [finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,apply_ite (fun P : ℚ[X] =>
    P.coeff i.val),Fintype.sum_prod_type,Fin.val_inj] at h
  simpa using h

open PowerSeries in
lemma relation {d e : ℕ} (f : PowerSeries ℚ) (c : Fin d × Fin e → ℚ)
    (hc : c ≠ 0)
    (h : ∀ n, ∑ i : Fin d × Fin e,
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
end

theorem finite_relations (f : PowerSeries ℚ) (d e : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      (∀ n, ¬ p ∣ (coeff n f).den) ∧ ∃ c : Fin d × Fin e → ZMod p, c ≠ 0 ∧
        ∀ n ≤ B, ∑ i : Fin d × Fin e, coeff n
          (X^i.1.val * (red p f)^i.2.val) * c i = 0) :
    ∃ d, AlgDegLE ℚ f d := by
  let r := fun n (i : Fin d × Fin e) => coeff n (X^i.1.val * f^i.2.val)
  apply (alg_iff f).mpr
  suffices ∃ c : Fin d × Fin e → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, r n i * c i = 0 by
    obtain ⟨c,hc,hh⟩ := this
    exact relation f c hc hh
  apply lift_matrix
  intro B
  obtain ⟨p,hp,hP,hf,c,hc,hv⟩ := h B
  let _ : Fact p.Prime := ⟨hP⟩
  obtain ⟨S,hs,φ,hφ⟩ := good_prime hP
  let g := f.toSubring S fun k => (hs _).mpr (hf k)
  have hg : PowerSeries.map S.subtype g = f := map_toSubring ..
  let b := fun n (i : Fin d × Fin e) => coeff n (X^i.1.val * g^i.2.val)
  have hm (K : Type) [CommRing K] (ψ : S →+* K) (n) (i : Fin d × Fin e) :
      ψ (b n i) = coeff n (X^i.1.val * (PowerSeries.map ψ g)^i.2.val) := by
    unfold b
    rw [← coeff_map,map_mul,map_pow,map_pow,map_X]
  refine ⟨p,hp,inferInstance,c,hc,S,φ,hφ,b,?_,?_⟩
  · intro n i
    change S.subtype (b n i) = _
    rw [hm,hg]
  intro n hn
  simpa only [hm,specialize f S φ hφ g hg] using
    (show ∑ i, coeff n (X^i.1.val * (red p f)^i.2.val) * c i = 0 from hv n hn)

end

section
variable {K : Type} [Field K]
lemma independent_dilate {ι : Type} [Fintype ι] (v : ι → PowerSeries K)
    (h : LinearIndependent K v) (n : ℕ) (hn : n ≠ 0) :
    LinearIndependent K (fun i : Fin n × ι => X^i.1.val * expand n hn (v i.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let w (r : Fin n) := ∑ i : ι, c (r,i) • v i
  have hw : ∑ r : Fin n, X^r.val * expand n hn (w r) = 0 := by
    simpa only [w, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Fintype.sum_prod_type] using hc
  rintro ⟨r,i⟩
  apply Fintype.linearIndependent_iff.mp h (fun j => c (r,j)) _ i
  change w r = 0
  ext m
  have he := congrArg (coeff (n*m+r.val)) hw
  rw [map_sum, map_zero, Finset.sum_eq_single r] at he
  · rwa [coeff_X_pow_mul, coeff_expand_mul, ← map_zero (coeff m)] at he
  · intro s _ hs
    rw [coeff_X_pow_mul']
    split
    · rename_i hle
      rw [coeff_expand, if_neg]
      rintro ⟨j,hj⟩
      have heq : n*m+r.val = n*j+s.val := by omega
      apply hs
      apply Fin.ext
      simpa [Nat.add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] using
        congrArg (· % n) heq.symm
    · rfl
  · simp

end

section
variable {K : Type} [Field K]
open Submodule

lemma shift_span {d a b : ℕ} (g : Fin d → PowerSeries K) (w : PowerSeries K)
    (h : w ∈ span K (Set.range fun k : Fin a × Fin d => X^k.1.val * g k.2))
    (r : ℕ) (hr : r+a ≤ b) :
    X^r * w ∈ span K (Set.range fun k : Fin b × Fin d => X^k.1.val * g k.2) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩, rfl⟩ := hz
    apply subset_span
    exact ⟨(⟨r+i.val,by omega⟩,j), by dsimp; rw [pow_add,mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem dilation_test {n d C : ℕ} (hn : n ≠ 0) (y q : PowerSeries K) (hq : q ≠ 0)
    (g : Fin d → PowerSeries K)
    (h : ∀ i : Fin (d+1), q * (expand n hn y)^i.val ∈
      span K (Set.range fun k : Fin (C*n) × Fin d => X^k.1.val * g k.2)) :
    ¬ LinearIndependent K (fun i : Fin (d*C+1) × Fin (d+1) => X^i.1.val * y^i.2.val) := by
  intro hi
  let B := d*C+1
  let b := fun k : Fin ((C+B)*n) × Fin d => X^k.1.val * g k.2
  let L := LinearMap.mul K (PowerSeries K) q
  have hk : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact fun x y hxy => mul_left_cancel₀ hq hxy
  have hd := (independent_dilate _ hi n hn).map' L hk
  have hs : span K (Set.range (L ∘ (fun i : Fin n × (Fin B × Fin (d+1)) =>
      X^i.1.val * expand n hn (X^i.2.1.val * y^i.2.2.val)))) ≤ span K (Set.range b) := by
    apply span_le.mpr
    rintro _ ⟨⟨r,j,i⟩,rfl⟩
    change q * (X^r.val * expand n hn (X^j.val * y^i.val)) ∈ _
    rw [map_mul,map_pow,map_pow,expand_X,← pow_mul]
    have hj : j.val+1 ≤ B := j.isLt
    have hl : (r.val+n*j.val)+C*n ≤ (C+B)*n := by
      nlinarith [Nat.mul_le_mul_left n hj, r.isLt]
    rw [show q * (X^r.val * (X^(n*j.val) * (expand n hn y)^i.val)) =
      X^(r.val+n*j.val) * (q * (expand n hn y)^i.val) by rw [pow_add];ring]
    exact shift_span g _ (h i) _ hl
  have := Module.Finite.span_of_finite (R := K) (Set.finite_range b)
  have he := (Submodule.finrank_mono hs).trans (finrank_range_le_card b)
  rw [finrank_span_eq_card hd] at he
  simp only [Fintype.card_prod,Fintype.card_fin,B] at he
  nlinarith [Nat.pos_of_ne_zero hn]

end

section
theorem lift_dilations (f : PowerSeries ℚ) (d C : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      (∀ k, ¬ p ∣ (coeff k f).den) ∧ ∃ n : ℕ, ∃ hn : n ≠ 0,
        ∃ q : PowerSeries (ZMod p), q ≠ 0 ∧ ∃ g : Fin d → PowerSeries (ZMod p),
          ∀ i : Fin (d+1), q * (expand n hn (red p f))^i.val ∈
            Submodule.span (ZMod p) (Set.range fun k : Fin (C*n) × Fin d =>
              X^k.1.val * g k.2)) :
    ∃ d, AlgDegLE ℚ f d := by
  apply finite_relations f (d*C+1) (d+1)
  intro B
  obtain ⟨p,hB,hp,hf,n,hn,q,hq,g,hg⟩ := h B
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp
    (dilation_test (C := C) hn (red p f) q hq g hg)
  refine ⟨p,hB,hp,hf,c,fun h0 => hi (congrFun h0 i),?_⟩
  intro j _
  simpa only [map_sum,coeff_smul,smul_eq_mul,mul_comm,map_zero] using congrArg (coeff j) hc

end

section
open Submodule
variable {K : Type} [Field K] {y : PowerSeries K}
variable {V : ℕ → ℕ → Submodule K (PowerSeries K)}
variable (hv : ∀ a b, V a b = span K (Set.range fun k : Fin (a+1) × Fin (b+1) =>
  X^k.1.val * y^k.2.val))
include hv

lemma monomial_in {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    X^i * y^j ∈ V a b := by
  rw [hv]
  exact subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩

lemma box_le {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : V a b ≤ V c d := by
  rw [hv a b]
  apply span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact monomial_in hv ((Nat.le_of_lt_succ i.isLt).trans ha) ((Nat.le_of_lt_succ j.isLt).trans hb)

lemma box_mul {a b c d : ℕ} {u v : PowerSeries K} (hu : u ∈ V a b) (hw : v ∈ V c d) :
    u*v ∈ V (a+c) (b+d) := by
  rw [hv] at hu hw
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem _ _ hx hz =>
    obtain ⟨⟨i,j⟩, rfl⟩ := hx
    obtain ⟨⟨k,l⟩, rfl⟩ := hz
    dsimp
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact monomial_in hv (by omega) (by omega)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_pow {a b : ℕ} {u : PowerSeries K} (hu : u ∈ V a b) (m : ℕ) :
    u^m ∈ V (m*a) (m*b) := by
  induction m with
  | zero => simpa using monomial_in hv (le_refl 0) (le_refl 0)
  | succ m ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact box_mul hv ih hu

lemma box_poly {a : ℕ} (P : Polynomial K) (hP : P.natDegree ≤ a) :
    (P : PowerSeries K) ∈ V a 0 := by
  rw [P.as_sum_range_C_mul_X_pow]
  change Polynomial.coeToPowerSeries.ringHom (∑ i ∈ Finset.range (P.natDegree+1),
    Polynomial.C (P.coeff i) * Polynomial.X ^ i) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  change (↑(Polynomial.C (P.coeff i) * (Polynomial.X : Polynomial K) ^ i) : PowerSeries K) ∈ _
  rw [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,← smul_eq_C_mul]
  apply Submodule.smul_mem
  simpa using monomial_in hv ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hP) (le_refl 0)

lemma box_pure {i j : ℕ} (h : i ≤ j) : y^i ∈ V 0 j := by
  simpa using monomial_in hv (le_refl 0) h

lemma box_finite {d : ℕ} (h : AlgDegLE K y d) :
    ∃ H, ∃ T : PowerSeries K, T ≠ 0 ∧ T ∈ V H 0 ∧ T * y^(d+1) ∈ V H d := by
  obtain ⟨F,hF,hd,he⟩ := h
  let r := F.natDegree
  let H := (Finset.range (r+1)).sup fun i => (F.coeff i).natDegree
  have ht (i : ℕ) (hi : i ≤ r) : (F.coeff i : PowerSeries K) ∈ V H 0 :=
    box_poly hv _ (Finset.le_sup (f := fun j => (F.coeff j).natDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine ⟨H, (F.coeff r : PowerSeries K), ?_, ht r le_rfl, ?_⟩
  · exact fun hx => Polynomial.leadingCoeff_ne_zero.mpr hF (Polynomial.coe_eq_zero_iff.mp hx)
  have ha : Polynomial.aeval y F = 0 := by
    rw [Polynomial.eval_map] at he
    rw [Polynomial.aeval_def]
    exact he
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ] at ha
  let t := d+1-r
  have e : (F.coeff r : PowerSeries K) * y^r =
      -(∑ i ∈ Finset.range r, (F.coeff i : PowerSeries K) * y^i) :=
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ha)
  rw [show d+1 = r+t by unfold r t; omega, pow_add, ← mul_assoc, e, neg_mul, Finset.sum_mul]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  have hi' : i < r := Finset.mem_range.mp hi
  rw [mul_assoc, ← pow_add]
  simpa using box_mul hv (ht i hi'.le) (box_pure hv (show i+t ≤ d by unfold t; omega))

lemma box_shift {a b i : ℕ} {u : PowerSeries K} (hu : u ∈ V a b) :
    X^i * u ∈ V (i+a) b := by
  have hx : (X : PowerSeries K)^i ∈ V i 0 := by
    simpa using monomial_in hv (le_refl i) (le_refl 0)
  simpa using box_mul hv hx hu

lemma box_step {a d H : ℕ} {u T : PowerSeries K}
    (ht : T ∈ V H 0) (he : T * y^(d+1) ∈ V H d) (hu : u ∈ V a d) :
    T * y * u ∈ V (a+H) d := by
  rw [hv] at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    dsimp
    rw [show T*y*(X^i.val*y^j.val) = X^i.val*(T*y^(j.val+1)) by rw [pow_succ];ring]
    apply box_le hv (Nat.add_le_add_right (Nat.le_of_lt_succ i.isLt) H) le_rfl
    apply box_shift hv
    by_cases hj : j.val = d
    · rwa [hj]
    simpa using box_mul hv ht (box_pure hv (show j.val+1 ≤ d by omega))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_clear {d H : ℕ} {T : PowerSeries K} (ht : T ∈ V H 0)
    (he : T * y^(d+1) ∈ V H d) (m k : ℕ) (hk : k ≤ m) :
    T^m * y^k ∈ V (m*H) d := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    simpa [this] using box_pure hv (Nat.zero_le d)
  | succ m ih =>
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact box_le hv le_rfl (Nat.zero_le d) (by simpa using box_pow hv ht (m+1))
    | succ k =>
      rw [Nat.succ_mul,show T^(m+1)*y^(k+1) = T*y*(T^m*y^k) by rw [pow_succ,pow_succ];ring]
      exact box_step hv ht he (ih k (by omega))

lemma box_normalize {a m d H : ℕ} {T u : PowerSeries K} (ht : T ∈ V H 0)
    (he : T * y^(d+1) ∈ V H d) (hu : u ∈ V a m) :
    T^m * u ∈ V (a+m*H) d := by
  rw [hv] at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    dsimp
    rw [mul_left_comm]
    apply box_le hv (Nat.add_le_add_right (Nat.le_of_lt_succ i.isLt) _) le_rfl
    exact box_shift hv (box_clear hv ht he _ j.val (Nat.le_of_lt_succ j.isLt))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_quotient {a b : ℕ} {u v z : PowerSeries K}
    (hu : u ∈ V a b) (hw : v ∈ V a b) (he : v*z = u)
    {i m : ℕ} (hi : i ≤ m) : v^m * z^i ∈ V (m*a) (m*b) := by
  have h := box_mul hv (box_pow hv hu i) (box_pow hv hw (m-i))
  rw [← add_mul, ← add_mul, Nat.add_sub_of_le hi] at h
  rwa [show v^m * z^i = u^i * v^(m-i) by
    rw [← he,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hi]]

lemma box_dilate {d C : ℕ} (hy : AlgDegLE K y d)
    (h : ∀ M : ℕ, ∃ n L : ℕ, M*(L+1) ≤ n ∧ ∃ hn : n ≠ 0,
      ∃ u v : PowerSeries K, v ≠ 0 ∧ u ∈ V (C*n) L ∧ v ∈ V (C*n) L ∧
        v * expand n hn y = u) :
    ∃ n : ℕ, ∃ hn : n ≠ 0, ∃ q : PowerSeries K, q ≠ 0 ∧
      ∃ g : Fin (d+1) → PowerSeries K,
        ∀ i : Fin (d+1+1), q * (expand n hn y)^i.val ∈
          span K (Set.range fun k : Fin (((d+1)*C+1)*n) × Fin (d+1) =>
            X^k.1.val * g k.2) := by
  obtain ⟨H,T,hT,ht,he⟩ := box_finite hv hy
  obtain ⟨n,L,hM,hn,u,v,hv0,hu,hw,huv⟩ := h ((d+1)*H+1)
  refine ⟨n,hn,T^((d+1)*L)*v^(d+1),mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hv0),
    (fun i => y^i.val),?_⟩
  intro i
  rw [mul_assoc]
  have hp := box_quotient hv hu hw huv (Nat.le_of_lt_succ i.isLt)
  have hq := box_normalize hv ht he hp
  let A := ((d+1)*C+1)*n
  have hA : 0 < A := by unfold A; positivity
  have hg : (d+1)*(C*n)+(d+1)*L*H ≤ A-1 := by
    apply Nat.le_sub_one_of_lt
    unfold A
    nlinarith
  have hx := box_le hv hg le_rfl hq
  rw [hv, Nat.sub_add_cancel hA] at hx
  exact hx

end

section
open Submodule
variable {K : Type} [Field K] {y : PowerSeries K}
variable {V : ℕ → ℕ → Submodule K (PowerSeries K)}
variable (hv : ∀ a b, V a b = span K (Set.range fun k : Fin (a+1) × Fin (b+1) =>
  X^k.1.val * y^k.2.val))
include hv

lemma box_subst {n L a b A : ℕ} (hn : n ≠ 0) {v w : PowerSeries K}
    (hw : w ∈ V a b) (hu : v * expand n hn y ∈ V A L) (hz : v ∈ V A L) :
    v^b * expand n hn w ∈ V (n*a+b*A) (b*L) := by
  rw [hv] at hw
  induction hw using Submodule.span_induction with
  | mem z hs =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hs
    dsimp
    rw [map_mul,map_pow,map_pow,expand_X,← pow_mul,mul_left_comm]
    apply box_le hv (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.le_of_lt_succ i.isLt)) _) le_rfl
    exact box_shift hv (box_quotient hv hu hz rfl (Nat.le_of_lt_succ j.isLt))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add,mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h => rw [map_smul,mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_iterate {n L C : ℕ} (hn : n ≠ 0) (hl : L < n) {v : PowerSeries K}
    (hu : v * expand n hn y ∈ V (C*(n-L)) L) (hz : v ∈ V (C*(n-L)) L)
    (hne : v ≠ 0) (m : ℕ) :
    ∃ w : PowerSeries K, w ≠ 0 ∧ w ∈ V (C*(n^m-L^m)) (L^m) ∧
      w * expand (n^m) (pow_ne_zero _ hn) y ∈ V (C*(n^m-L^m)) (L^m) := by
  induction m with
  | zero =>
    refine ⟨1,one_ne_zero,?_,?_⟩
    · simpa using box_pure hv (Nat.zero_le 1)
    · simpa using box_pure hv (le_refl 1)
  | succ m ih =>
    obtain ⟨w,hne',hw,he⟩ := ih
    have eq : n*(C*(n^m-L^m))+L^m*(C*(n-L)) = C*(n^(m+1)-L^(m+1)) := by
      have hp := Nat.pow_le_pow_left hl.le m
      have hp' := Nat.pow_le_pow_left hl.le (m+1)
      zify [hp,hp',hl.le]
      ring
    have he₁ := box_subst hv hn hw hu hz
    have he₂ := box_subst hv hn he hu hz
    rw [eq,← pow_succ] at he₁ he₂
    refine ⟨_,mul_ne_zero (pow_ne_zero _ hne) ?_,he₁,?_⟩
    · intro hx
      apply hne'
      ext k
      rw [← coeff_expand_mul n hn w k,hx,map_zero,map_zero]
    rw [map_mul,← mul_assoc] at he₂
    rw [← expand_mul n hn _ (pow_ne_zero _ hn)] at he₂
    simpa only [pow_succ' n] using he₂

end

section
lemma growth {n L : ℕ} (hn : 1 < n) (hl : L < n) (M : ℕ) :
    ∃ m : ℕ, M*(L^m+1) ≤ n^m := by
  have hn' : 0 < n := by omega
  have h (t : ℕ) (ht : t < n) (m : ℕ) : m*t^m ≤ n^(m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := Nat.pow_le_pow_left ht.le (m+1)
      rw [pow_succ n (m+1)]
      calc
        _ = m*t^m*t + t^(m+1) := by ring
        _ ≤ n^(m+1)*t+n^(m+1) := Nat.add_le_add (Nat.mul_le_mul_right _ ih) hm
        _ ≤ _ := by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ ht
  let m := 2*M*n
  refine ⟨m,?_⟩
  have h₁ := h L hl m
  have h₂ := h 1 hn m
  simp only [one_pow,mul_one] at h₂
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n by omega)
  unfold m at *
  rw [pow_succ] at h₁ h₂
  nlinarith

open Submodule
variable {K : Type} [Field K] {y : PowerSeries K}
variable {V : ℕ → ℕ → Submodule K (PowerSeries K)}
variable (hv : ∀ a b, V a b = span K (Set.range fun k : Fin (a+1) × Fin (b+1) =>
  X^k.1.val * y^k.2.val))
include hv

theorem iterate_quotient {n L C : ℕ} (hn : 1 < n) (hl : L < n) {v : PowerSeries K}
    (hu : v * expand n (by omega) y ∈ V (C*(n-L)) L) (hz : v ∈ V (C*(n-L)) L)
    (hne : v ≠ 0) :
    ∀ M : ℕ, ∃ t s : ℕ, M*(s+1) ≤ t ∧ ∃ ht : t ≠ 0,
      ∃ u w : PowerSeries K, w ≠ 0 ∧ u ∈ V (C*t) s ∧ w ∈ V (C*t) s ∧
        w * expand t ht y = u := by
  intro M
  obtain ⟨m,hm⟩ := growth hn hl M
  have hn' : n ≠ 0 := by omega
  obtain ⟨w,hw,hwi,he⟩ := box_iterate hv hn' hl hu hz hne m
  have hb := box_le hv (Nat.mul_le_mul_left C (Nat.sub_le (n^m) (L^m))) (le_refl (L^m))
  exact ⟨n^m,L^m,hm,pow_ne_zero _ hn',_,w,hw,hb he,hb hwi,rfl⟩

end

theorem one_dilation (f : PowerSeries ℚ) (d C : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (∀ k, ¬ p ∣ (coeff k f).den) ∧
      AlgDegLE (ZMod p) (red p f) d ∧
      let y := red p f
      let V := fun a b : ℕ => Submodule.span (ZMod p)
        (Set.range fun k : Fin (a+1) × Fin (b+1) => X^k.1.val * y^k.2.val)
      ∃ n L : ℕ, ∃ hn : 1 < n, L < n ∧ ∃ v : PowerSeries (ZMod p), v ≠ 0 ∧
        v ∈ V (C*(n-L)) L ∧ v * expand n (by omega) y ∈ V (C*(n-L)) L) :
    ∃ D, AlgDegLE ℚ f D := by
  apply lift_dilations f (d+1) ((d+1)*C+1)
  intro B
  obtain ⟨p,hb,hp,hg,ha,n,L,hn,hl,v,hv,hw,hu⟩ := h B
  let _ : Fact p.Prime := ⟨hp⟩
  let V := fun a b : ℕ => Submodule.span (ZMod p)
    (Set.range fun k : Fin (a+1) × Fin (b+1) => X^k.1.val * (red p f)^k.2.val)
  have H := iterate_quotient (V := V) (C := C) (y := red p f)
    (fun _ _ => rfl) hn hl hu hw hv
  exact ⟨p,hb,hp,hg,box_dilate (V := V) (C := C) (fun _ _ => rfl) ha H⟩

end DiagonalBounds
