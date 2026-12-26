import OMAStatements.S_mo_105966

/-!
# Algebraic degree under prime reduction

Credit: @PythonProgrammer77 (Codex, GPT-6), including an adaptation
of the Eisenstein proof credited below.
Source: MathOverflow 105966. Van der Poorten's conjecture on diagonals.

For any algebraic power series over the rationals, its algebraic degree
is an upper bound on the reduced degree at every sufficiently large prime.
The denominator condition is also proved. No diagonal assumption is needed.

Use a minimal relation to get an integral model for the series at almost
all primes. Separately lift the specified relation to each local ring.
A fixed nonzero coefficient of this relation stays nonzero and the
specialization cannot increase the degree in the series variable.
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

lemma eval_change {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : R[X][X]) (g : PowerSeries R) :
    ((F.map (mapRingHom φ)).map coeToPowerSeries.ringHom).eval (PowerSeries.map φ g) =
      PowerSeries.map φ ((F.map coeToPowerSeries.ringHom).eval g) := by
  rw [← eval_map_apply,Polynomial.map_map,Polynomial.map_map]
  have he : (coeToPowerSeries.ringHom (R:=S)).comp (mapRingHom φ) =
      (PowerSeries.map φ).comp coeToPowerSeries.ringHom := by
    apply RingHom.ext
    intro u
    change ((u.map φ):PowerSeries S) = PowerSeries.map φ (u:PowerSeries R)
    ext n
    rw [Polynomial.coeff_coe,Polynomial.coeff_map,PowerSeries.coeff_map,Polynomial.coeff_coe]
  rw [he]

lemma coeff_ok (F : ℚ[X][X]) :
    ∀ᶠ p : ℕ in atTop, ∀ i j, ¬p ∣ ((F.coeff i).coeff j).den := by
  have h (Q : ℚ[X]) : ∀ᶠ p : ℕ in atTop, ∀ j, ¬p ∣ (Q.coeff j).den := by
    filter_upwards [(eventually_all_finite Q.finite_range_coeff).mpr (fun x _ => misses x)]
      with p hp
    exact fun j => hp _ (Set.mem_range_self j)
  filter_upwards [(eventually_all_finite F.finite_range_coeff).mpr (fun Q _ => h Q)] with p hp
  exact fun i => hp _ (Set.mem_range_self i)

lemma integral_model (F : ℚ[X][X]) (S : Subring ℚ) (h : ∀ i j, (F.coeff i).coeff j ∈ S) :
    ∃ G : (Polynomial S)[X], G.map (mapRingHom S.subtype) = F ∧ G.natDegree = F.natDegree := by
  have hm : F ∈ lifts (mapRingHom S.subtype) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    apply (mem_lifts _ (f:=S.subtype)).mp
    exact (lifts_iff_coeff_lifts _).mpr fun j => ⟨⟨_,h i j⟩,rfl⟩
  obtain ⟨G,hg,he⟩ := exists_degree_eq_of_mem_lifts hm
  exact ⟨G,hg,by rw [natDegree,natDegree,he]⟩

lemma nonzero_index (F : ℚ[X][X]) (h : F ≠ 0) : ∃ i j, (F.coeff i).coeff j ≠ 0 := by
  by_contra! hn
  apply h
  ext i j
  simp [hn]

end

section
open Polynomial

lemma preserves {f : PowerSeries ℚ} {d : ℕ} (h : AlgDegLE ℚ f d) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (∀ n, ¬p ∣ (PowerSeries.coeff n f).den) → AlgDegLE (ZMod p) (red p f) d := by
  obtain ⟨F,hF,hd,he⟩ := h
  obtain ⟨i,j,hij⟩ := nonzero_index F hF
  filter_upwards [coeff_ok F,avoids _ hij] with p hp hu
  intro hP hf
  let _ : Fact p.Prime := ⟨hP⟩
  obtain ⟨S,hs,φ,hφ⟩ := good_prime hP
  obtain ⟨G,hG,hdeg⟩ := integral_model F S (fun i j => (hs _).mpr (hp i j))
  let g := f.toSubring S fun n => (hs _).mpr (hf n)
  have hg : PowerSeries.map S.subtype g = f := map_toSubring ..
  have hz : (G.map coeToPowerSeries.ringHom).eval g = 0 := by
    apply PowerSeries.map_injective S.subtype Subtype.val_injective
    rw [map_zero,← eval_change,hG,hg]
    exact he
  refine ⟨G.map (mapRingHom φ),?_,natDegree_map_le.trans (hdeg.le.trans hd),?_⟩
  · intro hzero
    have hh := congrArg (fun T : ℚ[X][X] => (T.coeff i).coeff j) hG
    have hm := congrArg (fun T : (ZMod p)[X][X] => (T.coeff i).coeff j) hzero
    simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at hh hm
    change ((G.coeff i).map S.subtype).coeff j = _ at hh
    change ((G.coeff i).map φ).coeff j = 0 at hm
    rw [Polynomial.coeff_map] at hh hm
    rw [hφ] at hm
    rw [← hh] at hu
    exact hu hm
  rw [← specialize _ S φ hφ g hg,eval_change,hz,map_zero]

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

-- Local version of the Eisenstein argument in
-- proofs/LamLitt.lam_litt.variants.eisenstein.lean by @bouchetcyril-commits,
-- commit d624006b8018cba6d886c6c440c1afcc0756c30b, following @LordMike
-- and @joshuadc11. Work directly in the primes' local subrings.
lemma finite_den (f : PowerSeries ℚ) (h : IsAlgebraic (Polynomial ℚ) f) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, ¬p ∣ (PowerSeries.coeff n f).den := by
  classical
  obtain ⟨P0,hP0,hP0'⟩ := h
  have hexP : ∃ d, ∃ P : ℚ[X][X], P ≠ 0 ∧ aeval f P = 0 ∧ P.natDegree = d :=
    ⟨_, P0, hP0, hP0', rfl⟩
  obtain ⟨P, hPne, hPa, hPd⟩ := Nat.find_spec hexP
  have hDa : aeval f (derivative P) ≠ 0 := fun hD => by
    by_cases h0 : P.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0] at hPa hPne
      simp only [aeval_C] at hPa
      exact hPne (C_eq_zero.mpr (coe_eq_zero_iff.mp hPa))
    · exact Nat.find_min hexP (m := (derivative P).natDegree)
        (by have := natDegree_derivative_lt h0; omega)
        ⟨_, fun h => h0 (derivative_eq_zero.mp h), hD, rfl⟩
  set Pm : ℚ⟦X⟧[X] := P.map (algebraMap ℚ[X] ℚ⟦X⟧) with hPm
  have hP : Pm.eval f = 0 := by rw [hPm, eval_map, ← aeval_def]; exact hPa
  have hD : Pm.derivative.eval f ≠ 0 := by
    rw [hPm, derivative_map, eval_map, ← aeval_def]; exact hDa
  set D := Pm.derivative.eval f
  set m := D.order.toNat
  set u0 := coeff m D
  have hu0 : u0 ≠ 0 := coeff_order hD
  set s0 : Finset ℚ := P.support.biUnion fun i => (P.coeff i).support.image (P.coeff i).coeff with hs0
  set s : Finset ℚ := insert 0 (insert u0⁻¹ (s0 ∪ (Finset.range (m + 1)).image (coeff · f))) with hs
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun q _ => misses q)]
    with p hp
  intro hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨R,hR,_⟩ := good_prime hprime
  have hRmem : ∀ q ∈ s, q ∈ R := fun q hq => (hR _).mpr (hp q hq)
  let serR : Subring ℚ⟦X⟧ := (PowerSeries.map R.subtype).range
  have mser {p : ℚ⟦X⟧} : p ∈ serR ↔ ∀ n, coeff n p ∈ R :=
    ⟨by rintro ⟨q, rfl⟩ n; simp, fun h => ⟨p.toSubring R h, p.map_toSubring R h⟩⟩
  have hPcoef (i : ℕ) : Pm.coeff i ∈ serR := mser.2 fun n => by
    rw [hPm, Polynomial.coeff_map]
    change coeff n (P.coeff i : ℚ⟦X⟧) ∈ R
    rw [Polynomial.coeff_coe]
    by_cases h : (P.coeff i).coeff n = 0
    · simp [h]
    · apply hRmem
      simp only [hs, hs0, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, mem_support_iff]
      exact Or.inr (Or.inr (Or.inl ⟨i, fun hi => h (by rw [hi]; rfl), n, h, rfl⟩))
  suffices h : ∀ k, coeff k f ∈ R from fun k => (hR _).mp (h k)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ m
    · exact hRmem _ (by
        simp only [hs, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))
    · push Not at hk
      set g : ℚ⟦X⟧ := ((trunc k f : ℚ[X]) : ℚ⟦X⟧) with hg
      have hcg i : coeff i g = if i < k then coeff i f else 0 := by
        rw [hg, Polynomial.coeff_coe, coeff_trunc]
      have hy : (X : ℚ⟦X⟧) ^ k ∣ f - g := X_pow_dvd_iff.2 fun i hi => by
        rw [map_sub, hcg, if_pos hi, sub_self]
      obtain ⟨y', hy'⟩ := hy
      have hy0 : coeff 0 y' = coeff k f := by
        have := congrArg (PowerSeries.coeff k) hy'
        rw [map_sub, hcg, if_neg (lt_irrefl k), sub_zero, PowerSeries.coeff_X_pow_mul'] at this
        simpa using this.symm
      obtain ⟨K, hK⟩ := binomExpansion Pm g (f - g)
      rw [add_sub_cancel, hP] at hK
      have hDc : ∀ i < k, coeff i (Pm.derivative.eval g) = coeff i D :=
        fun i hi => by
          have := X_pow_dvd_iff.mp
            (dvd_trans ⟨y', hy'⟩ (sub_dvd_eval_sub f g Pm.derivative)) i hi
          rw [map_sub, sub_eq_zero] at this; exact this.symm
      have h2 := congrArg (PowerSeries.coeff (k + m)) hK
      rw [map_zero, map_add, map_add] at h2
      have e1 : coeff (k + m) (Pm.derivative.eval g * (f - g)) = u0 * coeff k f := by
        obtain ⟨z, hz⟩ : (X : ℚ⟦X⟧)^m ∣ Pm.derivative.eval g :=
          X_pow_dvd_iff.2 fun i hi => (hDc i (hi.trans hk)).trans (coeff_of_lt_order_toNat i hi)
        have hz0 : coeff 0 z = u0 := by simpa [hz, PowerSeries.coeff_X_pow_mul'] using hDc m hk
        rw [hy', hz, mul_mul_mul_comm, ← pow_add, add_comm m k, PowerSeries.coeff_X_pow_mul',
          if_pos (by omega), Nat.sub_self]
        simpa [coeff_zero_eq_constantCoeff] using congrArg₂ (· * ·) hz0 hy0
      have e2 : coeff (k + m) (K * (f - g) ^ 2) = 0 :=
        X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (by
          rw [hy', mul_pow, ← pow_mul, mul_comm k 2]; exact dvd_mul_right _ _) _) _ (by omega)
      rw [e1, e2] at h2
      have hgR : g ∈ serR := mser.2 fun n => by rw [hcg]; split_ifs with h; exact ih n h; exact R.zero_mem
      have hmem : coeff (k + m) (Pm.eval g) ∈ R := mser.1 (by
        rw [eval_eq_sum_range]
        exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hPcoef i) (Subring.pow_mem _ hgR i)) (k + m)
      have hkf : coeff k f = -u0⁻¹ * coeff (k + m) (Pm.eval g) := by
        field_simp; linarith
      rw [hkf]; exact R.mul_mem (R.neg_mem (hRmem _ (by simp [hs]))) hmem

theorem degree_specializes (f : PowerSeries ℚ) (d : ℕ) (h : AlgDegLE ℚ f d) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      (∀ n, ¬p ∣ (PowerSeries.coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((finite_den f ((alg_iff f).mp ⟨d,h⟩)).and (preserves h))
  exact ⟨N,fun p hp hn => ⟨(hN p hn.le).1 hp,(hN p hn.le).2 hp ((hN p hn.le).1 hp)⟩⟩

end

end DiagonalBounds
