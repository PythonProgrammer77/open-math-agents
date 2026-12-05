import OMAStatements.S_oeis_a389354
import Mathlib

/-!
# A389354, normalized Markoff pairs and the principal quadratic form

Credit: @PythonProgrammer77. The descent follows the argument in the
project's reduction for wp-uniqueness-conjecture-for-markov-numbers.
The sharp congruence for even Markoff numbers is Ying Zhang's Theorem 1,
https://arxiv.org/abs/math/0612620. Here the finite residue calculation
and the Vieta descent certify it together with pairwise coprimality.
-/

namespace OMA.R_oeis_a389354_R1

open OMA.S_oeis_a389354

/-- Positive, strictly ordered smaller entries for the prescribed maximum. -/
private abbrev SmallerPair (m : ℕ) (u : ℤ × ℤ) : Prop :=
  0 < u.1 ∧ u.1 < u.2 ∧ u.2 < (m : ℤ) ∧
  u.1^2 + u.2^2 + (m : ℤ)^2 = 3*u.1*u.2*m

private abbrev Tri (x y z : ℕ) := x^2 + y^2 + z^2 = 3*x*y*z

private def residue (x : ZMod 32) : Prop := x.val % 4 = 1 ∨ x.val = 2
private instance (t : ZMod 32) : Decidable (residue t) := by unfold residue; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem residue_mutation : ∀ x y z : ZMod 32,
    residue x → residue y → residue z →
    x^2+y^2+z^2 = 3*x*y*z → residue (3*x*y-z) := by
  decide +kernel

private def Good (x : ℕ) : Prop := residue x ∧ x % 3 ≠ 0

private structure Facts (x y z : ℕ) : Prop where
  gx : Good x
  gy : Good y
  gz : Good z
  xy : x.Coprime y
  yz : y.Coprime z
  xz : x.Coprime z

private theorem coprime_step {x w z : ℕ} (hc : x.Coprime w) (hd : x ∣ z+w) : x.Coprime z := by
  have hg : x.gcd z ∣ z+w := (Nat.gcd_dvd_left x z).trans hd
  have hw : x.gcd z ∣ w := (Nat.dvd_add_right (Nat.gcd_dvd_right x z)).mp hg
  have h := Nat.dvd_gcd (Nat.gcd_dvd_left x z) hw
  rw [hc.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one h

private theorem liftFacts {x y w z : ℕ} (h : Facts x y w)
    (hw : Tri x y w) (hs : z+w = 3*x*y) : Facts x y z := by
  have hm : (x : ZMod 32)^2 + (y : ZMod 32)^2 + (w : ZMod 32)^2 = 3*x*y*w := by
    unfold Tri at hw
    simpa using congrArg (fun n : ℕ => (n : ZMod 32)) hw
  have hz : (z : ZMod 32) + (w : ZMod 32) = 3*x*y := by
    simpa using congrArg (fun n : ℕ => (n : ZMod 32)) hs
  have hr : residue (z : ZMod 32) := by
    rw [eq_sub_of_add_eq hz]
    exact residue_mutation _ _ _ h.gx.1 h.gy.1 h.gz.1 hm
  have hz3 : (z+w)%3 = 0 := by rw [hs]; simp [Nat.mul_mod]
  have hw3 := h.gz.2
  exact ⟨h.gx, h.gy, ⟨hr, by omega⟩, h.xy,
    coprime_step h.yz (by rw [hs]; exact dvd_mul_left _ _),
    coprime_step h.xz (by rw [hs]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩

private theorem swap12 {x y z : ℕ} (h : Facts x y z) : Facts y x z :=
  ⟨h.gy,h.gx,h.gz,h.xy.symm,h.xz,h.yz⟩

private theorem swap23 {x y z : ℕ} (h : Facts x y z) : Facts x z y :=
  ⟨h.gx,h.gz,h.gy,h.xz,h.yz.symm,h.xy⟩

set_option maxHeartbeats 750000 in
private theorem allFacts (x y z : ℕ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : Tri x y z) :
    Facts x y z := by
  generalize hs : x+y+z = s
  induction s using Nat.strong_induction_on generalizing x y z with
  | h s ih =>
    have sorted (a b c : ℕ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
        (ht : Tri a b c) (hsum : a+b+c=s) : Facts a b c := by
      unfold Tri at ht
      by_cases hsmall : c ≤ 2
      · have hc : c=1 ∨ c=2 := by omega
        rcases hc with rfl|rfl
        · obtain ⟨rfl,rfl⟩ : a=1 ∧ b=1 := by omega
          constructor <;> norm_num [Good, residue, ZMod.val_natCast, Nat.Coprime] <;> decide
        · obtain ⟨rfl,rfl⟩ : a=1 ∧ b=1 := by
            interval_cases b <;> interval_cases a <;> (try omega) <;> norm_num at ht ⊢
          constructor <;> norm_num [Good, residue, ZMod.val_natCast, Nat.Coprime] <;> decide
      have hlt : b < c := by
        by_contra! e
        have e' : b=c := by omega
        subst b
        by_cases h₁ : a=1
        · subst a; nlinarith
        · have h₂ : 2≤a := by omega
          have hsq : a^2 ≤ c^2 := Nat.pow_le_pow_left hab 2
          nlinarith [Nat.mul_le_mul_right (c*c) h₂]
      have hsq : a^2+b^2<c^2 := by
        by_cases h₁ : a=1
        · subst a
          have hb : b ≤ c-1 := by omega
          have hm := Nat.pow_le_pow_left hb 2
          have hc : c = (c-1)+1 := by omega
          nlinarith
        · have h₂ : 2≤a := by omega
          have h₃ := Nat.mul_le_mul_right (b*c) h₂
          have h₄ := Nat.pow_le_pow_left hab 2
          nlinarith [Nat.mul_lt_mul_of_pos_left hlt (show 0<b by omega)]
      have hbound : c < 3*a*b := by nlinarith
      let w := 3*a*b-c
      have hwpos : 0<w := by dsimp [w]; omega
      have hsum' : c+w=3*a*b := by dsimp [w]; omega
      have hcw : c*w=a^2+b^2 := by nlinarith only [ht, congrArg (fun t : ℕ => c*t) hsum']
      have hwlt : w<c := by
        by_contra! hn
        nlinarith only [Nat.mul_le_mul_left c hn, hcw, hsq]
      have hwtri : Tri a b w := by
        unfold Tri
        nlinarith only [hcw, congrArg (fun t : ℕ => t*w) hsum']
      exact liftFacts (ih (a+b+w) (by omega) a b w ha (by omega) hwpos hwtri rfl) hwtri hsum'
    rcases le_total x y with hxy|hyx
    · rcases le_total y z with hyz|hzy
      · exact sorted x y z hx hxy hyz h hs
      · rcases le_total x z with hxz|hzx
        · exact swap23 (sorted x z y hx hxz hzy (by unfold Tri at *; linarith) (by omega))
        · exact swap23 (swap12 (sorted z x y hz hzx hxy (by unfold Tri at *; linarith) (by omega)))
    · rcases le_total x z with hxz|hzx
      · exact swap12 (sorted y x z hy hyx hxz (by unfold Tri at *; linarith) (by omega))
      · rcases le_total y z with hyz|hzy
        · exact swap12 (swap23 (sorted y z x hy hyz hzx (by unfold Tri at *; linarith) (by omega)))
        · exact swap12 (swap23 (swap12 (sorted z y x hz hzy hyx (by unfold Tri at *; linarith) (by omega))))

/-- Both exceptional primes in the normalization of the sequence are controlled. -/
theorem markoff_residues {m : ℕ} (hm : IsMarkoffNumber m) :
    (m % 4 = 1 ∨ m % 32 = 2) ∧ m % 3 ≠ 0 := by
  obtain ⟨x,y,hx,hy,hxm,_,he⟩ := hm
  obtain ⟨hr,h₃⟩ := (allFacts x y m hx hy (by omega) he).gz
  change (m : ZMod 32).val % 4 = 1 ∨ (m : ZMod 32).val = 2 at hr
  rw [ZMod.val_natCast] at hr
  exact ⟨by omega, h₃⟩

private lemma square96 : ∀ z : ZMod 96, z.val % 16 = 1 → z.val % 3 ≠ 0 → z^2=1 := by
  decide +kernel

/-- For every even Markoff number 2h, (h²−1)/96 is integral and the
resulting value gives the discriminant in the normalization of A389354. -/
theorem scaled_discriminant {m : ℕ} (hm : IsMarkoffNumber m) (he : Even m) :
    ∃ a : ℤ, ((m/2 : ℕ) : ℤ)^2-1 = 96*a ∧ 9*(m : ℤ)^2-4 = 32*(1+108*a) := by
  obtain ⟨hr,h₃⟩ := markoff_residues hm
  obtain ⟨h,hh⟩ := he
  have h₁₆ : h % 16 = 1 := by omega
  have h₃' : h % 3 ≠ 0 := by omega
  have hs := square96 (h : ZMod 96) (by rw [ZMod.val_natCast]; omega)
    (by rw [ZMod.val_natCast]; omega)
  have hd : (96 : ℤ) ∣ (h : ℤ)^2-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hs]
    ring
  obtain ⟨a, ha⟩ := hd
  have hc : (m : ℤ) = (h : ℤ)+h := by exact_mod_cast hh
  refine ⟨a, by simpa [show m/2=h by omega] using ha, ?_⟩
  rw [hc]
  nlinarith

private theorem formIdentity (m : ℕ) (X Y : ℤ) :
    Fp m X Y = Y^2 + (Y-X)^2 - 3*(m : ℤ)*Y*(Y-X) := by
  unfold Fp b
  ring

private theorem ordered_pair {m : ℕ} (hm : IsMarkoffNumber m) (hm5 : 5≤ m) :
    ∃ u v : ℕ, u.Coprime v ∧ SmallerPair m ((u:ℤ),(v:ℤ)) := by
  obtain ⟨x,y,hx,hy,hxm,hym,heq⟩ := hm
  have sorted (u v : ℕ) (hu : 0<u) (huv : u≤v) (hvm : v≤ m) (h : Tri u v m) :
      ∃ u v : ℕ, u.Coprime v ∧ SmallerPair m ((u:ℤ),(v:ℤ)) := by
    have facts := allFacts u v m hu (by omega) (by omega) h
    have hu' : u < v := by
      by_contra! hu'
      have he : u=v := by omega
      have hcop := facts.xy.gcd_eq_one
      rw [he, Nat.gcd_self] at hcop
      unfold Tri at h
      rw [he,hcop] at h
      nlinarith
    have hv' : v < m := by
      by_contra! hv'
      have he : v=m := by omega
      have hcop := facts.yz.gcd_eq_one
      rw [he, Nat.gcd_self] at hcop
      omega
    refine ⟨u,v,facts.xy,?_,?_,?_,?_⟩ <;> dsimp only
    · exact_mod_cast hu
    · exact_mod_cast hu'
    · exact_mod_cast hv'
    · unfold Tri at h; exact_mod_cast h
  rcases le_total x y with h|h
  · exact sorted x y hx h hym heq
  · exact sorted y x hy h hxm (by unfold Tri; linarith)

/-- Uniqueness for the even residue class found by Zhang. -/
def H1 : Prop := ∀ m : ℕ, m % 32 = 2 → m % 3 ≠ 0 →
  ∀ u v : ℤ × ℤ,
    (0 < u.1 ∧ u.1 < u.2 ∧ u.2 < (m : ℤ) ∧ u.1^2 + u.2^2 + (m : ℤ)^2 = 3*u.1*u.2*m) →
    (0 < v.1 ∧ v.1 < v.2 ∧ v.2 < (m : ℤ) ∧ v.1^2 + v.2^2 + (m : ℤ)^2 = 3*v.1*v.2*m) →
    u = v

/-- Uniqueness for the odd Markoff numbers. -/
def H2 : Prop := ∀ m : ℕ, m % 4 = 1 → m % 3 ≠ 0 →
  ∀ u v : ℤ × ℤ,
    (0 < u.1 ∧ u.1 < u.2 ∧ u.2 < (m : ℤ) ∧ u.1^2 + u.2^2 + (m : ℤ)^2 = 3*u.1*u.2*m) →
    (0 < v.1 ∧ v.1 < v.2 ∧ v.2 < (m : ℤ) ∧ v.1^2 + v.2^2 + (m : ℤ)^2 = 3*v.1*v.2*m) →
    u = v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389354.main := by
  intro evenCase oddCase m hm h5
  obtain ⟨u,v,hcop,hu,huv,hvm,htri⟩ := ordered_pair hm h5
  change (0:ℤ)<u at hu
  change (u:ℤ)<v at huv
  change (v:ℤ)< m at hvm
  change (u:ℤ)^2+(v:ℤ)^2+(m:ℤ)^2 = 3*(u:ℤ)*v*m at htri
  have hg : Int.gcd ((u:ℤ)-v) u = 1 := by
    have hle : u ≤ v := by exact_mod_cast huv.le
    rw [show (u:ℤ)-v = -((v-u:ℕ):ℤ) by omega]
    simpa [Int.gcd] using ((Nat.coprime_sub_self_left hle).mpr hcop.symm).gcd_eq_one
  refine ⟨((u:ℤ)-v,u), ⟨hg, ?_, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
  · rw [formIdentity]
    simp
    nlinarith
  · rintro ⟨X,Y⟩ ⟨_, hF,hX,hY,hYx⟩
    change Fp m X Y = -(m:ℤ)^2 at hF
    change X<0 at hX
    change 1≤Y at hY
    change Y-X<(m:ℤ) at hYx
    rw [formIdentity] at hF
    have hp : SmallerPair m (Y,Y-X) := ⟨by omega,by omega,hYx,by dsimp; nlinarith⟩
    have hq : SmallerPair m ((u:ℤ),(v:ℤ)) := ⟨hu,huv,hvm,htri⟩
    obtain ⟨hr,h₃⟩ := markoff_residues hm
    have he : (Y,Y-X) = ((u:ℤ),(v:ℤ)) := by
      rcases hr with ho|he
      · exact oddCase m ho h₃ _ _ hp hq
      · exact evenCase m he h₃ _ _ hp hq
    have ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply Prod.ext <;> dsimp <;> omega

end OMA.R_oeis_a389354_R1
