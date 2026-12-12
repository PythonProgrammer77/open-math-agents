import Progression
import Powers
namespace SmoothGap

/-- For an arbitrary exponent h and thresholds H,N, there is a prime p>N for
which every smooth prime-predecessor representation uses q>H and a positive
3-exponent outside the entire class h mod 118800. -/
theorem avoid (h H N : ℕ) : ∃ p > N, p.Prime ∧ 3 ≤ p ∧
    ∀ q a b : ℕ, q.Prime → p=q+2^a*3^b →
      H < q ∧ 0 < b ∧ b % 118800 ≠ h % 118800 := by
  let J := pureMod / 3
  let M := J*mixedMod
  let K := max H bound
  let e := K+2
  let F := 6^e
  have Fpos : 0 < F := by dsimp [F]; positivity
  have eu : 0 < e := by dsimp [e]; omega
  have cop : J.Coprime mixedMod := by decide
  let x := Nat.chineseRemainder cop pureResidue (mixedResidue*3^h)
  have cx : x.val.Coprime M := Nat.coprime_mul_iff_right.mpr
    ⟨co_transfer x.property.1 (by decide),co_transfer x.property.2
      (Nat.coprime_mul_iff_left.mpr ⟨by decide,Nat.Coprime.pow_left h (by decide)⟩)⟩
  have cm : M.Coprime F := Nat.Coprime.pow_right e (by decide)
  have cf : (F-1).Coprime F := ((Nat.coprime_self_sub_right Fpos).2 (by simp)).symm
  have Mp : 0 < M := by decide
  obtain ⟨p,gt,hp,p0,pf⟩ := prime_pair (u:=M) (v:=F) (by positivity) cm cx cf (max N (F + K + 3))
  have nlt : N < p := lt_of_le_of_lt (le_max_left _ _) gt
  have big : F+K+3 < p := lt_of_le_of_lt (le_max_right _ _) gt
  have minus : F-1+1=F := by omega
  have df : F ∣ p+1 := Nat.modEq_zero_iff_dvd.mp (by
    have z := pf.add_right 1
    rw [minus] at z
    exact z.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl F)))
  have d3 : 3 ∣ F := by
    have dv : 6^1 ∣ 6^e := pow_dvd_pow 6 eu
    exact dvd_trans (by decide : 3 ∣ 6^1) dv
  have three : p ≡ pureResidue [MOD 3] := by
    change p%3=pureResidue%3
    have hz := Nat.mod_eq_zero_of_dvd (d3.trans df)
    have : pureResidue%3=2 := by decide
    omega
  have pJ : p ≡ pureResidue [MOD J] := (p0.of_dvd (dvd_mul_right _ _)).trans x.property.1
  have pp : p ≡ pureResidue [MOD pureMod] := by
    have z := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 J)).mp ⟨three,pJ⟩
    have v : 3*J = pureMod := by decide
    rwa [v] at z
  have pm : p ≡ mixedResidue*3^h [MOD mixedMod] :=
    (p0.of_dvd (dvd_mul_left _ _)).trans x.property.2
  have pK : 3 ≤ p := by omega
  refine ⟨p,nlt,hp,pK,?_⟩
  intro q a b hq eq
  have size2 : K+1 < 2^e := lt_trans (by dsimp [e]; omega : K+1 < e) Nat.lt_two_pow_self
  have size3 : K+1 < 3^e := lt_of_lt_of_le size2 (Nat.pow_le_pow_left (by decide) _)
  have high : K < q := by
    by_contra! sm
    exact large_plus size2 size3 df (by omega) sm eq
  have highH := lt_of_le_of_lt (le_max_left H bound) high
  have highB := lt_of_le_of_lt (le_max_right H bound) high
  refine ⟨highH,?_,?_⟩
  · by_contra! bz
    have b0 : b=0 := by omega
    have eq0 : p=q+2^a := by simpa [b0] using eq
    exact highB.not_ge (small_of_witness hq eq0 pp (witnessb a))
  · intro same
    have per := three_period
    have low := reducePow per b
    rw [same] at low
    have back := (reducePow per h).trans low.symm
    obtain ⟨m,gt1,ml,d,src⟩ := witnessa a
    have w : ∃ m, 1 < m ∧ m ≤ bound ∧ m ∣ mixedMod ∧
        mixedResidue*3^h ≡ 2^a*3^b [MOD m] :=
      ⟨m,gt1,ml,d,src.mul (back.of_dvd d)⟩
    exact highB.not_ge (small_of_witness hq eq pm w)

#print axioms avoid
end SmoothGap
