import Orbit
namespace SquareSisyphus

/-- If two runs have the same successive halving depths, an ordered pair of
starting values becomes strictly ordered after the first pair of additions. -/
lemma word_strict {k l d : ℕ} (hk : 0<k) (hkl : k<l) (hd : 0<d)
    (hstart : valley k ≤ valley l)
    (same : ∀ i<d, depth (k+i)=depth (l+i)) :
    valley (k+d)<valley (l+d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have K := valley_eq hk
    have L := valley_eq (by omega : 0<l)
    have w : depth k = depth l := by simpa using same 0 (by decide)
    rw [w] at K
    have lt := Nat.add_lt_add_of_le_of_lt hstart (inc_strict hkl)
    rw [←K,←L] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  | succ d hd ih =>
    have order := ih (fun i hi => same i (by omega))
    have K := valley_eq (by omega : 0<k+d)
    have L := valley_eq (by omega : 0<l+d)
    rw [same d (by omega)] at K
    have lt := Nat.add_lt_add_of_lt_of_le order (inc_strict (show k+d<l+d by omega)).le
    rw [←K,←L] at lt
    exact Nat.lt_of_mul_lt_mul_left lt

lemma word_identifies_start {k l d : ℕ} (hk : 0<k) (hl : 0<l) (hd : 0<d)
    (a : valley k=valley l) (b : valley (k+d)=valley (l+d))
    (w : ∀ i<d, depth (k+i)=depth (l+i)) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (b.not_lt (word_strict hk h hd a.le w))
  · exact h
  · exact False.elim (b.symm.not_lt (word_strict hl h hd a.symm.le (fun i hi => (w i hi).symm)))

/-- On the first 2^L compressed steps every halving depth is below 2L+6. -/
lemma depth_bound {k L : ℕ} (hk : 0<k) (h : k≤2^L) : depth k < 2*L+6 := by
  let x := 2^L
  have pos : 0<x := by dsimp [x];positivity
  have ix : inc k ≤ inc x := by rcases lt_or_eq_of_le h with z|z;exact (inc_strict z).le;rw [z]
  have sum : valley k+inc k < 64*x^2 := by
    have band := (valley_band hk).2.2
    have i : inc x ≤ 13*x^2 := by unfold inc;nlinarith [Nat.mul_le_mul (show 1≤x by omega) (le_refl x)]
    omega
  have val := valley_eq hk
  have vp := (valley_band (show 0<k+1 by omega)).1
  have lower : 2^depth k ≤ valley k+inc k := by
    rw [←val];simpa using Nat.mul_le_mul_left (2^depth k) vp
  have eq : (2:ℕ)^(2*L+6) = 64*x^2 := by
    rw [pow_add, Nat.mul_comm 2 L,pow_mul];unfold x;ring
  by_contra! bad
  have wrong := Nat.pow_le_pow_right (by decide : 1≤2) bad
  rw [eq] at wrong;omega

#print axioms word_identifies_start
#print axioms depth_bound
end SquareSisyphus
