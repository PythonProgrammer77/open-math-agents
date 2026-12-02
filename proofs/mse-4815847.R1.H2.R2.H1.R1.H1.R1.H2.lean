import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
An even Pascal triangle of height greater than 300 has no balanced interior-entry cut
with score a*r+b*k and 1 < a/b < 5/4. The previous reductions give the original
coordinate convention and slope subproblem. The first two crossings of a staircase
determine its critical transition height except for two early cases, resolved by the third.
All natural-number checks are evaluated by the Lean kernel.
Source: https://math.stackexchange.com/questions/4815847
Upstream order and reduction: @dotneet and earlier contributors. Proof: @PythonProgrammer77.
The binomial identities and polynomial bounds below reuse the proof by the same author
of the diagonal-prefix sibling in PR #182936.
-/

open Finset

namespace PascalDiagonal

def pref (r k : ℕ) : ℤ := ∑ i ∈ range (k+1), (r.choose i : ℤ)

theorem pref_succ (r k : ℕ) : pref r (k+1)=pref r k+r.choose (k+1) := by
  simp only [pref,sum_range_succ]

theorem pascal_cumulative (r k : ℕ) :
    pref (r+1) (k+1)=pref r (k+1)+pref r k := by
  induction k with
  | zero => simp [pref,sum_range_succ,Nat.choose_succ_succ];omega
  | succ k ih =>
    rw [pref_succ (r+1),ih,pref_succ r (k+1),pref_succ r k,Nat.choose_succ_succ]
    push_cast;ring

theorem diagonal_step (r k : ℕ) :
    pref (r+1) (k+1)=2*pref r (k+2)-2*r.choose (k+2)-r.choose (k+1) := by
  rw [pascal_cumulative,pref_succ r (k+1),pref_succ r k];ring

theorem telescope (h N : ℕ) (hh : N+2≤h) :
    ∑ r∈range (N+1),pref r (h-r) =
       2*pref N (h-N)-pref 0 h +
       ∑ r∈range N,(2*(r.choose (h-r):ℤ)+r.choose (h-r-1)) := by
  induction N with
  | zero => simp;ring
  | succ N ih =>
    rw [sum_range_succ,ih (by omega),sum_range_succ]
    have hs := diagonal_step N (h-N-2)
    have e₁ : h-N-2+1=h-(N+1) := by omega
    have e₂ : h-N-2+2=h-N := by omega
    have e₃ : h-(N+1)=h-N-1 := by omega
    rw [e₁,e₂] at hs
    simp only [e₃] at hs ⊢
    linarith

theorem central_split (m : ℕ) :
    2*(∑ i ∈ range m, ((2*m).choose i:ℤ))+(2*m).choose m=2^(2*m) := by
  have hsum : (∑ i∈range (2*m+1), ((2*m).choose i:ℤ))=2^(2*m) := by
    exact_mod_cast Nat.sum_range_choose (2*m)
  have hd : 2*m+1 = (m+1)+m := by omega
  rw [hd,sum_range_add,sum_range_succ] at hsum
  have hrev : (∑ i∈range m, ((2*m).choose (m+1+i):ℤ))=∑ i∈range m, ((2*m).choose i:ℤ) := by
    rw [← Finset.sum_range_reflect (fun i => ((2*m).choose i:ℤ)) m]
    apply sum_congr rfl;intro i hi
    have lt := mem_range.mp hi
    rw [← Nat.choose_symm (show m+1+i≤2*m by omega)]
    congr 2;omega
  rw [hrev] at hsum
  linarith

theorem central_prefix (m : ℕ) (hm : 2 ≤ m) :
    2*pref (2*m) (m-2)=2^(2*m)-(2*m).choose m-2*(2*m).choose (m-1) := by
  have e := central_split m
  obtain ⟨k,rfl⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
  simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_right] at *
  rw [sum_range_succ] at e
  change 2*pref _ k = _
  unfold pref
  simp only [show k+2-1=k+1 by omega]
  linarith

end PascalDiagonal

open Finset

namespace PascalDiagonal

def central (m : ℕ) : ℕ := (2*m).choose m

def q (m c j : ℕ) : ℚ :=
  ((2*m-j).choose (m+j-c) : ℚ)/central m

def ratio (m c j : ℕ) : ℚ :=
  ((m+c-2*j:ℕ):ℚ)/(2*m-j:ℕ) * ((m+c-(2*j+1):ℕ):ℚ)/(m+j+1-c:ℕ)

theorem central_pos (m : ℕ) : 0 < central m := Nat.choose_pos (by omega)

theorem diagonal_binomial (r k : ℕ) :
    r.choose (k+1)*(k+1)*(r+1)=(r+1).choose k*(r+1-k)*(r-k) := by
  rw [Nat.choose_succ_right_eq,← Nat.choose_mul_succ_eq];ring

theorem q_step (m c j : ℕ) (hc : c ≤ m) (hm : 0 < m) :
    q m c (j+1) = q m c j * ratio m c j := by
  by_cases h : j<2*m
  · let r := 2*m-j-1
    let k := m+j-c
    have ht : r+1=2*m-j := by dsimp [r];omega
    have hu : 2*m-(j+1)=r := by dsimp [r];omega
    have hv : m+(j+1)-c=k+1 := by dsimp [k];omega
    have hw : m+j+1-c=k+1 := by dsimp [k];omega
    have h1 : r+1-k=m+c-2*j := by dsimp [r,k];omega
    have h2 : r-k=m+c-(2*j+1) := by dsimp [r,k];omega
    have eq := diagonal_binomial r k
    rw [h1,h2] at eq
    have eq' := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at eq'
    have hn : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
    unfold q ratio
    rw [hu,hv,← ht,hw]
    change _ = ((r+1).choose k:ℚ)/_ * _
    push_cast
    field_simp
    linear_combination eq'
  · have he : 2*m-j=0 := by omega
    have hi : 2*m-(j+1)=0 := by omega
    have hv : 0 < m+j-c := by omega
    have hw : 0 < m+(j+1)-c := by omega
    simp [q,he,hi,Nat.choose_eq_zero_of_lt hv,Nat.choose_eq_zero_of_lt hw]

def starts (m c : ℕ) : ℚ :=
  ∏ i ∈ range c,((m-i:ℕ):ℚ)/(m+i+1:ℕ)

theorem q_start (m c : ℕ) (hc : c ≤ m) : q m c 0=starts m c := by
  induction c with
  | zero => simp [q,starts,central,(Nat.choose_ne_zero (by omega : m ≤ 2*m))]
  | succ c ih =>
    rw [starts,prod_range_succ]
    change _=starts m c*_
    rw [← ih (by omega)]
    unfold q
    simp only [Nat.sub_zero,Nat.add_zero]
    let k := m-c-1
    have h1 : k+1=m-c := by dsimp [k];omega
    have h2 : 2*m-k=m+c+1 := by dsimp [k];omega
    have h3 : m-(c+1)=k := by dsimp [k];omega
    have eq := Nat.choose_succ_right_eq (2*m) k
    rw [h1,h2] at eq
    have eq' := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at eq'
    have hn : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
    rw [h3]
    push_cast
    field_simp
    linear_combination -eq'

end PascalDiagonal

open Finset
namespace PascalDiagonal

theorem q_nonneg (m c j : ℕ) : 0 ≤ q m c j := by unfold q; positivity
theorem ratio_nonneg (m c j : ℕ) : 0 ≤ ratio m c j := by unfold ratio; positivity

theorem ratio_inside (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) (hj : 2*j+1 ≤ m+c) :
    ratio m c j = ((m:ℚ)+c-2*j)/(2*m-j) * (((m:ℚ)+c-2*j-1)/(m+j+1-c)) := by
  have h₁ : 2*j ≤ m+c := by omega
  have h₂ : j ≤ 2*m := by omega
  have h₃ : c ≤ m+j+1 := by omega
  simp only [ratio,Nat.cast_sub h₁,Nat.cast_sub hj,Nat.cast_sub h₂,Nat.cast_sub h₃,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem ratio_outside (m c j : ℕ) (hj : m+c ≤ 2*j+1) : ratio m c j = 0 := by
  simp [ratio,Nat.sub_eq_zero_of_le hj]

theorem ratio_half (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ 3) (hj : 3 ≤ j) :
    ratio m c j ≤ 1/2 := by
  by_cases h : m+c ≤ 2*j+1
  · rw [ratio_outside _ _ _ h];norm_num
  rw [ratio_inside m c j hm (by omega) (by omega)]
  have h₁ : (0:ℚ) < 2*m-j := by apply sub_pos.mpr;exact_mod_cast (show j < 2*m by omega)
  have h₂ : (0:ℚ) < m+j+1-c := by apply sub_pos.mpr;exact_mod_cast (show c < m+j+1 by omega)
  have x : ((m:ℚ)+c-2*j)/(2*m-j) ≤ 1/2 := by
    apply (div_le_iff₀ h₁).mpr
    have : (2:ℚ)*c ≤ 3*j := by exact_mod_cast (show 2*c ≤ 3*j by omega)
    linarith
  have y : (((m:ℚ)+c-2*j-1)/(m+j+1-c)) ≤ 1 := by
    apply (div_le_iff₀ h₂).mpr
    have : (2:ℚ)*c ≤ 3*j+2 := by exact_mod_cast (show 2*c ≤ 3*j+2 by omega)
    linarith
  have yy : 0 ≤ ((m:ℚ)+c-2*j-1)/(m+j+1-c) := by
    apply div_nonneg _ h₂.le
    have : (2:ℚ)*j+1 ≤ m+c := by exact_mod_cast (show 2*j+1 ≤ m+c by omega)
    linarith
  simpa using mul_le_mul x y yy (by norm_num : (0:ℚ) ≤ 1/2)

theorem ratio_mono_step (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) (hj : 2*c ≤ 3*j) :
    ratio m c j ≤ ratio (m+1) c j := by
  by_cases h : m+c ≤ 2*j+1
  · rw [ratio_outside _ _ _ h];apply ratio_nonneg
  rw [ratio_inside m c j hm hc (by omega),ratio_inside (m+1) c j (by omega) (by omega) (by omega)]
  push_cast
  have h₁ : (0:ℚ) < 2*m-j := by
    apply sub_pos.mpr;exact_mod_cast (show j < 2*m by omega)
  have h₂ : (0:ℚ) < m+j+1-c := by
    apply sub_pos.mpr;exact_mod_cast (show c < m+j+1 by omega)
  have hh : (2:ℚ)*c ≤ 3*j := by exact_mod_cast hj
  have hx : (2:ℚ)*j+1 ≤ m+c := by exact_mod_cast (show 2*j+1 ≤ m+c by omega)
  apply mul_le_mul
  · apply (div_le_div_iff₀ h₁ (by linarith)).mpr
    nlinarith
  · apply (div_le_div_iff₀ h₂ (by linarith)).mpr
    nlinarith
  · apply div_nonneg _ h₂.le;linarith
  · apply div_nonneg  <;> linarith

end PascalDiagonal

open Finset
namespace PascalDiagonal

def tail (m c j : ℕ) : ℚ := ∑ i ∈ range (2*m+1), q m c (j+i)

def base (m : ℕ) : ℚ := 1+2*(m:ℚ)/(m+1)-2*tail m 2 1-tail m 3 1

theorem q_zero (m c j : ℕ) (hc : c ≤ m) (hj : 2*m < j) : q m c j = 0 := by
  have h : m+j-c > 0 := by omega
  simp [q,Nat.sub_eq_zero_of_le hj.le,Nat.choose_eq_zero_of_lt h]

theorem tail_zero (m c j : ℕ) (hc : c ≤ m) (hj : 2*m < j) : tail m c j = 0 := by
  apply sum_eq_zero;intro i hi;apply q_zero _ _ _ hc;omega

theorem tail_step (m c j : ℕ) (hc : c ≤ m) :
    tail m c j = q m c j + tail m c (j+1) := by
  unfold tail
  have h := sum_range_succ' (fun i => q m c (j+i)) (2*m)
  simp only [Nat.add_zero] at h
  rw [h,sum_range_succ]
  rw [q_zero m c (j+1+2*m) hc (by omega),add_zero,add_comm]
  apply congrArg (q m c j + ·)
  apply sum_congr rfl;intro i hi;congr 1;omega

theorem tail_nonneg (m c j : ℕ) : 0 ≤ tail m c j :=
  sum_nonneg (fun _ _ => q_nonneg _ _ _)

theorem tail_le_double (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ 3) (hj : 3 ≤ j) :
    tail m c j ≤ 2*q m c j := by
  have H (L a : ℕ) (ha : 3 ≤ a) : (∑ i ∈ range L,q m c (a+i)) ≤ 2*q m c a := by
    induction L generalizing a with
    | zero => simpa using (show (0:ℚ) ≤ 2*q m c a by exact mul_nonneg (by norm_num) (q_nonneg m c a))
    | succ L ih =>
      rw [sum_range_succ']
      simp only [Nat.add_zero]
      have e : (∑ i ∈ range L, q m c (a+(i+1))) = ∑ i ∈ range L,q m c ((a+1)+i) := by
        apply sum_congr rfl;intro i hi;congr 1;omega
      rw [e]
      have h := ih (a+1) (by omega)
      rw [q_step m c a (by omega) (by omega)] at h
      have h' := mul_le_mul_of_nonneg_left (ratio_half m c a hm hc ha) (q_nonneg m c a)
      linarith
  exact H _ _ hj

theorem tail_mono_in_j (m c : ℕ) (hc : c ≤ m) : Antitone (tail m c) := by
  apply antitone_nat_of_succ_le;intro j
  rw [tail_step m c j hc];linarith only [q_nonneg m c j]

theorem q_mono_from (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) (hj : 2*c ≤ 3*j)
    (hq : q m c j ≤ q (m+1) c j) (i : ℕ) :
    q m c (j+i) ≤ q (m+1) c (j+i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [← Nat.add_assoc,q_step m c (j+i) hc (by omega),q_step (m+1) c (j+i) (by omega) (by omega)]
    exact mul_le_mul ih (ratio_mono_step _ _ _ hm hc (by omega)) (ratio_nonneg _ _ _) (q_nonneg _ _ _)

theorem tail_mono_height (m c j : ℕ)
    (h : ∀ i, q m c (j+i) ≤ q (m+1) c (j+i)) : tail m c j ≤ tail (m+1) c j := by
  unfold tail
  apply le_trans (sum_le_sum (fun i _ => h i))
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro i _ _;apply q_nonneg

end PascalDiagonal

open Finset OMA.S_mse_4815847
namespace PascalDiagonal

def mass (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] : ℤ :=
  ∑ p ∈ (entries n).filter P, (p.1.choose p.2 : ℤ)

def low (u v : ℤ) (p : ℕ × ℕ) : Prop :=
  p.1+p.2 < u ∨ (p.1:ℤ)+p.2 = u ∧ (p.1:ℤ) ≤ v
instance (u v : ℤ) : DecidablePred (low u v) := fun p => by unfold low; infer_instance

def rowPref (r k : ℕ) : ℤ :=
  ∑ i ∈ (range (k+1)).filter (fun i => 1 ≤ i ∧ i+1 ≤ r), (r.choose i : ℤ)

theorem rowPref_eq (r k : ℕ) :
    rowPref r k = pref r k - 1 - (if 0 < r ∧ r ≤ k then 1 else 0) := by
  induction k with
  | zero => simp [rowPref,pref,sum_filter,show ¬(0 < r ∧ r = 0) by omega]
  | succ k ih =>
    simp only [rowPref,sum_filter,sum_range_succ] at ih ⊢
    rw [ih,pref_succ]
    by_cases hr : k+1 < r
    · simp [show 0 < r by omega,show ¬r ≤ k by omega,show ¬r ≤ k+1 by omega,
        show k+1+1 ≤ r by omega];ring
    · by_cases he : r = k+1
      · subst r;simp
      · have h : r < k+1 := by omega
        simp [Nat.choose_eq_zero_of_lt h, show ¬k+1+1 ≤ r by omega,
          show r ≤ k by omega, show r ≤ k+1 by omega]

theorem rowwise (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] (K : ℕ → ℕ)
    (h : ∀ r ≤ n, ∀ k ≤ n, P (r,k) ↔ k ≤ K r) :
    mass n P = ∑ r ∈ range (n+1),rowPref r (K r) := by
  unfold mass entries
  rw [filter_filter,sum_filter,sum_product]
  refine sum_congr rfl ?_
  intro r hr
  have hrn : r ≤ n := by simpa using hr
  rw [← sum_filter]
  unfold rowPref
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨hk,⟨hx,hy⟩,hp⟩
    exact ⟨by have := (h r hrn k (by omega)).mp hp;omega,hx,hy⟩
  · rintro ⟨hk,hx,hy⟩
    exact ⟨by omega,⟨hx,hy⟩,(h r hrn k (by omega)).mpr (by omega)⟩

def ends (n : ℕ) (K : ℕ → ℕ) : ℤ :=
  ∑ r ∈ range (n+1), if 0 < r ∧ r ≤ K r then 1 else 0

theorem ends_bounds (n : ℕ) (K : ℕ → ℕ) : 0 ≤ ends n K ∧ ends n K ≤ n+1 := by
  unfold ends
  constructor
  · apply sum_nonneg;intro r hr;split <;> norm_num
  · calc
      _ ≤ ∑ _r ∈ range (n+1),(1:ℤ) := by apply sum_le_sum;intro r hr;split <;> norm_num
      _ = _ := by simp

def boundRow (h : ℕ) (v : ℤ) (r : ℕ) := h-r + (if (r:ℤ) ≤ v then 1 else 0)

theorem diag_mass (n h : ℕ) (v : ℤ) (hh : n ≤ h) :
    mass n (low ((h:ℤ)+1) v) =
      (∑ r ∈ range (n+1),pref r (h-r)) +
      (∑ r ∈ range (n+1),if (r:ℤ) ≤ v then (r.choose (h-r+1):ℤ) else 0) -
        (n+1) - ends n (boundRow h v) := by
  rw [rowwise n _ (boundRow h v)]
  · unfold ends
    have hrow (r : ℕ) : rowPref r (boundRow h v r) =
        (pref r (h-r) + (if (r:ℤ) ≤ v then (r.choose (h-r+1):ℤ) else 0)) -
          1 - (if 0 < r ∧ r ≤ boundRow h v r then 1 else 0) := by
      rw [rowPref_eq]
      congr 2
      by_cases hv : (r:ℤ) ≤ v <;> simp [boundRow,hv,pref_succ]
    simp only [hrow,sum_sub_distrib,sum_add_distrib]
    simp
  · intro r hr k hk
    simp only [low,boundRow]
    split <;> omega

end PascalDiagonal

open Finset OMA.S_mse_4815847
namespace PascalDiagonal

theorem filter_tail (m c J : ℕ) (hc : c ≤ m) :
    (∑ i ∈ range (2*m+1), if J ≤ i then q m c i else 0) = tail m c J := by
  have h (L : ℕ) : (∑ i ∈ range L, if J ≤ i then q m c i else 0) +
      tail m c (max J L) = tail m c J := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ]
      by_cases hle : J ≤ L
      · rw [if_pos hle,max_eq_right (by omega : J ≤ L+1)]
        rw [max_eq_right hle,tail_step m c L hc] at ih
        linarith
      · rw [if_neg hle,max_eq_left (by omega : L+1 ≤ J),add_zero]
        simpa [max_eq_left (by omega : L ≤ J)] using ih
  have e := h (2*m+1)
  rw [tail_zero _ _ _ hc (by omega),add_zero] at e
  exact e

theorem tail_one (m c : ℕ) (hc : c ≤ m) :
    (∑ i ∈ range (2*m),q m c (i+1)) = tail m c 1 := by
  rw [← filter_tail _ _ _ hc,sum_range_succ']
  simp

theorem total_mass (n : ℕ) : mass n (fun _ => True) = 2^(n+1)-2*n-2 := by
  have h := rowwise n (fun _ => True) (fun r => max r n) (by intro r hr k hk;simp [le_trans hk (le_max_right r n)])
  rw [h]
  have hr (r : ℕ) : pref r (max r n) = 2^r := by
    unfold pref
    rw [show max r n + 1 = (r+1) + (max r n-r) by omega,sum_range_add]
    have he : (∑ i ∈ range (max r n-r), (r.choose (r+1+i):ℤ))=0 := by
      apply sum_eq_zero;intro i hi;rw [Nat.choose_eq_zero_of_lt (by omega)];rfl
    rw [he,add_zero];exact_mod_cast Nat.sum_range_choose r
  simp only [rowPref_eq,hr,le_max_left,and_true,sum_sub_distrib]
  have geo (k : ℕ) : (∑ r ∈ range k,(2:ℤ)^r)=2^k-1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pow_succ];ring
  rw [geo,sum_range_succ' (fun r => if 0 < r then (1:ℤ) else 0)]
  simp;ring

theorem balanced_mass (n : ℕ) (u v : ℤ)
    (he : (∑ p ∈ (entries n).filter (fun p => ¬ low u v p),p.1.choose p.2) =
      ∑ p ∈ (entries n).filter (low u v),p.1.choose p.2) :
    mass n (low u v) = 2^n-n-1 := by
  have hh : mass n (fun p => ¬low u v p) = mass n (low u v) := by
    unfold mass;exact_mod_cast he
  have hs := sum_filter_add_sum_filter_not (entries n) (low u v) (fun p => (p.1.choose p.2:ℤ))
  change mass n (low u v) + mass n (fun p => ¬low u v p) = _ at hs
  have h := total_mass n
  simp [mass] at h
  rw [hh,h,pow_succ] at hs
  linarith

theorem diag_deficit (m J : ℕ) (hm : 4 ≤ m) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ 3*m+4 ∧
      (((2:ℤ)^(2*m) - 2*m - 1 - mass (2*m) (low (3*(m:ℤ)-1) (2*(m:ℤ)-J)) : ℤ) : ℚ) /
        central m = base m - tail m 1 J + e / central m := by
  let N := 2*m
  let h := 3*m-2
  let v : ℤ := 2*(m:ℤ)-J
  let E := ends N (boundRow h v)
  have hE := ends_bounds N (boundRow h v)
  refine ⟨1+E,by dsimp [E];omega,by change 1+ends N _ ≤ _;dsimp [N] at *;omega,?_⟩
  have hu : (h:ℤ)+1=3*(m:ℤ)-1 := by dsimp [h];omega
  have hn : N+2 ≤ h := by dsimp [N,h];omega
  have hd := diag_mass N h v (by omega)
  rw [hu,telescope h N hn] at hd
  have hh : h-N=m-2 := by dsimp [h,N];omega
  rw [hh,central_prefix m (by omega)] at hd
  have hp : pref 0 h = 1 := by simp [pref,sum_range_succ',Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ _)]
  rw [hp] at hd
  have cen : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
  have qmul (c j : ℕ) : (((2*m-j).choose (m+j-c):ℕ):ℚ) = q m c j * central m := by
    unfold q;field_simp
  have sum_ref (c : ℕ) (hc : c ≤ 3) (hp : 1 ≤ c) :
      (∑ r ∈ range N,(r.choose (3*m-r-c):ℚ)) = tail m c 1 * central m := by
    rw [← tail_one m c (by omega),sum_mul,← sum_range_reflect (fun r => (r.choose (3*m-r-c):ℚ)) N]
    apply sum_congr rfl;intro i hi
    have hi' := mem_range.mp hi
    have ht : 3*m-(N-1-i)-c=m+(i+1)-c := by dsimp [N] at *;omega
    have hN : N-1-i=2*m-(i+1) := by dsimp [N];omega
    rw [ht,hN,qmul]
  have sum_bd : (∑ r ∈ range (N+1), if (r:ℤ) ≤ v then (r.choose (h-r+1):ℚ) else 0) =
      tail m 1 J * central m := by
    rw [← filter_tail _ _ _ (by omega),sum_mul,← sum_range_reflect
      (fun r => if (r:ℤ) ≤ v then (r.choose (h-r+1):ℚ) else 0) (N+1)]
    apply sum_congr rfl;intro i hi
    have hi' := mem_range.mp hi
    have hv : ((N+1-1-i:ℕ):ℤ) ≤ v ↔ J ≤ i := by dsimp [v,N] at *;omega
    rw [if_congr hv rfl rfl]
    by_cases he : J ≤ i
    · simp only [if_pos he]
      have ht : h-(N+1-1-i)+1=m+i-1 := by dsimp [h,N] at *;omega
      rw [ht];apply qmul
    · simp [he]
  have q0 := qmul 1 0
  have hs := q_start m 1 (by omega)
  simp [starts,prod_range_succ] at hs
  simp only [Nat.sub_zero,Nat.add_zero,hs] at q0
  have hd' := congrArg (fun z:ℤ => (z:ℚ)) hd
  push_cast at hd'
  rw [sum_add_distrib,← mul_sum] at hd'
  have hx (r : ℕ) : h-r=3*m-r-2 := by dsimp [h];omega
  have hy (r : ℕ) : h-r-1=3*m-r-3 := by dsimp [h];omega
  rw [sum_bd] at hd'
  have hx3 (r : ℕ) : 3*m-r-2-1 = 3*m-r-3 := by omega
  simp only [hx,hx3] at hd'
  rw [sum_ref 2 (by omega) (by omega),sum_ref 3 (by omega) (by omega)] at hd'
  change _ = _ - (E:ℚ) at hd'
  dsimp only [N,v] at hd'
  unfold base
  push_cast
  rw [div_eq_iff cen]
  rw [q0] at hd'
  change (↑(mass _ _) : ℚ) = _ at hd'
  dsimp only [central,N] at *
  push_cast at hd'
  field_simp at hd' ⊢
  linear_combination -hd'
end PascalDiagonal

open Finset OMA.S_mse_4815847
namespace PascalDiagonal

set_option maxRecDepth 12000 in
theorem central_double (m : ℕ) : 2*central m ≤ central (m+1) := by
  have h := Nat.succ_mul_centralBinom_succ m
  change (m+1)*central (m+1) = 2*(2*m+1)*central m at h
  apply Nat.le_of_mul_le_mul_left (c:=m+1) _ (by omega)
  rw [h,show (m+1)*(2*central m)=2*(m+1)*central m by ring]
  apply Nat.mul_le_mul_right;omega

set_option maxRecDepth 12000 in
theorem central_lower (m : ℕ) : 2^m ≤ central m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ'];exact le_trans (Nat.mul_le_mul_left _ ih) (central_double m)

set_option maxRecDepth 12000 in
theorem end_small (m : ℕ) (hm : 151 ≤ m) (e : ℤ) (he : e ≤ 3*m+4) :
    (e:ℚ)/central m ≤ 1/(m:ℚ)^5 := by
  have h (k : ℕ) : (3*(k+151)+4)*(k+151)^5 ≤ 2^(k+151) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+151=(k+151)+1 by omega,pow_succ 2 (k+151)]
      calc
        _ ≤ ((3*(k+151)+4)*(k+151)^5)*2 := by
          ring_nf;omega
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have hh := h (m-151)
  rw [Nat.sub_add_cancel hm] at hh
  have hle := le_trans hh (central_lower m)
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_div_iff₀ hc (pow_pos hmp 5)).mpr
  have hh' : ((3:ℚ)*m+4)*m^5 ≤ central m := by exact_mod_cast hle
  have he' : (e:ℚ) ≤ 3*m+4 := by exact_mod_cast he
  simpa using (mul_le_mul_of_nonneg_right he' (pow_nonneg hmp.le 5)).trans hh'

set_option maxRecDepth 12000 in
theorem mass_mono (n : ℕ) (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p ∈ entries n, P p → Q p) : mass n P ≤ mass n Q := by
  apply sum_le_sum_of_subset_of_nonneg (by intro p hp;exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h p (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩)
  intro i _ _;positivity

set_option maxRecDepth 12000 in
theorem excluded_at (m J : ℕ) (hm : 151 ≤ m)
    (hlo : tail m 1 (J+1) < base m) (hhi : base m+1/(m:ℚ)^5 < tail m 1 J)
    (u v : ℤ) : (∑ p ∈ (entries (2*m)).filter (fun p => ¬low u v p),p.1.choose p.2) ≠
      ∑ p ∈ (entries (2*m)).filter (low u v),p.1.choose p.2 := by
  intro heq
  have he := balanced_mass (2*m) u v heq
  push_cast at he
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  let d : ℤ := 3*(m:ℤ)-1
  let t : ℤ := 2*(m:ℤ)-J
  obtain ⟨e,he0,he1,heq1⟩ := diag_deficit m J (by omega)
  obtain ⟨f,hf0,hf1,heq2⟩ := diag_deficit m (J+1) (by omega)
  have neg : ((2:ℤ)^(2*m) - 2*m - 1 - mass (2*m) (low d t):ℤ) < 0 := by
    have hs : _ < (0:ℚ) := heq1.trans_lt (by linarith [end_small m hm e he1])
    dsimp only [d,t]
    exact_mod_cast neg_of_div_neg_left hs hc.le
  have pos : 0 < ((2:ℤ)^(2*m) - 2*m - 1 - mass (2*m) (low d (t-1)):ℤ) := by
    have hff : 0 ≤ (f:ℚ)/central m := div_nonneg (by exact_mod_cast hf0) hc.le
    have hs : 0 < (((2:ℤ)^(2*m)-2*m-1-mass (2*m) (low (3*(m:ℤ)-1) (2*(m:ℤ)-(J+1:ℕ))):ℤ):ℚ) /
        central m := by rw [heq2];linarith
    have hz := (div_pos_iff_of_pos_right hc).mp hs
    rw [←Int.cast_zero,Int.cast_lt] at hz
    have ht : t-1=2*(m:ℤ)-(J+1:ℕ) := by dsimp [t];omega
    rw [ht];exact hz
  by_cases small : u < d ∨ u=d ∧ v < t
  · have ht := mass_mono (2*m) (low u v) (low d (t-1)) (by intro p hp;unfold low;omega)
    omega
  · have ht := mass_mono (2*m) (low d t) (low u v) (by intro p hp;unfold low;omega)
    omega

set_option maxRecDepth 12000 in
theorem of_brackets (h : ∀ m, 151 ≤ m → ∃ J,
    tail m 1 (J+1) < base m ∧ base m+1/(m:ℚ)^5 < tail m 1 J) :
    OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro n hn hp u v
  obtain ⟨m,rfl⟩ : ∃ m,n=2*m := ⟨n/2,by omega⟩
  obtain ⟨J,h₁,h₂⟩ := h m (by omega)
  exact excluded_at m J (by omega) h₁ h₂ u v
end PascalDiagonal

open Finset
namespace PascalDiagonal

theorem seed_1_0 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 0 = (let m : ℚ := m; m/(m + 1)) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [q_start _ _ (by omega)]
  simp [starts,prod_range_succ,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_sub (show 2 ≤ m by omega)]
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_1_1 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 1 = (let m : ℚ := m; 1/2) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 1=0+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_1_0 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_1_2 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 2 = (let m : ℚ := m; (m - 2)*(m - 1)/(2*(m + 1)*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 2=1+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_1_1 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_1_3 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 3 = (let m : ℚ := m; (m - 4)*(m - 3)*(m - 2)/(4*(m + 1)*(m + 2)*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 3=2+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_1_2 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_0 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 0 = (let m : ℚ := m; m*(m - 1)/((m + 1)*(m + 2))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [q_start _ _ (by omega)]
  simp [starts,prod_range_succ,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_sub (show 2 ≤ m by omega)]
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_1 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 1 = (let m : ℚ := m; 1/2) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 1=0+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_2_0 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_2 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 2 = (let m : ℚ := m; (m - 1)/(2*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 2=1+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_2_1 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_3 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 3 = (let m : ℚ := m; (m - 3)*(m - 2)/(4*(m + 1)*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 3=2+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_2_2 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_0 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 0 = (let m : ℚ := m; m*(m - 2)*(m - 1)/((m + 1)*(m + 2)*(m + 3))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [q_start _ _ (by omega)]
  simp [starts,prod_range_succ,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_sub (show 2 ≤ m by omega)]
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_1 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 1 = (let m : ℚ := m; (m - 1)/(2*(m + 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 1=0+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_3_0 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_2 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 2 = (let m : ℚ := m; m/(2*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 2=1+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_3_1 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_3 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 3 = (let m : ℚ := m; (m - 2)/(4*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 3=2+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_3_2 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring
end PascalDiagonal

open Finset
namespace PascalDiagonal

def headBase (m : ℚ) := (3*m^2+7*m-8)/(4*(m+1)*(2*m-1))

theorem base_eq (m : ℕ) (hm : 151 ≤ m) :
    base m = headBase m-2*tail m 2 4-tail m 3 4 := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  unfold base headBase
  rw [tail_step m 2 1 (by omega),tail_step m 2 2 (by omega),tail_step m 2 3 (by omega),
      tail_step m 3 1 (by omega),tail_step m 3 2 (by omega),tail_step m 3 3 (by omega)]
  rw [seed_2_1 m hm,seed_2_2 m hm,seed_2_3 m hm,seed_3_1 m hm,seed_3_2 m hm,seed_3_3 m hm]
  field_simp (disch := first | positivity | linarith) <;> ring

theorem q_height23 (m c : ℕ) (hm : 151 ≤ m) (hc : c=2 ∨ c=3) :
    q m c 3 ≤ q (m+1) c 3 := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+151 := ⟨m-151,by omega⟩
  have hk : 0 ≤ (k:ℚ) := by positivity
  rcases hc with rfl|rfl
  · rw [seed_2_3 _ (by omega),seed_2_3 _ (by omega)]
    push_cast
    apply (div_le_div_iff₀ (by apply mul_pos (by positivity);linarith) (by apply mul_pos (by positivity);linarith)).mpr
    apply sub_nonneg.mp;ring_nf;positivity
  · rw [seed_3_3 _ (by omega),seed_3_3 _ (by omega)]
    push_cast
    apply (div_le_div_iff₀ (by apply mul_pos (by norm_num);linarith) (by apply mul_pos (by norm_num);linarith)).mpr
    apply sub_nonneg.mp;ring_nf;positivity

theorem base_mono (m : ℕ) (hm : 151 ≤ m) : base (m+1) ≤ base m := by
  rw [base_eq _ (by omega),base_eq _ hm]
  have H (c : ℕ) (hc : c=2 ∨ c=3) : tail m c 4 ≤ tail (m+1) c 4 := by
    apply tail_mono_height
    intro i
    have hd := q_height23 _ _ hm hc
    have e := q_mono_from m c 3 (by omega) (by omega) (by omega) hd (1+i)
    simpa only [←Nat.add_assoc] using e
  have Hh : headBase (m+1:ℕ) ≤ headBase m := by
    obtain ⟨k,rfl⟩ : ∃ k,m=k+151 := ⟨m-151,by omega⟩
    unfold headBase;push_cast
    have hk : 0 ≤ (k:ℚ) := by positivity
    apply (div_le_div_iff₀ (by apply mul_pos (by positivity);linarith) (by apply mul_pos (by positivity);linarith)).mpr
    apply sub_nonneg.mp;ring_nf;positivity
  linarith [H 2 (Or.inl rfl),H 3 (Or.inr rfl)]

theorem one_tail_step_height (m J : ℕ) (hm : 151 ≤ m) (hj : 1 ≤ J) :
    tail m 1 J ≤ tail (m+1) 1 J := by
  apply tail_mono_height
  intro i
  have hh : q m 1 1 ≤ q (m+1) 1 1 := by rw [seed_1_1 _ hm,seed_1_1 _ (by omega)]
  have hd := q_mono_from m 1 1 (by omega) (by omega) (by omega) hh (J+i-1)
  simpa only [show 1+(J+i-1)=J+i by omega] using hd

def gap (m J : ℕ) := base m-tail m 1 J
def upperGap (m J : ℕ) := gap m J+1/(m:ℚ)^5

theorem gaps_antitone (a b J : ℕ) (ha : 151 ≤ a) (hab : a ≤ b) (hj : 1 ≤ J) :
    gap b J ≤ gap a J ∧ upperGap b J ≤ upperGap a J := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    have hbase := base_mono m (by omega)
    have htail := one_tail_step_height m J (by omega) hj
    have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have he : 1/((m+1:ℕ):ℚ)^5 ≤ 1/(m:ℚ)^5 := by
      push_cast;apply one_div_le_one_div_of_le (by positivity);gcongr;linarith
    unfold upperGap gap at *;constructor <;> linarith [ih.1,ih.2]
end PascalDiagonal

open Finset
namespace PascalDiagonal

def scaled (m c j : ℕ) := (2:ℚ)^j*q m c j
def den (m c j : ℚ) := (2*m-j)*(m+j+1-c)
def num (m c j : ℚ) := 2*(m-2*j+c)*(m-2*j+c-1)

theorem scaled_nonneg (m c j : ℕ) : 0 ≤ scaled m c j :=
  mul_nonneg (by positivity) (q_nonneg _ _ _)

theorem scaled_step (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) :
    scaled m c (j+1) = scaled m c j * (2*ratio m c j) := by
  unfold scaled;rw [q_step _ _ _ hc (by omega),pow_succ];ring

theorem scaled_le (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ 3) : scaled m c j ≤ 8 := by
  have hq (i : ℕ) : q m c i ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (show 0 < (central m:ℚ) by exact_mod_cast central_pos m)).mpr
    rw [one_mul]
    exact_mod_cast (Nat.choose_le_choose (m+i-c) (Nat.sub_le (2*m) i)).trans
      (Nat.choose_le_centralBinom _ m)
  induction j with
  | zero => simp [scaled];linarith [hq 0]
  | succ j ih =>
    by_cases hj : 3 ≤ j
    · rw [scaled_step _ _ _ hm (by omega)]
      calc
        _ ≤ scaled m c j*1 := by
          apply mul_le_mul_of_nonneg_left _ (scaled_nonneg m c j)
          linarith [ratio_half m c j hm hc hj]
        _ ≤ 8 := by simpa using ih
    · have hp : (2:ℚ)^(j+1) ≤ 8 := by interval_cases j <;> norm_num
      exact (mul_le_mul_of_nonneg_left (hq (j+1)) (by positivity)).trans (by simpa using hp)

theorem scaled_far (m c j : ℕ) (hm : 151 ≤ m) (hc : c ≤ 3) (hj : 2*j+12 ≤ m) :
    scaled m c (j+1)*den m c j = scaled m c j * num m c j := by
  have hs : (2:ℚ)*j+12 ≤ m := by exact_mod_cast hj
  have hcc : (c:ℚ) ≤ 3 := by exact_mod_cast hc
  have hjp : (0:ℚ) ≤ j := by positivity
  rw [scaled_step _ _ _ (by omega) (by omega),ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  unfold den num;field_simp (disch := first | positivity | linarith) <;> ring

def fits (P rad : ℚ → ℚ → ℚ) (k m c j : ℕ) : Prop :=
  P m j-rad m j ≤ (m:ℚ)^k * scaled m c j ∧ (m:ℚ)^k * scaled m c j ≤ P m j+rad m j

theorem fits_all (P rad : ℚ → ℚ → ℚ) (k c : ℕ) (hc : c ≤ 3)
    (near : ∀ (m j : ℚ), 151 ≤ m → m ≤ 3*(j+4) →
      P m j-rad m j ≤ 0 ∧ 8*m^k ≤ P m j+rad m j)
    (far : ∀ (m j : ℚ), 3 ≤ j → 2*j+12 ≤ m →
      (P m (j+1)-rad m (j+1))*den m c j ≤ (P m j-rad m j)*num m c j ∧
      (P m j+rad m j)*num m c j ≤ (P m (j+1)+rad m (j+1))*den m c j)
    (start : ∀ (m j : ℕ), 151 ≤ m → j ≤ 3 → fits P rad k m c j)
    (m j : ℕ) (hm : 151 ≤ m) : fits P rad k m c j := by
  induction j with
  | zero => exact start _ _ hm (by omega)
  | succ j ih =>
    by_cases hj : j < 3
    · exact start _ _ hm (by omega)
    by_cases hf : 2*j+12 ≤ m
    · have hc' : (c:ℚ) ≤ 3 := by exact_mod_cast hc
      have hj' : (3:ℚ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
      have hf' : (2:ℚ)*j+12 ≤ m := by exact_mod_cast hf
      have hden : 0 < den m c j := by unfold den;apply mul_pos <;> linarith
      have hnum : 0 ≤ num m c j := by
        unfold num;apply mul_nonneg;apply mul_nonneg (by norm_num);all_goals linarith [Nat.cast_nonneg (α:=ℚ) c]
      obtain ⟨hl,hu⟩ := far _ _ hj' hf'
      have hstep := scaled_far m c j hm hc hf
      have hs : ((m:ℚ)^k * scaled m c (j+1))*den m c j =
          ((m:ℚ)^k * scaled m c j)*num m c j := by simpa only [mul_assoc,hstep]
      unfold fits at ih ⊢
      push_cast
      exact ⟨(le_of_mul_le_mul_right (hl.trans ((mul_le_mul_of_nonneg_right ih.1 hnum).trans_eq hs.symm)) hden),
        le_of_mul_le_mul_right (hs.trans_le ((mul_le_mul_of_nonneg_right ih.2 hnum).trans hu)) hden⟩
    · obtain ⟨hl,hu⟩ := near m (j+1:ℕ) (by exact_mod_cast hm) (by exact_mod_cast (show m ≤ 3*((j+1)+4) by omega))
      refine ⟨hl.trans (mul_nonneg (by positivity) (scaled_nonneg _ _ _)),?_⟩
      exact (mul_le_mul_of_nonneg_left (scaled_le _ _ _ (by omega) hc) (by positivity)).trans (by simpa only [mul_comm] using hu)
end PascalDiagonal

namespace PascalDiagonal

def scaledTail (m c j : ℕ) := (2:ℚ)^j * tail m c j

theorem scaledTail_step (m c j : ℕ) (hc : c ≤ m) :
    scaledTail m c j = scaled m c j + scaledTail m c (j+1)/2 := by
  unfold scaledTail scaled;rw [tail_step m c j hc,pow_succ];ring

theorem sum_envelopes (P rad W E : ℚ → ℚ → ℚ) (k c : ℕ) (hc : c ≤ 3)
    (pointwise : ∀ m j, 151 ≤ m → fits P rad k m c j)
    (recW : ∀ m j, W m j=P m j+W m (j+1)/2)
    (recE : ∀ m j, E m j=rad m j+E m (j+1)/2)
    (near : ∀ (m j : ℚ), 151 ≤ m → m ≤ 3*(j+4) → W m j-E m j ≤ 0 ∧ 0 ≤ W m j+E m j)
    (m j : ℕ) (hm : 151 ≤ m) :
      W m j-E m j ≤ (m:ℚ)^k*scaledTail m c j ∧ (m:ℚ)^k*scaledTail m c j ≤ W m j+E m j := by
  by_cases hj : 2*m < j
  · simp only [scaledTail,tail_zero m c j (by omega) hj,mul_zero]
    exact near _ _ (by exact_mod_cast hm) (by exact_mod_cast (show m ≤ 3*(j+4) by omega))
  · have h := sum_envelopes P rad W E k c hc pointwise recW recE near m (j+1) hm
    have p := pointwise m j hm
    unfold fits at p
    push_cast at h
    rw [recW _ (j:ℚ),recE _ (j:ℚ),scaledTail_step _ _ _ (by omega),mul_add,mul_div_assoc']
    constructor <;> linarith [h.1,h.2,p.1,p.2]
termination_by 2*m+1-j
decreasing_by omega
end PascalDiagonal

namespace PascalDiagonal

def P1 (m j : ℚ) : ℚ := 81*j^4*m/32 - 135*j^3*m/16 - 9*j^2*m^2/4 + 327*j^2*m/32 + 13*j*m^2/4 - 85*j*m/16 + m^3 - m^2 + m
def R1 (_m j : ℚ) : ℚ := 1048576*(j + 4)^6
def W1 (m j : ℚ) : ℚ := 81*j^4*m/16 + 27*j^3*m/8 - 9*j^2*m^2/2 + 975*j^2*m/16 - 5*j*m^2/2 + 1133*j*m/8 + 2*m^3 - 9*m^2 + 213*m
def E1 (_m j : ℚ) : ℚ := 2097152*j^6 + 62914560*j^5 + 849346560*j^4 + 6752829440*j^3 + 34068234240*j^2 + 105004400640*j + 155329757184
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem near1 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    P1 m j-R1 m j ≤ 0 ∧ 8*m^3 ≤ P1 m j+R1 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold P1 R1;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem end1 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    W1 m j-E1 m j ≤ 0 ∧ 0 ≤ W1 m j+E1 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold W1 E1;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem far1 (m j : ℚ) (hj : 3 ≤ j) (hm : 2*j+12 ≤ m) :
    (P1 m (j+1)-R1 m (j+1))*den m 1 j ≤ (P1 m j-R1 m j)*num m 1 j ∧
    (P1 m j+R1 m j)*num m 1 j ≤ (P1 m (j+1)+R1 m (j+1))*den m 1 j := by
  let x := j-3
  let y := m-2*j-12
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=x+3 := by dsimp [x];ring
  have h₂ : m=2*(x+3)+12+y := by dsimp [x,y];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp <;> unfold P1 R1 den num <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem start1 (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 3) : fits P1 R1 3 m 1 j := by
  obtain ⟨x,rfl⟩ : ∃ x,m=x+151 := ⟨m-151,by omega⟩
  have hx : (0:ℚ) ≤ x := by positivity
  unfold fits scaled
  interval_cases j
  · rw [seed_1_0 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_1_1 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_1_2 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_1_3 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem sum1 (m j : ℕ) (hm : 151 ≤ m) : W1 m j-E1 m j ≤ (m:ℚ)^3*scaledTail m 1 j ∧
    (m:ℚ)^3*scaledTail m 1 j ≤ W1 m j+E1 m j := by
  apply sum_envelopes P1 R1 W1 E1 3 1 (by decide) _ _ _ end1 m j hm
  · exact fits_all _ _ _ _ (by decide) near1 far1 start1
  · intro m j;unfold W1 P1;ring
  · intro m j;unfold E1 R1;ring
end PascalDiagonal

namespace PascalDiagonal

def P2 (m j : ℚ) : ℚ := -243*j^6*m/128 + 2349*j^5*m/128 + 81*j^4*m^2/32 - 9207*j^4*m/128 - 243*j^3*m^2/16 + 18707*j^3*m/128 - 9*j^2*m^3/4 + 1047*j^2*m^2/32 - 10395*j^2*m/64 + 25*j*m^3/4 - 481*j*m^2/16 + 375*j*m/4 + m^4 - 4*m^3 + 10*m^2 - 22*m
def R2 (_m j : ℚ) : ℚ := 33554432*(j + 4)^8
def W2 (m j : ℚ) : ℚ := -243*j^6*m/64 + 891*j^5*m/64 + 81*j^4*m^2/16 - 8397*j^4*m/64 - 81*j^3*m^2/8 - 10831*j^3*m/64 - 9*j^2*m^3/2 + 1047*j^2*m^2/16 - 3075*j^2*m/2 + 7*j*m^3/2 + 485*j*m^2/8 - 61971*j*m/16 + 2*m^4 - 9*m^3 + 141*m^2 - 5745*m
def E2 (_m j : ℚ) : ℚ := 67108864*j^8 + 2684354560*j^7 + 50734301184*j^6 + 605053517824*j^5 + 5087522979840*j^4 + 31361314324480*j^3 + 139175462436864*j^2 + 404930053537792*j + 585610939072512
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem near2 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    P2 m j-R2 m j ≤ 0 ∧ 8*m^4 ≤ P2 m j+R2 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold P2 R2;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem end2 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    W2 m j-E2 m j ≤ 0 ∧ 0 ≤ W2 m j+E2 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold W2 E2;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem far2 (m j : ℚ) (hj : 3 ≤ j) (hm : 2*j+12 ≤ m) :
    (P2 m (j+1)-R2 m (j+1))*den m 2 j ≤ (P2 m j-R2 m j)*num m 2 j ∧
    (P2 m j+R2 m j)*num m 2 j ≤ (P2 m (j+1)+R2 m (j+1))*den m 2 j := by
  let x := j-3
  let y := m-2*j-12
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=x+3 := by dsimp [x];ring
  have h₂ : m=2*(x+3)+12+y := by dsimp [x,y];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp <;> unfold P2 R2 den num <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem start2 (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 3) : fits P2 R2 4 m 2 j := by
  obtain ⟨x,rfl⟩ : ∃ x,m=x+151 := ⟨m-151,by omega⟩
  have hx : (0:ℚ) ≤ x := by positivity
  unfold fits scaled
  interval_cases j
  · rw [seed_2_0 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_2_1 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_2_2 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_2_3 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem sum2 (m j : ℕ) (hm : 151 ≤ m) : W2 m j-E2 m j ≤ (m:ℚ)^4*scaledTail m 2 j ∧
    (m:ℚ)^4*scaledTail m 2 j ≤ W2 m j+E2 m j := by
  apply sum_envelopes P2 R2 W2 E2 4 2 (by decide) _ _ _ end2 m j hm
  · exact fits_all _ _ _ _ (by decide) near2 far2 start2
  · intro m j;unfold W2 P2;ring
  · intro m j;unfold E2 R2;ring
end PascalDiagonal

namespace PascalDiagonal

def P3 (m j : ℚ) : ℚ := -243*j^6*m/128 + 3321*j^5*m/128 + 81*j^4*m^2/32 - 18387*j^4*m/128 - 351*j^3*m^2/16 + 52799*j^3*m/128 - 9*j^2*m^3/4 + 2199*j^2*m^2/32 - 41517*j^2*m/64 + 37*j*m^3/4 - 1477*j*m^2/16 + 8493*j*m/16 + m^4 - 9*m^3 + 45*m^2 - 177*m
def R3 (_m j : ℚ) : ℚ := 33554432*(j + 4)^8
def W3 (m j : ℚ) : ℚ := -243*j^6*m/64 + 1863*j^5*m/64 + 81*j^4*m^2/16 - 12717*j^4*m/64 - 189*j^3*m^2/8 + 15701*j^3*m/64 - 9*j^2*m^3/2 + 1551*j^2*m^2/16 - 3039*j^2*m/2 + 19*j*m^3/2 - 331*j*m^2/8 - 30615*j*m/16 + 2*m^4 - 13*m^3 + 127*m^2 - 3715*m
def E3 (_m j : ℚ) : ℚ := 67108864*j^8 + 2684354560*j^7 + 50734301184*j^6 + 605053517824*j^5 + 5087522979840*j^4 + 31361314324480*j^3 + 139175462436864*j^2 + 404930053537792*j + 585610939072512
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem near3 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    P3 m j-R3 m j ≤ 0 ∧ 8*m^4 ≤ P3 m j+R3 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold P3 R3;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem end3 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    W3 m j-E3 m j ≤ 0 ∧ 0 ≤ W3 m j+E3 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold W3 E3;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem far3 (m j : ℚ) (hj : 3 ≤ j) (hm : 2*j+12 ≤ m) :
    (P3 m (j+1)-R3 m (j+1))*den m 3 j ≤ (P3 m j-R3 m j)*num m 3 j ∧
    (P3 m j+R3 m j)*num m 3 j ≤ (P3 m (j+1)+R3 m (j+1))*den m 3 j := by
  let x := j-3
  let y := m-2*j-12
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=x+3 := by dsimp [x];ring
  have h₂ : m=2*(x+3)+12+y := by dsimp [x,y];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp <;> unfold P3 R3 den num <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem start3 (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 3) : fits P3 R3 4 m 3 j := by
  obtain ⟨x,rfl⟩ : ∃ x,m=x+151 := ⟨m-151,by omega⟩
  have hx : (0:ℚ) ≤ x := by positivity
  unfold fits scaled
  interval_cases j
  · rw [seed_3_0 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_3_1 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_3_2 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_3_3 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem sum3 (m j : ℕ) (hm : 151 ≤ m) : W3 m j-E3 m j ≤ (m:ℚ)^4*scaledTail m 3 j ∧
    (m:ℚ)^4*scaledTail m 3 j ≤ W3 m j+E3 m j := by
  apply sum_envelopes P3 R3 W3 E3 4 3 (by decide) _ _ _ end3 m j hm
  · exact fits_all _ _ _ _ (by decide) near3 far3 start3
  · intro m j;unfold W3 P3;ring
  · intro m j;unfold E3 R3;ring
end PascalDiagonal

namespace PascalDiagonal

def factorM (m S : ℚ) := 2*m^5*S*(m+1)
def lowerM (m j S : ℚ) := 2*m^5*S*(3*m+1)-
  m*S*(m+1)*(2*(W2 m 1+E2 m 1)+(W3 m 1+E3 m 1))-2*m^2*(m+1)*(W1 m j+E1 m j)
def upperM (m j S : ℚ) := 2*m^5*S*(3*m+1)-
  m*S*(m+1)*(2*(W2 m 1-E2 m 1)+(W3 m 1-E3 m 1))-2*m^2*(m+1)*(W1 m j-E1 m j)+2*S*(m+1)

theorem bounded_gap (m j : ℕ) (hm : 151 ≤ m) :
    lowerM m j ((2:ℚ)^j) ≤ gap m j*factorM m (2^j) ∧
    upperGap m j*factorM m (2^j) ≤ upperM m j (2^j) := by
  let S := (2:ℚ)^j
  let a := (m:ℚ)^4*scaledTail m 2 1
  let b := (m:ℚ)^4*scaledTail m 3 1
  let t := (m:ℚ)^3*scaledTail m 1 j
  let raw := 2*(m:ℚ)^5*S*(3*m+1)-m*S*(m+1)*(2*a+b)-2*m^2*(m+1)*t
  have hmp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : (0:ℚ) ≤ S := by dsimp [S];positivity
  have r : gap m j*factorM m S=raw := by
    unfold gap base factorM
    dsimp [raw,S,a,b,t,scaledTail]
    field_simp <;> ring
  have ru : upperGap m j*factorM m S=raw+2*S*(m+1) := by
    unfold upperGap;rw [add_mul,r];unfold factorM;field_simp <;> ring
  obtain ⟨ta,tb⟩ := sum1 m j hm
  obtain ⟨aa,ab⟩ := sum2 m 1 hm
  obtain ⟨ba,bb⟩ := sum3 m 1 hm
  change _ ≤ t at ta;change t ≤ _ at tb
  change _ ≤ a at aa;change a ≤ _ at ab
  change _ ≤ b at ba;change b ≤ _ at bb
  change lowerM m j S ≤ gap m j*factorM m S ∧ upperGap m j*factorM m S ≤ upperM m j S
  rw [r,ru];unfold lowerM upperM;dsimp only [raw]
  norm_num only [Nat.cast_one] at aa ab ba bb
  constructor <;> gcongr

def shiftB (j : ℚ) := (9*j^2+5*j-96)/4
def need (j : ℚ) := 281474976710656 + 1048576*(j+4)^4

theorem need_double (j : ℕ) (hj : 52 ≤ j) : need (j+1:ℕ) ≤ 2*need j := by
  obtain ⟨k,rfl⟩ : ∃ k,j=k+52 := ⟨j-52,by omega⟩
  unfold need;push_cast;apply sub_nonneg.mp;ring_nf;positivity

theorem need_le (j : ℕ) (hj : 52 ≤ j) : need j ≤ (2:ℚ)^j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num [need]
  | succ j hj ih =>
    rw [pow_succ'];exact (need_double _ hj).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
end PascalDiagonal

namespace PascalCertificate

structure Ops (A : Type) where
  zero : A
  add : A → A → A
  mul : A → A → A
  const : ℚ → A
  scale : ℚ → A → A

def evalList (v : A → ℚ) (t : ℚ) : List A → ℚ
  | [] => 0
  | a :: l => v a + t * evalList v t l

def plusL (o : Ops A) : List A → List A → List A
  | [], b => b
  | a, [] => a
  | a::l, b::k => o.add a b :: plusL o l k

def timesL (o : Ops A) : List A → List A → List A
  | [], _ => []
  | a::l, k => plusL o (k.map (o.mul a)) (o.zero :: timesL o l k)

def opsL (o : Ops A) : Ops (List A) :=
  ⟨[], plusL o, timesL o, fun q => [o.const q], fun q l => l.map (o.scale q)⟩

structure Correct (o : Ops A) (v : A → ℚ) : Prop where
  zero : v o.zero = 0
  add : ∀ a b, v (o.add a b) = v a + v b
  mul : ∀ a b, v (o.mul a b) = v a * v b
  const : ∀ q, v (o.const q) = q
  scale : ∀ q a, v (o.scale q a) = q * v a

theorem eval_plus (o : Ops A) (v : A → ℚ) (h : Correct o v) (t : ℚ) (l k : List A) :
    evalList v t (plusL o l k) = evalList v t l + evalList v t k := by
  induction l generalizing k with
  | nil => simp [plusL,evalList]
  | cons a l ih =>
    cases k with
    | nil => simp [plusL,evalList]
    | cons b k => simp only [plusL,evalList,h.add,ih]; ring

theorem eval_map (v : A → ℚ) (t c : ℚ) (f : A → A) (h : ∀ a, v (f a) = c * v a) (l : List A) :
    evalList v t (l.map f) = c * evalList v t l := by
  induction l with
  | nil => simp [evalList]
  | cons a l ih => simp only [List.map_cons,evalList,h,ih]; ring

theorem eval_times (o : Ops A) (v : A → ℚ) (h : Correct o v) (t : ℚ) (l k : List A) :
    evalList v t (timesL o l k) = evalList v t l * evalList v t k := by
  induction l with
  | nil => simp [timesL,evalList]
  | cons a l ih =>
    rw [timesL,eval_plus o v h,eval_map v t (v a) _ (h.mul a),evalList,h.zero,ih,evalList]; ring

theorem correctL (o : Ops A) (v : A → ℚ) (h : Correct o v) (t : ℚ) :
    Correct (opsL o) (evalList v t) :=
  ⟨rfl,eval_plus o v h t,eval_times o v h t,by intro q; simp [opsL,evalList,h.const],
   fun q l => eval_map v t q _ (h.scale q) l⟩

def rats : Ops ℚ := ⟨0,(·+·),(·*·),id,(·*·)⟩

theorem ratsOk : Correct rats id := ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

abbrev B := List (List ℚ)
def opsB := opsL (opsL rats)
def evalB (x s : ℚ) := evalList (evalList id x) s
theorem okB (x s : ℚ) : Correct opsB (evalB x s) :=
  correctL _ _ (correctL _ _ ratsOk x) s

def nonnegB (b : B) := b.all (fun l => l.all (fun q => decide (0 ≤ q)))
theorem listNonneg (v : A → ℚ) (t : ℚ) (ht : 0 ≤ t) (l : List A) (h : ∀ a ∈ l, 0 ≤ v a) :
    0 ≤ evalList v t l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact add_nonneg (h a (by simp)) (mul_nonneg ht (ih (by grind)))
theorem eval_nonneg (x s : ℚ) (hx : 0 ≤ x) (hs : 0 ≤ s) (b : B) (h : nonnegB b = true) :
    0 ≤ evalB x s b := by
  apply listNonneg _ _ hs
  intro l hl
  apply listNonneg _ _ hx
  intro a ha
  simp only [nonnegB, List.all_eq_true,decide_eq_true_eq] at h
  exact h l hl a ha



inductive E where
  | x | s | rat (q : ℚ) | add (a b : E) | sub (a b : E) | mul (a b : E)
  | neg (a : E) | div (a : E) (q : ℚ) | power (a : E) (n : ℕ)
instance (n : ℕ) : OfNat E n := ⟨.rat n⟩
instance : Add E := ⟨.add⟩
instance : Sub E := ⟨.sub⟩
instance : Mul E := ⟨.mul⟩
instance : Neg E := ⟨.neg⟩
instance : HDiv E ℚ E := ⟨.div⟩
instance : HDiv E ℕ E := ⟨fun a n => .div a n⟩
instance : HPow E ℕ E := ⟨.power⟩

def value (x s : ℚ) : E → ℚ
  | .x => x | .s => s | .rat q => q
  | .add a b => value x s a + value x s b
  | .sub a b => value x s a - value x s b
  | .mul a b => value x s a * value x s b
  | .neg a => -value x s a
  | .div a q => value x s a / q
  | .power a n => value x s a ^ n

def powB (b : B) : ℕ → B
  | 0 => opsB.const 1
  | n+1 => opsB.mul (powB b n) b

def normalize : E → B
  | .x => [[0,1]] | .s => [[],[1]] | .rat q => opsB.const q
  | .add a b => opsB.add (normalize a) (normalize b)
  | .sub a b => opsB.add (normalize a) (opsB.scale (-1) (normalize b))
  | .mul a b => opsB.mul (normalize a) (normalize b)
  | .neg a => opsB.scale (-1) (normalize a)
  | .div a q => opsB.scale q⁻¹ (normalize a)
  | .power a n => powB (normalize a) n

theorem eval_powB (x s : ℚ) (b : B) (n : ℕ) :
    evalB x s (powB b n) = (evalB x s b)^n := by
  induction n with
  | zero => exact ((okB x s).const 1).trans (pow_zero _).symm
  | succ n ih => rw [powB,(okB x s).mul,ih,pow_succ]
theorem eval_norm (x s : ℚ) (e : E) : evalB x s (normalize e) = value x s e := by
  induction e with
  | x => simp [normalize,value,evalB,evalList]
  | s => simp [normalize,value,evalB,evalList]
  | rat q => exact (okB x s).const q
  | add a b ha hb => rw [normalize,value,(okB x s).add,ha,hb]
  | sub a b ha hb => rw [normalize,value,(okB x s).add,(okB x s).scale,ha,hb];ring
  | mul a b ha hb => rw [normalize,value,(okB x s).mul,ha,hb]
  | neg a ha => rw [normalize,value,(okB x s).scale,ha];ring
  | div a q ha => rw [normalize,value,(okB x s).scale,ha,div_eq_mul_inv];ring
  | power a n ha => rw [normalize,value,eval_powB,ha]

theorem certified (x s : ℚ) (hx : 0 ≤ x) (hs : 0 ≤ s) (f g r : E)
    (hg : 0 ≤ value x s g)
    (h₁ : nonnegB (normalize (f - g*r - 1)) = true)
    (h₂ : nonnegB (normalize r) = true) : 0 < value x s f := by
  have a := eval_nonneg x s hx hs _ h₁
  have b := eval_nonneg x s hx hs _ h₂
  rw [eval_norm] at a b
  change 0 ≤ value x s f - value x s g * value x s r - 1 at a
  linarith [mul_nonneg hg b]

end PascalCertificate



namespace PascalCertificate
def W1 (m j : E) : E := 81*j^4*m/16 + 27*j^3*m/8 - 9*j^2*m^2/2 + 975*j^2*m/16 - 5*j*m^2/2 + 1133*j*m/8 + 2*m^3 - 9*m^2 + 213*m
def E1 (_m j : E) : E := 2097152*j^6 + 62914560*j^5 + 849346560*j^4 + 6752829440*j^3 + 34068234240*j^2 + 105004400640*j + 155329757184
def W2 (m j : E) : E := -243*j^6*m/64 + 891*j^5*m/64 + 81*j^4*m^2/16 - 8397*j^4*m/64 - 81*j^3*m^2/8 - 10831*j^3*m/64 - 9*j^2*m^3/2 + 1047*j^2*m^2/16 - 3075*j^2*m/2 + 7*j*m^3/2 + 485*j*m^2/8 - 61971*j*m/16 + 2*m^4 - 9*m^3 + 141*m^2 - 5745*m
def E2 (_m j : E) : E := 67108864*j^8 + 2684354560*j^7 + 50734301184*j^6 + 605053517824*j^5 + 5087522979840*j^4 + 31361314324480*j^3 + 139175462436864*j^2 + 404930053537792*j + 585610939072512
def W3 (m j : E) : E := -243*j^6*m/64 + 1863*j^5*m/64 + 81*j^4*m^2/16 - 12717*j^4*m/64 - 189*j^3*m^2/8 + 15701*j^3*m/64 - 9*j^2*m^3/2 + 1551*j^2*m^2/16 - 3039*j^2*m/2 + 19*j*m^3/2 - 331*j*m^2/8 - 30615*j*m/16 + 2*m^4 - 13*m^3 + 127*m^2 - 3715*m
def E3 (_m j : E) : E := 67108864*j^8 + 2684354560*j^7 + 50734301184*j^6 + 605053517824*j^5 + 5087522979840*j^4 + 31361314324480*j^3 + 139175462436864*j^2 + 404930053537792*j + 585610939072512
def lowerM (m j S : E) := 2*m^5*S*(3*m+1)-
  m*S*(m+1)*(2*(W2 m 1+E2 m 1)+(W3 m 1+E3 m 1))-2*m^2*(m+1)*(W1 m j+E1 m j)
def upperM (m j S : E) := 2*m^5*S*(3*m+1)-
  m*S*(m+1)*(2*(W2 m 1-E2 m 1)+(W3 m 1-E3 m 1))-2*m^2*(m+1)*(W1 m j-E1 m j)+2*S*(m+1)
def need (j : E) := 281474976710656 + 1048576*(j+4)^4
def shiftB (j : E) := (9*j^2+5*j-96)/4
def lowSlope (m j S : E) (w : ℚ) := S^2*lowerM m j S-2*m^5*(m+1)*(2*S/w+18)
def highSlope (m j S : E) (w : ℚ) (K : E) := S*upperM m j S-2*m^4*(m+1)*(2*m-10*(K^2+3*K+4))/w
def farSlope (m j S : E) := S*lowerM m j S-((4:E)/(15:ℚ))*m^5*(m+1)
def j₀ : E := .x + 52
def s₀ : E := need j₀ + .s
theorem eval_pos (x z : ℚ) (hx : 0 ≤ x) (hz : 0 ≤ z) (f : E)
    (h : nonnegB (normalize (f - 1)) = true) : 0 < value x z f := by
  have t := eval_nonneg x z hx hz _ h
  rw [eval_norm] at t
  change 0 ≤ value x z f - 1 at t
  linarith
end PascalCertificate

namespace PascalDiagonal
open PascalCertificate (E)
def expr_leftOne : E := PascalCertificate.lowerM (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-1)) PascalCertificate.j₀ PascalCertificate.s₀
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem leftOne (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowerM (6*S+shiftB j+(-1)) j S := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_leftOne (by decide +kernel)
def expr_leftHalf : E := PascalCertificate.lowerM (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-1/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem leftHalf (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowerM (6*S+shiftB j+(-1/2)) j S := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_leftHalf (by decide +kernel)
def expr_rightZero : E := -(PascalCertificate.upperM (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(0)) PascalCertificate.j₀ PascalCertificate.s₀)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem rightZero (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    upperM (6*S+shiftB j+(0)) j S < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_rightZero (by decide +kernel)
def expr_rightHalf : E := -(PascalCertificate.upperM (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (1/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem rightHalf (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    upperM (6*S+shiftB j+(1/2)) j S < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_rightHalf (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal

def twicePivot (j : ℕ) := 12*2^j+7*j+9*j.choose 2
def pivot (j : ℕ) := (twicePivot j-49)/2

theorem pivot_ge (j : ℕ) (hj : 52 ≤ j) : 151 ≤ pivot j ∧ j ≤ pivot j := by
  unfold pivot twicePivot;omega

theorem pivot_sides (j : ℕ) (hj : 52 ≤ j) :
    ((pivot j:ℕ):ℚ) = 6*(2:ℚ)^j+shiftB j-1 ∨
    ((pivot j:ℕ):ℚ) = 6*(2:ℚ)^j+shiftB j-1/2 := by
  have hh := Nat.choose_succ_right_eq j 1
  simp only [Nat.reduceAdd,Nat.choose_one_right] at hh
  have bin : (j.choose 2:ℚ)*2=(j:ℚ)*(j-1) := by
    have h := congrArg (fun x:ℕ => (x:ℚ)) hh
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one] using h
  have hbig : 49 ≤ twicePivot j := by unfold twicePivot;omega
  have hcases : 2*pivot j+50=twicePivot j ∨ 2*pivot j+49=twicePivot j := by unfold pivot;omega
  have eq : (twicePivot j:ℚ)=12*(2:ℚ)^j+2*shiftB j+48 := by
    unfold twicePivot shiftB;push_cast;linarith
  rcases hcases with h|h
  · left
    have h' : (2:ℚ)*pivot j+50=twicePivot j := by exact_mod_cast h
    linarith
  · right
    have h' : (2:ℚ)*pivot j+49=twicePivot j := by exact_mod_cast h
    linarith

theorem pivot_signs (j : ℕ) (hj : 52 ≤ j) :
    0 < gap (pivot j) j ∧ upperGap (pivot j+1) j < 0 := by
  let S := (2:ℚ)^j
  have hS : 0 < S := by dsimp [S];positivity
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs := need_le j hj
  have hm := (pivot_ge j hj).1
  have pos := (bounded_gap (pivot j) j hm).1
  have neg := (bounded_gap (pivot j+1) j (by omega)).2
  have hf (n : ℕ) (hn : 151 ≤ n) : 0 < factorM n S := by
    have hnp : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold factorM;positivity
  have x : 0 < lowerM (pivot j) j S ∧ upperM (pivot j+1:ℕ) j S < 0 := by
    rcases pivot_sides j hj with h|h
    · rw [Nat.cast_add,Nat.cast_one,h]
      rw [show 6*(2:ℚ)^j+shiftB j-1+1=6*(2:ℚ)^j+shiftB j+0 by ring]
      exact ⟨by simpa only [sub_eq_add_neg] using leftOne j S hj' hs,rightZero j S hj' hs⟩
    · rw [Nat.cast_add,Nat.cast_one,h]
      rw [show 6*(2:ℚ)^j+shiftB j-1/2+1=6*(2:ℚ)^j+shiftB j+1/2 by ring]
      exact ⟨by convert leftHalf j S hj' hs using 2 <;> dsimp [S] <;> ring,rightHalf j S hj' hs⟩
  constructor
  · by_contra! nh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg nh (hf _ hm).le)) (x.1.trans_le pos)
  · by_contra! nh
    exact (not_lt_of_ge (mul_nonneg nh (hf _ (by omega)).le)) (neg.trans_lt x.2)

theorem separated_by (m J M : ℕ) (hm : 151 ≤ m) (hM : 151 ≤ M) (hJ : 1 ≤ J)
    (hp : 0 < gap M J) (hn : upperGap (M+1) J < 0) : 0 < gap m J ∨ upperGap m J < 0 := by
  by_cases h : m ≤ M
  · exact Or.inl (hp.trans_le (gaps_antitone m M J hm h hJ).1)
  · exact Or.inr (((gaps_antitone (M+1) m J (by omega) (by omega) hJ).2).trans_lt hn)
end PascalDiagonal

namespace PascalDiagonal

def unit : ℕ := 2^216
def cap : ℕ := 216

def steps (m c J : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,2*unit)
  | k+1 =>
    let j := cap-(k+1)
    let p := steps m c J k
    let n := (m+c-2*j)*(m+c-(2*j+1))
    let d := (2*m-j)*(m+j+1-c)
    let inc := if J ≤ j then unit else 0
    (inc + p.1*n/d,inc + p.2*n/d+1)

def initialNum (m c : ℕ) : ℕ := match c with
  | 1 => m
  | 2 => m*(m-1)
  | _ => m*(m-2)*(m-1)

def initialDen (m c : ℕ) : ℕ := match c with
  | 1 => m+1
  | 2 => (m+1)*(m+2)
  | _ => (m+1)*(m+2)*(m+3)

def evalTail (m c J : ℕ) : ℕ × ℕ :=
  let p := steps m c J cap
  (p.1*initialNum m c/initialDen m c,p.2*initialNum m c/initialDen m c+1)

def posCert (m J : ℕ) : Bool :=
  let t := evalTail m 1 J
  let a := evalTail m 2 1
  let b := evalTail m 3 1
  decide ((2*a.2+b.2+t.2)*(m+1) < (3*m+1)*unit)

def negCert (m J : ℕ) : Bool :=
  let t := evalTail m 1 J
  let a := evalTail m 2 1
  let b := evalTail m 3 1
  decide ((3*m+1)*unit*m^5+(m+1)*unit < (2*a.1+b.1+t.1)*(m+1)*m^5)

end PascalDiagonal

namespace PascalDiagonal

theorem round_nat (p n d : ℕ) (hd : 0 < d) :
    ((p*n/d:ℕ):ℚ) ≤ (p:ℚ)*(n/d) ∧ (p:ℚ)*(n/d) ≤ ((p*n/d:ℕ):ℚ)+1 := by
  have hh : (0:ℚ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hh).mpr;exact_mod_cast Nat.div_mul_le_self (p*n) d
  · apply (div_le_iff₀ hh).mpr
    have hs := (Nat.lt_mul_div_succ (p*n) hd).le
    rw [Nat.mul_comm d] at hs
    exact_mod_cast hs

theorem step_enclosure (m c J k : ℕ) (hm : 151 ≤ m) (hc : c ≤ 3) (hk : k ≤ cap) :
    ((steps m c J k).1:ℚ)*q m c (cap-k) ≤ (unit:ℚ)*tail m c (max J (cap-k)) ∧
    (unit:ℚ)*tail m c (max J (cap-k)) ≤ ((steps m c J k).2:ℚ)*q m c (cap-k) := by
  induction k with
  | zero =>
    simp only [steps,Nat.cast_zero,zero_mul,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · exact mul_nonneg (by positivity) (tail_nonneg _ _ _)
    · have le := tail_mono_in_j m c (by omega) (le_max_right J cap)
      have he := tail_le_double m c cap (by omega) hc (by decide)
      calc
        _ ≤ (unit:ℚ)*(2*q m c cap) := mul_le_mul_of_nonneg_left (le.trans he) (by positivity)
        _ = _ := by ring
  | succ k ih =>
    let j := cap-(k+1)
    let n := (m+c-2*j)*(m+c-(2*j+1))
    let d := (2*m-j)*(m+j+1-c)
    let L := (steps m c J k).1
    let H := (steps m c J k).2
    have hj : j+1=cap-k := by dsimp [j];omega
    have hjb : j ≤ 216 := by dsimp [j,cap];omega
    have hdp : 0 < d := by dsimp [d];apply Nat.mul_pos <;> omega
    have hs : ratio m c j = (n:ℚ)/d := by
      dsimp [ratio,n,d];push_cast;ring
    have hqn : q m c (cap-k) = q m c j*((n:ℚ)/d) := by
      rw [←hj,q_step _ _ _ (by omega) (by omega),hs]
    have hh := ih (by omega)
    change (L:ℚ)*_ ≤ _ ∧ _ ≤ (H:ℚ)*_ at hh
    rw [hqn,←hj] at hh
    have rl := mul_le_mul_of_nonneg_right (round_nat L n d hdp).1 (q_nonneg m c j)
    have rh := mul_le_mul_of_nonneg_right (round_nat H n d hdp).2 (q_nonneg m c j)
    change (((if J ≤ j then unit else 0)+L*n/d:ℕ):ℚ)*q m c j ≤ _ ∧
      _ ≤ (((if J ≤ j then unit else 0)+H*n/d+1:ℕ):ℚ)*q m c j
    change _ ≤ (unit:ℚ)*tail m c (max J j) ∧ (unit:ℚ)*tail m c (max J j) ≤ _
    by_cases hle : J ≤ j
    · simp only [if_pos hle,max_eq_right hle,Nat.cast_add,Nat.cast_one]
      rw [max_eq_right (by omega : J ≤ j+1)] at hh
      rw [tail_step m c j (by omega),mul_add]
      constructor <;> linarith [hh.1,hh.2]
    · have hjm : j+1 ≤ J := by omega
      simp only [if_neg hle,zero_add,Nat.cast_add,Nat.cast_one,max_eq_left (by omega : j ≤ J)]
      rw [max_eq_left hjm] at hh
      constructor <;> linarith [hh.1,hh.2]

theorem numerator_seed (m c : ℕ) (hm : 151 ≤ m) (hc : c=1 ∨ c=2 ∨ c=3) :
    0 < initialDen m c ∧ q m c 0=(initialNum m c:ℚ)/initialDen m c := by
  rcases hc with rfl|rfl|rfl
  all_goals constructor
  case inl.left => change 0 < m+1;omega
  case inr.inl.left => change 0 < (m+1)*(m+2);positivity
  case inr.inr.left => change 0 < (m+1)*(m+2)*(m+3);positivity
  · rw [seed_1_0 _ hm];simp [initialNum,initialDen]
  · rw [seed_2_0 _ hm];simp [initialNum,initialDen,Nat.cast_sub (show 1 ≤ m by omega)]
  · rw [seed_3_0 _ hm];simp [initialNum,initialDen,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show 2 ≤ m by omega)]

theorem enclosed (m c J : ℕ) (hm : 151 ≤ m) (hc : c=1 ∨ c=2 ∨ c=3) :
    ((evalTail m c J).1:ℚ) ≤ (unit:ℚ)*tail m c J ∧ (unit:ℚ)*tail m c J ≤ ((evalTail m c J).2:ℚ) := by
  have e := step_enclosure m c J cap hm (by omega) le_rfl
  simp only [Nat.sub_self,Nat.max_zero] at e
  obtain ⟨hd,hs⟩ := numerator_seed m c hm hc
  rw [hs] at e
  have rl := round_nat (steps m c J cap).1 (initialNum m c) (initialDen m c) hd
  have rh := round_nat (steps m c J cap).2 (initialNum m c) (initialDen m c) hd
  exact ⟨rl.1.trans e.1,e.2.trans (by simpa only [evalTail,Nat.cast_add,Nat.cast_one] using rh.2)⟩

theorem sign_pos (m J : ℕ) (hm : 151 ≤ m) (h : posCert m J=true) : 0 < gap m J := by
  have hh := of_decide_eq_true h
  have hq : (2*((evalTail m 2 1).2:ℚ)+(evalTail m 3 1).2+(evalTail m 1 J).2)*(m+1) <
      (3*m+1)*(unit:ℚ) := by exact_mod_cast hh
  have u₁ := (enclosed m 1 J hm (by decide)).2
  have u₂ := (enclosed m 2 1 hm (by decide)).2
  have u₃ := (enclosed m 3 1 hm (by decide)).2
  have H : (unit:ℚ)*(2*tail m 2 1+tail m 3 1+tail m 1 J) <
      (3*(m:ℚ)+1)*unit/(m+1) := by
    apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity)).mpr hq)
    linarith
  have hun : (0:ℚ) < unit := by norm_num [unit]
  unfold gap base
  rw [show (3*(m:ℚ)+1)*unit/(m+1)=(unit:ℚ)*((3*m+1)/(m+1)) by ring] at H
  have hpos := (mul_lt_mul_iff_right₀ hun).mp H
  have id : (3*(m:ℚ)+1)/(m+1) = 1+2*m/(m+1) := by field_simp;ring
  linarith

theorem sign_neg (m J : ℕ) (hm : 151 ≤ m) (h : negCert m J=true) : upperGap m J < 0 := by
  have hh := of_decide_eq_true h
  have hq : (3*(m:ℚ)+1)*unit*m^5+(m+1)*unit <
      (2*((evalTail m 2 1).1:ℚ)+(evalTail m 3 1).1+(evalTail m 1 J).1)*(m+1)*m^5 := by exact_mod_cast hh
  have u₁ := (enclosed m 1 J hm (by decide)).1
  have u₂ := (enclosed m 2 1 hm (by decide)).1
  have u₃ := (enclosed m 3 1 hm (by decide)).1
  have hm' : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hun : (0:ℚ) < unit := by norm_num [unit]
  have hl : (2*((evalTail m 2 1).1:ℚ)+(evalTail m 3 1).1+(evalTail m 1 J).1) ≤
      (2*tail m 2 1+tail m 3 1+tail m 1 J)*unit := by linarith
  have hfull := hq.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (m:ℚ)+1)) (by positivity))
  unfold upperGap gap base
  apply (mul_lt_mul_iff_left₀ (show 0 < (unit:ℚ)*(m+1)*m^5 by positivity)).mp
  rw [zero_mul]
  convert sub_neg.mpr hfull using 1 <;> field_simp (disch := positivity) <;> ring

end PascalDiagonal

open Finset
namespace PascalDiagonal

theorem zero_seed (m : ℕ) : q m 0 0 = 1 := by simpa [starts] using q_start m 0 (Nat.zero_le m)

theorem zero_mono (m J : ℕ) (hm : 151 ≤ m) : tail m 0 J ≤ tail (m+1) 0 J := by
  apply tail_mono_height;intro i
  have h : q m 0 0 ≤ q (m+1) 0 0 := by rw [zero_seed,zero_seed]
  simpa using q_mono_from m 0 0 (by omega) (by omega) (by omega) h (J+i)

theorem zero_ratio_half (m j : ℕ) (hm : 151 ≤ m) : ratio m 0 j ≤ 1/2 := by
  by_cases h : m ≤ 2*j+1
  · rw [ratio_outside _ _ _ (by omega)];norm_num
  rw [ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast;norm_num only [Nat.cast_zero,add_zero,sub_zero]
  have hden : (0:ℚ) < 2*m-j := sub_pos.mpr (by exact_mod_cast (show j < 2*m by omega))
  have hpos : (0:ℚ) ≤ j := by positivity
  have hj : (2:ℚ)*j+1 ≤ m := by exact_mod_cast (show 2*j+1 ≤ m by omega)
  calc
    _ ≤ (1/2:ℚ)*1 := by
      apply mul_le_mul
      · apply (div_le_iff₀ hden).mpr;linarith
      · apply (div_le_iff₀ (by positivity)).mpr;linarith
      · apply div_nonneg _ (by positivity);linarith
      · norm_num
    _ = _ := by norm_num

theorem scale_zero_le (m j : ℕ) (hm : 151 ≤ m) : scaled m 0 j ≤ 1 := by
  induction j with
  | zero => simp [scaled,zero_seed]
  | succ j ih =>
    rw [scaled_step _ _ _ (by omega) (by omega)]
    have h := zero_ratio_half m j hm
    calc
      _ ≤ scaled m 0 j * 1 := mul_le_mul_of_nonneg_left (by linarith) (scaled_nonneg _ _ _)
      _ ≤ _ := by simpa using ih

theorem scale_zero_lower (m j : ℕ) (hm : 151 ≤ m) :
    (m:ℚ)-5*(j:ℚ)*(j+1) ≤ m*scaled m 0 j := by
  induction j with
  | zero => simp [scaled,zero_seed]
  | succ j ih =>
    by_cases h : 2*j+12 ≤ m
    · have hs := scaled_far m 0 j hm (by decide) h
      simp only [Nat.cast_zero] at hs
      have hj : (0:ℚ) ≤ j := by positivity
      have hmj : (2:ℚ)*j+12 ≤ m := by exact_mod_cast h
      have hmp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
      have denp : 0 < den m 0 j := by unfold den;apply mul_pos <;> linarith
      have hd : (m:ℚ)^2 ≤ den m 0 j := by
        unfold den
        nlinarith [mul_nonneg (show (0:ℚ) ≤ m-j by linarith) (show (0:ℚ) ≤ m+j by positivity),
          mul_nonneg (show (0:ℚ) ≤ m-j by linarith) (show (0:ℚ) ≤ m by positivity)]
      have gapD : den m 0 j-num m 0 j ≤ (9*(j:ℚ)+4)*m := by
        unfold den num;nlinarith [sq_nonneg (j:ℚ)]
      have dn : 0 ≤ den m 0 j-num m 0 j := by
        unfold den num;nlinarith [mul_nonneg hj (show (0:ℚ) ≤ m-j by linarith)]
      have hq := mul_le_mul_of_nonneg_right (scale_zero_le m j hm) dn
      have ht : (scaled m 0 j-scaled m 0 (j+1))*den m 0 j ≤ (9*(j:ℚ)+4)*m := by
        linarith only [hs,hq,gapD]
      have hx : (scaled m 0 j-scaled m 0 (j+1))*m ≤ 9*(j:ℚ)+4 := by
        apply le_of_mul_le_mul_right _ denp
        have hp := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℚ) ≤ 9*j+4)
        nlinarith only [mul_le_mul_of_nonneg_right ht hmp.le,hp]
      push_cast;linarith
    · have hsmall : m ≤ 5*(j+1)*(j+1+1) := by
        by_cases hj : j ≤ 2
        · omega
        · nlinarith [show 2*j+12 > m by omega]
      have hq' : (m:ℚ) ≤ 5*(j+1:ℕ)*(j+1+1:ℕ) := by exact_mod_cast hsmall
      have hnon := mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (scaled_nonneg m 0 (j+1))
      push_cast at *;linarith

theorem zero_eval (m J : ℕ) (hm : 151 ≤ m) :
    ((steps m 0 J cap).1:ℚ) ≤ (unit:ℚ)*tail m 0 J ∧ (unit:ℚ)*tail m 0 J ≤ ((steps m 0 J cap).2:ℚ) := by
  simpa [zero_seed] using step_enclosure m 0 J cap hm (by decide) le_rfl

theorem zero_tail_bounds (m j : ℕ) (hm : 151 ≤ m) :
    2*m-10*((j:ℚ)^2+3*j+4) ≤ (m:ℚ)*scaledTail m 0 j ∧ scaledTail m 0 j ≤ 2 := by
  by_cases hj : 2*m < j
  · simp only [scaledTail,tail_zero m 0 j (by omega) hj,mul_zero]
    have h : (2:ℚ)*m < j := by exact_mod_cast hj
    constructor <;> nlinarith [sq_nonneg (j:ℚ),Nat.cast_nonneg (α:=ℚ) j]
  · obtain ⟨a,b⟩ := zero_tail_bounds m (j+1) hm
    push_cast at a
    rw [scaledTail_step m 0 j (by omega)]
    have hh := scale_zero_lower m j hm
    have hh' := scale_zero_le m j hm
    constructor <;> linarith
termination_by 2*m+1-j
decreasing_by omega

end PascalDiagonal

/-! Spacing between successive staircase crossings. -/
open Finset
open scoped Nat
namespace PascalDiagonal

def crossAt (b A e i : ℕ) := ((i+1)*b-e) ⌈/⌉ A

theorem cross_iff (b A e i j : ℕ) (hA : 0 < A) :
    crossAt b A e i ≤ j ↔ (i+1)*b ≤ e+A*j := by
  rw [crossAt,ceilDiv_le_iff_le_mul hA];omega

theorem cross_pos (b A e i : ℕ) (hA : 0 < A) (he : e < b) :
    0 < crossAt b A e i := by
  by_contra! h
  have hh := (cross_iff b A e i 0 hA).mp h
  rw [Nat.add_mul,one_mul] at hh;omega

theorem cross_step (b A e i : ℕ) (hA : 0 < A) (he : e < b) :
    crossAt b A e i+b/A ≤ crossAt b A e (i+1) ∧
    crossAt b A e (i+1) ≤ crossAt b A e i+b/A+1 := by
  let X := crossAt b A e i
  let Y := crossAt b A e (i+1)
  have hx : (i+1)*b ≤ e+A*X := (cross_iff _ _ _ _ _ hA).mp le_rfl
  have hy : (i+1+1)*b ≤ e+A*Y := (cross_iff _ _ _ _ _ hA).mp le_rfl
  have hxp : 0 < X := cross_pos _ _ _ _ hA he
  have hprev : e+A*(X-1) < (i+1)*b := by
    by_contra! h;have := (cross_iff _ _ _ _ _ hA).mpr h;change X ≤ X-1 at this;omega
  have ht : e+A*(X-1)+A=e+A*X := by
    rw [Nat.add_assoc,←Nat.mul_succ,show (X-1).succ=X by omega]
  have hlow := Nat.div_mul_le_self b A
  have hhigh := Nat.lt_mul_div_succ b hA
  change X+b/A ≤ Y ∧ Y ≤ X+b/A+1
  constructor
  · apply Nat.le_of_lt_succ
    apply (Nat.mul_lt_mul_left hA).mp
    rw [Nat.mul_add,Nat.mul_succ]
    rw [Nat.add_mul,one_mul] at hy
    nlinarith [hprev]
  · apply (cross_iff _ _ _ _ _ hA).mpr
    rw [Nat.add_mul (i+1),one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_add,Nat.mul_one] at hhigh
    nlinarith

theorem cross_first (b A e : ℕ) (hA : 0 < A) :
    crossAt b A e 0 ≤ b/A+1 := by
  rw [cross_iff _ _ _ _ _ hA]
  have h := Nat.lt_mul_div_succ b hA
  simp;omega

theorem cross_summary (b A e : ℕ) (hA : 0 < A) (he : e < b) (hsmall : 4*A < b) :
    let J := crossAt b A e 0
    let K := crossAt b A e 1
    let L := crossAt b A e 2
    1 ≤ J ∧ 4 ≤ b/A ∧ J ≤ b/A+1 ∧ J+b/A ≤ K ∧ K ≤ J+b/A+1 ∧
      K+b/A ≤ L ∧ L ≤ K+b/A+1 := by
  have hs : 4 ≤ b/A := (Nat.le_div_iff_mul_le hA).mpr (by omega)
  exact ⟨cross_pos _ _ _ 0 hA he,hs,cross_first _ _ _ hA,(cross_step _ _ _ 0 hA he).1,
    (cross_step _ _ _ 0 hA he).2,(cross_step _ _ _ 1 hA he).1,(cross_step _ _ _ 1 hA he).2⟩

end PascalDiagonal

open Finset
namespace PascalDiagonal

def cell (m i j : ℕ) : ℚ := ((2*m-j).choose (m+j-1+i):ℚ)/central m
def layer (m i J : ℕ) := ∑ j ∈ range (2*m+1), if J ≤ j then cell m i j else 0

theorem cell_nonneg (m i j : ℕ) : 0 ≤ cell m i j := by unfold cell;positivity

theorem cell_zero (m i j : ℕ) (hm : 151 ≤ m) (hj : 2*m < j) : cell m i j = 0 := by
  simp [cell,Nat.sub_eq_zero_of_le hj.le,Nat.choose_eq_zero_of_lt (show 0 < m+j-1+i by omega)]

theorem cell_next_le (m i j : ℕ) (hm : 151 ≤ m) (hi : 1 ≤ i) :
    cell m (i+1) j ≤ cell m i j := by
  unfold cell;gcongr
  let k := m+j-1+i
  have hs := Nat.choose_succ_right_eq (2*m-j) k
  have h : (2*m-j)-k ≤ k+1 := by dsimp [k];omega
  have ht := Nat.mul_le_mul_left ((2*m-j).choose k) h
  rw [← hs] at ht
  simpa [k,Nat.add_assoc] using Nat.le_of_mul_le_mul_right ht (by omega)

theorem cell_at_one (m j : ℕ) (hm : 151 ≤ m) : cell m 1 j = q m 0 j := by
  simp only [cell,q,Nat.sub_zero,show m+j-1+1=m+j by omega]

theorem cell_le_zero_row (m i j : ℕ) (hm : 151 ≤ m) (hi : 1 ≤ i) :
    cell m i j ≤ q m 0 j := by
  induction i,hi using Nat.le_induction with
  | base => exact (cell_at_one m j hm).le
  | succ i hi ih => exact (cell_next_le m i j hm hi).trans ih

theorem layer_0 (m J : ℕ) (hm : 151 ≤ m) : layer m 0 J = tail m 1 J := by
  rw [←filter_tail _ _ _ (by omega)];rfl

theorem layer_1 (m J : ℕ) (hm : 151 ≤ m) : layer m 1 J = tail m 0 J := by
  rw [←filter_tail _ _ _ (by omega)];simp only [layer,cell_at_one _ _ hm]

theorem layer_le (m i J : ℕ) (hm : 151 ≤ m) (hi : 1 ≤ i) :
    layer m i J ≤ tail m 0 J := by
  rw [←filter_tail _ _ _ (by omega)]
  apply sum_le_sum;intro j hj
  split <;> simp_all [cell_le_zero_row m i j hm hi]

theorem layer_nonneg (m i J : ℕ) : 0 ≤ layer m i J := by
  apply sum_nonneg;intro j hj;split <;> simp [cell_nonneg]

theorem layer_step (m i J : ℕ) (hm : 151 ≤ m) :
    layer m i J = cell m i J+layer m i (J+1) := by
  have term (j : ℕ) : (if J ≤ j then cell m i j else 0) =
      (if j=J then cell m i J else 0)+(if J+1 ≤ j then cell m i j else 0) := by
    by_cases he : j=J
    · subst j;simp
    by_cases hl : J < j
    · simp [he,hl.le,show J+1 ≤ j by omega]
    · simp [he,show ¬J ≤ j by omega,show ¬J+1 ≤ j by omega]
  unfold layer
  simp only [term,sum_add_distrib]
  by_cases hb : J < 2*m+1
  · simp [hb]
  · simp [hb,cell_zero _ _ _ hm (by omega : 2*m < J)]

theorem zero_tail_contract (m J d : ℕ) (hm : 151 ≤ m) :
    tail m 0 (J+d)*(2:ℚ)^d ≤ tail m 0 J := by
  have succ (j : ℕ) : tail m 0 (j+1)*2 ≤ tail m 0 j := by
    unfold tail;rw [sum_mul]
    apply sum_le_sum;intro i hi
    rw [show j+1+i=(j+i)+1 by omega,q_step _ _ _ (by omega) (by omega)]
    have := mul_le_mul_of_nonneg_left (zero_ratio_half m (j+i) hm) (q_nonneg m 0 (j+i))
    linarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,pow_succ']
    calc
      _ = (tail m 0 ((J+d)+1)*2)*2^d := by ring
      _ ≤ tail m 0 (J+d)*2^d := mul_le_mul_of_nonneg_right (succ _) (by positivity)
      _ ≤ _ := ih

theorem rest_bound (m : ℕ) (hm : 151 ≤ m) (X : ℕ → ℕ) (hx : ∀ i,X i+4 ≤ X (i+1))
    (s n : ℕ) (hs : 1 ≤ s) :
    (∑ i ∈ range n,layer m (s+i) (X (s+i))) ≤ (16/15:ℚ)*tail m 0 (X s) := by
  induction n generalizing s with
  | zero => simp [mul_nonneg (by norm_num : (0:ℚ) ≤ 16/15) (tail_nonneg m 0 (X s))]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    have er : (∑ i ∈ range n,layer m (s+(i+1)) (X (s+(i+1)))) =
        ∑ i ∈ range n,layer m ((s+1)+i) (X ((s+1)+i)) := by
      apply sum_congr rfl;intro i hi;rw [show s+(i+1)=s+1+i by omega]
    rw [er]
    have hh := ih (s+1) (by omega)
    have ht := tail_mono_in_j m 0 (by omega) (hx s)
    have hc := zero_tail_contract m (X s) 4 hm
    norm_num only [Nat.reducePow, OfNat.ofNat] at hc
    linarith [layer_le m s (X s) hm hs]

end PascalDiagonal

/-! The exact tilted cut on the original entries. -/
open Finset OMA.S_mse_4815847
namespace PascalDiagonal

def tilt (b A : ℕ) (p : ℕ × ℕ) : ℤ := ((b:ℤ)+A)*p.1+(b:ℤ)*p.2
def startScore (m b A : ℕ) : ℤ := (b:ℤ)*(3*(m:ℤ)-2)+(A:ℤ)*(2*m)
def countCells (b A e j : ℕ) := (e+A*j)/b
def stairRow (m b A e r : ℕ) := 3*m-2-r+countCells b A e (2*m-r)
def totalLayers (m b A e : ℕ) := ∑ i ∈ range (2*m+1),layer m i (crossAt b A e i)

theorem countCells_le (b A e j : ℕ) (hA : A ≤ b) (he : e < b) : countCells b A e j ≤ j := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
  rw [Nat.succ_mul];nlinarith only [Nat.mul_le_mul_right j hA,he]

theorem score_row (m b A e r k : ℕ) (hm : 151 ≤ m) (hb : 0 < b) (hr : r ≤ 2*m) :
    tilt b A (r,k) ≤ startScore m b A+e ↔ k ≤ stairRow m b A e r := by
  unfold stairRow countCells
  rw [←Nat.mul_add_div hb,Nat.le_div_iff_mul_le hb]
  have hc : ((k*b:ℕ):ℤ) ≤ (((b*(3*m-2-r)+(e+A*(2*m-r))):ℕ):ℤ) ↔
      k*b ≤ b*(3*m-2-r)+(e+A*(2*m-r)) := by norm_cast
  rw [←hc];unfold tilt startScore
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr,Nat.cast_sub (show r ≤ 3*m-2 by omega),
    Nat.cast_sub (show 2 ≤ 3*m by omega),Nat.cast_ofNat]
  constructor <;> intro h <;> linarith

theorem prefix_add_cells (r h t : ℕ) :
    pref r (h+t) = pref r h + ∑ i ∈ range t,(r.choose (h+1+i):ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,pref_succ,ih,sum_range_succ]
    rw [show h+t+1=h+1+t by omega];ring

theorem layer_sum (m b A e : ℕ) (hm : 151 ≤ m) (hA : 0 < A) (hAb : A ≤ b) (he : e < b) :
    ((∑ r ∈ range (2*m+1), ∑ i ∈ range (countCells b A e (2*m-r)),
      (r.choose (3*m-2-r+1+i):ℤ)):ℚ) = totalLayers m b A e * central m := by
  have hc : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
  push_cast
  rw [←sum_range_reflect (fun r => ∑ i ∈ range (countCells b A e (2*m-r)),
    (r.choose (3*m-2-r+1+i):ℚ)) (2*m+1)]
  unfold totalLayers layer
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j hj
  have hjb : j ≤ 2*m := by simpa using hj
  simp only [Nat.add_sub_cancel]
  have hx : 2*m-(2*m-j)=j := by omega
  have hk : 3*m-2-(2*m-j)+1=m+j-1 := by omega
  rw [hx,hk,sum_mul]
  have hcount := countCells_le b A e j hAb he
  have eq (i : ℕ) : crossAt b A e i ≤ j ↔ i < countCells b A e j := by
    rw [cross_iff _ _ _ _ _ hA];unfold countCells
    exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).symm
  simp only [eq,ite_mul,zero_mul,cell,div_mul_cancel₀ _ hc]
  rw [←sum_filter]
  have hfin : (range (2*m+1)).filter (fun i => i < countCells b A e j) = range (countCells b A e j) := by
    ext i;simp;omega
  rw [hfin]

theorem end_small_wide (m : ℕ) (hm : 151 ≤ m) (e : ℤ) (he : e ≤ 5*m+5) :
    (e:ℚ)/central m ≤ 1/(m:ℚ)^5 := by
  have h (k : ℕ) : (5*(k+151)+5)*(k+151)^5 ≤ 2^(k+151) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+151=(k+151)+1 by omega,pow_succ 2 (k+151)]
      calc
        _ ≤ ((5*(k+151)+5)*(k+151)^5)*2 := by ring_nf;omega
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have hh := h (m-151)
  rw [Nat.sub_add_cancel hm] at hh
  have hle := le_trans hh (central_lower m)
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_div_iff₀ hc (pow_pos hmp 5)).mpr
  have hh' : ((5:ℚ)*m+5)*m^5 ≤ central m := by exact_mod_cast hle
  have he' : (e:ℚ) ≤ 5*m+5 := by exact_mod_cast he
  simpa using (mul_le_mul_of_nonneg_right he' (pow_nonneg hmp.le 5)).trans hh'

theorem stair_change (m b A e : ℕ) (hm : 151 ≤ m) (hA : 0 < A) (hAb : A ≤ b) (he : e < b) :
    ∃ E : ℤ, 0 ≤ E ∧ E ≤ 2*m+1 ∧
    mass (2*m) (fun p => tilt b A p ≤ startScore m b A+e) =
      mass (2*m) (low (3*(m:ℤ)-1) (-1)) +
      (∑ r ∈ range (2*m+1),∑ i ∈ range (countCells b A e (2*m-r)),(r.choose (3*m-2-r+1+i):ℤ))-E := by
  let n := 2*m
  let h := 3*m-2
  let S := stairRow m b A e
  let D := boundRow h (-1)
  have d (r : ℕ) : D r=h-r := by simp [D,boundRow,show ¬(r:ℤ) ≤ -1 by omega]
  have ht (r : ℕ) : D r ≤ S r := by rw [d];dsimp [S,stairRow,h];omega
  have hend : ends n D ≤ ends n S := by
    unfold ends;apply sum_le_sum;intro r hr
    split_ifs <;> first | omega | (have := ht r;omega)
  have hbD := ends_bounds n D
  have hbS := ends_bounds n S
  refine ⟨ends n S-ends n D,by omega,by dsimp [n] at *;omega,?_⟩
  have hd := diag_mass n h (-1) (by dsimp [n,h];omega)
  have hv : (h:ℤ)+1=3*(m:ℤ)-1 := by dsimp [h];omega
  rw [hv] at hd
  simp only [show ∀ r : ℕ,¬(r:ℤ) ≤ -1 by intro;omega,if_false,sum_const_zero,add_zero] at hd
  change mass n (low _ _) = _ - ends n D at hd
  rw [rowwise (2*m) _ S (by intro r hr k hk;exact score_row _ _ _ _ _ _ hm (by omega) hr)]
  simp only [rowPref_eq,sum_sub_distrib]
  have heq (r : ℕ) : pref r (S r)=pref r (h-r)+
      ∑ i ∈ range (countCells b A e (2*m-r)),(r.choose (3*m-2-r+1+i):ℤ) := prefix_add_cells _ _ _
  simp only [heq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  change _ - ends n S = _
  rw [hd]
  dsimp only [n];push_cast;ring

theorem stair_deficit (m b A e : ℕ) (hm : 151 ≤ m) (hA : 0 < A) (hAb : A ≤ b) (he : e < b) :
    ∃ eps : ℚ, 0 ≤ eps ∧ eps ≤ 1/(m:ℚ)^5 ∧
      (((2:ℤ)^(2*m)-2*m-1-mass (2*m) (fun p => tilt b A p ≤ startScore m b A+e):ℤ):ℚ)/central m =
        base m-totalLayers m b A e+eps := by
  obtain ⟨s,hs0,hs1,hbase⟩ := diag_deficit m (2*m+1) (by omega)
  rw [tail_zero _ _ _ (by omega) (by omega),sub_zero] at hbase
  have hv : 2*(m:ℤ)-(2*m+1:ℕ) = -1 := by omega
  rw [hv] at hbase
  obtain ⟨t,ht0,ht1,hst⟩ := stair_change m b A e hm hA hAb he
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  refine ⟨((s+t:ℤ):ℚ)/central m,div_nonneg (by exact_mod_cast (show 0 ≤ s+t by omega)) hc.le,
    end_small_wide m hm (s+t) (by omega),?_⟩
  have hg := layer_sum m b A e hm hA hAb he
  rw [hst];push_cast at hbase hg ⊢
  field_simp [hc.ne'] at hbase ⊢
  linarith only [hbase,hg]

end PascalDiagonal

open Finset
namespace PascalDiagonal

def pairLow (m L : ℕ) := cell m 2 L+cell m 2 (L+1)
def colRatio (m j : ℕ) : ℚ := ((m-2*j:ℕ):ℚ)/(m+j+1:ℕ)

theorem cell_two (m j : ℕ) (hm : 151 ≤ m) :
    cell m 2 j=q m 0 j*colRatio m j := by
  have h := Nat.choose_succ_right_eq (2*m-j) (m+j)
  have hs : 2*m-j-(m+j)=m-2*j := by omega
  rw [hs] at h
  have h' := congrArg (fun x:ℕ => (x:ℚ)) h
  push_cast at h'
  have hc : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
  unfold cell q colRatio
  rw [show m+j-1+2=m+j+1 by omega,Nat.sub_zero]
  push_cast;field_simp;linear_combination h'

theorem col_mono (m j : ℕ) : colRatio m j ≤ colRatio (m+1) j := by
  by_cases h : m ≤ 2*j
  · simp only [colRatio,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    positivity
  · unfold colRatio
    simp only [Nat.cast_sub (show 2*j ≤ m by omega),Nat.cast_sub (show 2*j ≤ m+1 by omega),
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α:=ℚ) j]

theorem pair_mono (a b L : ℕ) (ha : 151 ≤ a) (hab : a ≤ b) : pairLow a L ≤ pairLow b L := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have h (j : ℕ) : cell b 2 j ≤ cell (b+1) 2 j := by
      rw [cell_two _ _ (by omega),cell_two _ _ (by omega)]
      have hq := q_mono_from b 0 0 (by omega) (by omega) (by omega)
        (by rw [zero_seed,zero_seed]) j
      simp only [Nat.zero_add] at hq
      exact mul_le_mul hq (col_mono _ _) (by unfold colRatio;positivity) (q_nonneg _ _ _)
    exact ih.trans (add_le_add (h L) (h (L+1)))

theorem zmono (a b j : ℕ) (ha : 151 ≤ a) (hab : a ≤ b) : tail a 0 j ≤ tail b 0 j := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => exact ih.trans (zero_mono _ _ (by omega))

structure ExtraSpec (m K L s : ℕ) (x : ℚ) : Prop where
  nonneg : 0 ≤ x
  all_le : x ≤ (16/15)*tail m 0 K
  loK : tail m 0 K ≤ x
  hiK : x ≤ tail m 0 K+(16/15)*tail m 0 L
  loL : tail m 0 K+pairLow m L ≤ x
  hiL : x ≤ tail m 0 K+tail m 0 L+(16/15)*tail m 0 (L+s)

def later (m : ℕ) (X : ℕ → ℕ) (s k : ℕ) := ∑ i ∈ range k,layer m (s+i) (X (s+i))
theorem later_succ (m : ℕ) (X : ℕ → ℕ) (s k : ℕ) :
    later m X s (k+1)=layer m s (X s)+later m X (s+1) k := by
  unfold later;rw [sum_range_succ',Nat.add_zero,add_comm]
  congr 1;apply sum_congr rfl;intro i hi;rw [show s+(i+1)=s+1+i by omega]

theorem extra_spec (m b A e : ℕ) (hm : 151 ≤ m) (hA : 0 < A) (he : e < b) (hAb : 4*A < b) :
    let X := crossAt b A e
    ∃ x : ℚ,totalLayers m b A e=tail m 1 (X 0)+x ∧ ExtraSpec m (X 1) (X 2) (b/A) x := by
  let X := crossAt b A e
  have hg : 4 ≤ b/A := (Nat.le_div_iff_mul_le hA).mpr hAb.le
  have hx (i : ℕ) : X i+4 ≤ X (i+1) := (Nat.add_le_add_left hg _).trans (cross_step b A e i hA he).1
  let x := later m X 1 (2*m)
  let y := later m X 2 (2*m-1)
  let z := later m X 3 (2*m-2)
  refine ⟨x,?_,?_⟩
  · have hh := later_succ m X 0 (2*m)
    rw [layer_0 _ _ hm] at hh
    simpa [totalLayers,x,later,X] using hh
  have xy : x = tail m 0 (X 1)+y := by
    dsimp only [x,y];conv_lhs => rw [show 2*m=(2*m-1)+1 by omega,later_succ,layer_1 _ _ hm]
  have yz : y = layer m 2 (X 2)+z := by
    dsimp only [y,z];conv_lhs => rw [show 2*m-1=(2*m-2)+1 by omega,later_succ]
  have hn (s k : ℕ) : 0 ≤ later m X s k := sum_nonneg (fun _ _ => layer_nonneg _ _ _)
  have hly := rest_bound m hm X hx 2 (2*m-1) (by decide)
  have hlz := rest_bound m hm X hx 3 (2*m-2) (by decide)
  change y ≤ _ at hly
  change z ≤ _ at hlz
  have hz' := tail_mono_in_j m 0 (by omega) (cross_step b A e 2 hA he).1
  have lp : pairLow m (X 2) ≤ layer m 2 (X 2) := by
    rw [layer_step _ _ (X 2) hm,layer_step _ _ (X 2+1) hm];unfold pairLow;linarith [layer_nonneg m 2 (X 2+1+1)]
  exact ⟨hn 1 _,rest_bound m hm X hx 1 _ (by decide),by linarith [hn 2 (2*m-1)],
    by linarith,by linarith [hn 3 (2*m-2)],by
      have hh := layer_le m 2 (X 2) hm (by decide)
      change tail m 0 (X 3) ≤ tail m 0 (X 2+b/A) at hz'
      linarith⟩
end PascalDiagonal

namespace PascalDiagonal

inductive Window where
  | far (start : ℕ)
  | two (k start : ℕ)
  | three (k l start : ℕ)

def winLow (m : ℕ) : Window → ℚ
  | .far _ => 0
  | .two k _ => tail m 0 k
  | .three k l _ => tail m 0 k+pairLow m l

def winHigh (m : ℕ) : Window → ℚ
  | .far h => (16/15)*tail m 0 h
  | .two k h => tail m 0 k+(16/15)*tail m 0 h
  | .three k l h => tail m 0 k+tail m 0 l+(16/15)*tail m 0 h

def away (m J : ℕ) (x : ℚ) := x < gap m J ∨ upperGap m J < x

theorem window_mono (a b : ℕ) (ha : 151 ≤ a) (hb : a ≤ b) (w : Window) :
    winLow a w ≤ winLow b w ∧ winHigh a w ≤ winHigh b w := by
  have hz (j : ℕ) := zmono a b j ha hb
  have wt (j : ℕ) := mul_le_mul_of_nonneg_left (hz j) (by norm_num : (0:ℚ) ≤ 16/15)
  cases w with
  | far h => exact ⟨le_rfl,wt h⟩
  | two k h => exact ⟨hz k,add_le_add (hz k) (wt h)⟩
  | three k l h => exact ⟨add_le_add (hz k) (pair_mono a b l ha hb),add_le_add (add_le_add (hz k) (hz l)) (wt h)⟩

theorem weighted_anti (m i j : ℕ) (h : i ≤ j) :
    (16/15:ℚ)*tail m 0 j ≤ (16/15)*tail m 0 i :=
  mul_le_mul_of_nonneg_left (tail_mono_in_j m 0 (by omega) h) (by norm_num)

theorem window_far (m k l s h : ℕ) (x : ℚ) (e : ExtraSpec m k l s x) (hh : h ≤ k) :
    winLow m (.far h) ≤ x ∧ x ≤ winHigh m (.far h) :=
  ⟨e.nonneg,e.all_le.trans (weighted_anti _ _ _ hh)⟩

theorem window_two (m k l s h : ℕ) (x : ℚ) (e : ExtraSpec m k l s x) (hh : h ≤ l) :
    winLow m (.two k h) ≤ x ∧ x ≤ winHigh m (.two k h) :=
  ⟨e.loK,e.hiK.trans (add_le_add le_rfl (weighted_anti m _ _ hh))⟩

theorem window_three (m k l s h : ℕ) (x : ℚ) (e : ExtraSpec m k l s x) (hh : h ≤ l+s) :
    winLow m (.three k l h) ≤ x ∧ x ≤ winHigh m (.three k l h) :=
  ⟨e.loL,e.hiL.trans (add_le_add le_rfl (weighted_anti m _ _ hh))⟩

theorem window_away (m J M : ℕ) (w : Window) (hm : 151 ≤ m) (hM : 151 ≤ M) (hJ : 1 ≤ J)
    (hp : winHigh M w < gap M J) (hn : upperGap (M+1) J < winLow (M+1) w)
    (x : ℚ) (hx : winLow m w ≤ x ∧ x ≤ winHigh m w) : away m J x := by
  by_cases h : m ≤ M
  · have hw := (window_mono _ _ hm h w).2
    exact Or.inl ((hx.2.trans hw).trans_lt (hp.trans_le (gaps_antitone _ _ _ hm h hJ).1))
  · have h' : M+1 ≤ m := by omega
    have hw := (window_mono _ _ (by omega) h' w).1
    exact Or.inr (((gaps_antitone _ _ _ (by omega) h' hJ).2).trans_lt (hn.trans_le (hw.trans hx.1)))

end PascalDiagonal

namespace PascalDiagonal

def zlo (m j : ℕ) := (steps m 0 j cap).1
def zhi (m j : ℕ) := (steps m 0 j cap).2
def pickLow (m j : ℕ) := (zlo m j-zhi m (j+1))*(m-2*j)/(m+j+1)

def loNum (m : ℕ) : Window → ℕ
  | .far _ => 0
  | .two k _ => zlo m k
  | .three k l _ => zlo m k+pickLow m l+pickLow m (l+1)

def hiNum (m : ℕ) : Window → ℕ
  | .far h => 16*zhi m h
  | .two k h => 15*zhi m k+16*zhi m h
  | .three k l h => 15*(zhi m k+zhi m l)+16*zhi m h

def plusCheck (m j : ℕ) (w : Window) : Bool :=
  let A := 2*(evalTail m 2 1).2+(evalTail m 3 1).2+(evalTail m 1 j).2
  decide ((15*A+hiNum m w)*(m+1) < 15*(3*m+1)*unit)

def minusCheck (m j : ℕ) (w : Window) : Bool :=
  let A := 2*(evalTail m 2 1).1+(evalTail m 3 1).1+(evalTail m 1 j).1
  decide ((3*m+1)*unit*m^5+(m+1)*unit < (A+loNum m w)*(m+1)*m^5)

theorem pickLow_ok (m j : ℕ) (hm : 151 ≤ m) : (pickLow m j:ℚ) ≤ (unit:ℚ)*cell m 2 j := by
  have u := (zero_eval m j hm).1
  have v := (zero_eval m (j+1) hm).2
  change (zlo m j:ℚ) ≤ _ at u;change _ ≤ (zhi m (j+1):ℚ) at v
  rw [tail_step m 0 j (by omega)] at u
  have d : ((zlo m j-zhi m (j+1):ℕ):ℚ) ≤ (unit:ℚ)*q m 0 j := by
    by_cases h : zhi m (j+1) ≤ zlo m j
    · rw [Nat.cast_sub h];linarith
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero];exact mul_nonneg (by positivity) (q_nonneg _ _ _)
  rw [cell_two _ _ hm,←mul_assoc]
  have h := (round_nat (zlo m j-zhi m (j+1)) (m-2*j) (m+j+1) (by omega)).1
  exact h.trans (mul_le_mul_of_nonneg_right d (by positivity))

theorem num_bounds (m : ℕ) (hm : 151 ≤ m) (w : Window) :
    (loNum m w:ℚ) ≤ (unit:ℚ)*winLow m w ∧ 15*(unit:ℚ)*winHigh m w ≤ (hiNum m w:ℚ) := by
  have lo (j : ℕ) : (zlo m j:ℚ) ≤ (unit:ℚ)*tail m 0 j := (zero_eval _ _ hm).1
  have hi (j : ℕ) : (unit:ℚ)*tail m 0 j ≤ (zhi m j:ℚ) := (zero_eval _ _ hm).2
  cases w with
  | far h => simp only [loNum,winLow,hiNum,winHigh,Nat.cast_zero,mul_zero,Nat.cast_mul,Nat.cast_ofNat];constructor <;> linarith [hi h]
  | two k h =>
    simp only [loNum,winLow,hiNum,winHigh,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨lo k,by linarith only [hi h,hi k]⟩
  | three k l h =>
    simp only [loNum,winLow,hiNum,winHigh,pairLow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨by linarith only [lo k,pickLow_ok m l hm,pickLow_ok m (l+1) hm],by linarith only [hi h,hi k,hi l]⟩

theorem plus_sound (m j : ℕ) (w : Window) (hm : 151 ≤ m) (h : plusCheck m j w=true) :
    winHigh m w < gap m j := by
  have hh := of_decide_eq_true h
  have hq : (15*(2*((evalTail m 2 1).2:ℚ)+(evalTail m 3 1).2+(evalTail m 1 j).2)+(hiNum m w))*(m+1) <
      15*(3*m+1)*(unit:ℚ) := by exact_mod_cast hh
  have u₁ := (enclosed m 1 j hm (by decide)).2
  have u₂ := (enclosed m 2 1 hm (by decide)).2
  have u₃ := (enclosed m 3 1 hm (by decide)).2
  let a := 2*tail m 2 1+tail m 3 1+tail m 1 j+winHigh m w
  have hs : 15*(unit:ℚ)*a < (15*(3*(m:ℚ)+1)*unit)/(m+1) := by
    apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity)).mpr hq)
    dsimp [a];linarith only [u₁,u₂,u₃,(num_bounds m hm w).2]
  have hun : (0:ℚ) < unit := by norm_num [unit]
  rw [show (15*(3*(m:ℚ)+1)*unit)/(m+1)=15*unit*((3*m+1)/(m+1)) by ring] at hs
  have hpos := (mul_lt_mul_iff_right₀ (show (0:ℚ) < 15*unit by positivity)).mp hs
  have hid : (3*(m:ℚ)+1)/(m+1)=1+2*m/(m+1) := by field_simp;ring
  dsimp [a] at hpos;unfold gap base;linarith

theorem minus_sound (m j : ℕ) (w : Window) (hm : 151 ≤ m) (h : minusCheck m j w=true) :
    upperGap m j < winLow m w := by
  have hh := of_decide_eq_true h
  have hq : (3*(m:ℚ)+1)*unit*m^5+(m+1)*unit <
    (2*((evalTail m 2 1).1:ℚ)+(evalTail m 3 1).1+(evalTail m 1 j).1+loNum m w)*(m+1)*m^5 := by exact_mod_cast hh
  have u₁ := (enclosed m 1 j hm (by decide)).1
  have u₂ := (enclosed m 2 1 hm (by decide)).1
  have u₃ := (enclosed m 3 1 hm (by decide)).1
  have hm' : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hun : (0:ℚ) < unit := by norm_num [unit]
  have hl : (2*((evalTail m 2 1).1:ℚ)+(evalTail m 3 1).1+(evalTail m 1 j).1+loNum m w) ≤
      (2*tail m 2 1+tail m 3 1+tail m 1 j+winLow m w)*unit := by linarith [u₁,u₂,u₃,(num_bounds m hm w).1]
  have hfull := hq.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (m:ℚ)+1)) (by positivity))
  unfold upperGap gap base
  apply (mul_lt_mul_iff_left₀ (show 0 < (unit:ℚ)*(m+1)*m^5 by positivity)).mp
  apply sub_neg.mp
  convert sub_neg.mpr hfull using 1 <;> field_simp (disch := positivity) <;> ring

theorem checked_window (m J M : ℕ) (w : Window) (hm : 151 ≤ m) (hM : 151 ≤ M) (hJ : 1 ≤ J)
    (hp : plusCheck M J w=true) (hn : minusCheck (M+1) J w=true)
    (x : ℚ) (hx : winLow m w ≤ x ∧ x ≤ winHigh m w) : away m J x :=
  window_away m J M w hm hM hJ (plus_sound _ _ _ hM hp) (minus_sound _ _ _ (by omega) hn) x hx

end PascalDiagonal

/-! Checked integer transition heights for boundary indices below 52. -/
namespace PascalDiagonal
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_5 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 5 ≤ s+1) (h1 : 5+s ≤ K) (h2 : K ≤ 5+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 5 x := by
  by_cases far : 12 ≤ K
  · exact checked_window m 5 227 (.far 12) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 9 ≤ K := by omega
    interval_cases K
    · exact checked_window m 5 221 (.two 9 13) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 5 225 (.two 10 14) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 5 226 (.two 11 16) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_6 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 6 ≤ s+1) (h1 : 6+s ≤ K) (h2 : K ≤ 6+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 6 x := by
  by_cases far : 14 ≤ K
  · exact checked_window m 6 443 (.far 14) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 11 ≤ K := by omega
    interval_cases K
    · exact checked_window m 6 436 (.two 11 15) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 6 440 (.two 12 17) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 6 442 (.two 13 19) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_7 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 7 ≤ s+1) (h1 : 7+s ≤ K) (h2 : K ≤ 7+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 7 x := by
  by_cases far : 17 ≤ K
  · exact checked_window m 7 857 (.far 17) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 13 ≤ K := by omega
    interval_cases K
    · exact checked_window m 7 849 (.two 13 18) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 7 853 (.two 14 20) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 7 855 (.two 15 22) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 7 856 (.two 16 24) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_8 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 8 ≤ s+1) (h1 : 8+s ≤ K) (h2 : K ≤ 8+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 8 x := by
  by_cases far : 19 ≤ K
  · exact checked_window m 8 1660 (.far 19) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 15 ≤ K := by omega
    interval_cases K
    · exact checked_window m 8 1651 (.two 15 21) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 8 1656 (.two 16 23) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 8 1658 (.two 17 25) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 8 1659 (.two 18 27) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_9 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 9 ≤ s+1) (h1 : 9+s ≤ K) (h2 : K ≤ 9+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 9 x := by
  by_cases far : 21 ≤ K
  · exact checked_window m 9 3236 (.far 21) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 17 ≤ K := by omega
    interval_cases K
    · exact checked_window m 9 3226 (.two 17 24) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · have lowL : 26 ≤ L := by omega
      have highL : L ≤ 28 := by omega
      interval_cases L
      · exact checked_window m 9 3231 (.three 18 26 34) hm (by decide) (by decide) (by decide) (by decide) x (window_three _ _ _ _ _ _ hx (by omega))
      · exact checked_window m 9 3232 (.three 18 27 35) hm (by decide) (by decide) (by decide) (by decide) x (window_three _ _ _ _ _ _ hx (by omega))
      · exact checked_window m 9 3232 (.three 18 28 36) hm (by decide) (by decide) (by decide) (by decide) x (window_three _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 9 3234 (.two 19 28) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 9 3235 (.two 20 30) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_10 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 10 ≤ s+1) (h1 : 10+s ≤ K) (h2 : K ≤ 10+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 10 x := by
  by_cases far : 23 ≤ K
  · exact checked_window m 10 6353 (.far 23) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 19 ≤ K := by omega
    interval_cases K
    · have lowL : 27 ≤ L := by omega
      have highL : L ≤ 29 := by omega
      interval_cases L
      · exact checked_window m 10 6343 (.three 19 27 35) hm (by decide) (by decide) (by decide) (by decide) x (window_three _ _ _ _ _ _ hx (by omega))
      · exact checked_window m 10 6343 (.three 19 28 36) hm (by decide) (by decide) (by decide) (by decide) x (window_three _ _ _ _ _ _ hx (by omega))
      · exact checked_window m 10 6343 (.three 19 29 37) hm (by decide) (by decide) (by decide) (by decide) x (window_three _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 10 6348 (.two 20 29) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 10 6351 (.two 21 31) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 10 6352 (.two 22 33) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_11 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 11 ≤ s+1) (h1 : 11+s ≤ K) (h2 : K ≤ 11+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 11 x := by
  by_cases far : 27 ≤ K
  · exact checked_window m 11 12547 (.far 27) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 21 ≤ K := by omega
    interval_cases K
    · exact checked_window m 11 12535 (.two 21 30) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 11 12541 (.two 22 32) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 11 12544 (.two 23 34) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 11 12545 (.two 24 36) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 11 12546 (.two 25 38) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 11 12546 (.two 26 40) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_12 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 12 ≤ s+1) (h1 : 12+s ≤ K) (h2 : K ≤ 12+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 12 x := by
  by_cases far : 27 ≤ K
  · exact checked_window m 12 24888 (.far 27) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 23 ≤ K := by omega
    interval_cases K
    · exact checked_window m 12 24877 (.two 23 33) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 12 24883 (.two 24 35) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 12 24886 (.two 25 37) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 12 24887 (.two 26 39) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_13 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 13 ≤ s+1) (h1 : 13+s ≤ K) (h2 : K ≤ 13+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 13 x := by
  by_cases far : 33 ≤ K
  · exact checked_window m 13 49523 (.far 33) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 25 ≤ K := by omega
    interval_cases K
    · exact checked_window m 13 49511 (.two 25 36) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49517 (.two 26 38) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49520 (.two 27 40) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49521 (.two 28 42) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49522 (.two 29 44) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49522 (.two 30 46) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49522 (.two 31 48) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 13 49522 (.two 32 50) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_14 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 14 ≤ s+1) (h1 : 14+s ≤ K) (h2 : K ≤ 14+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 14 x := by
  by_cases far : 32 ≤ K
  · exact checked_window m 14 98737 (.far 32) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 27 ≤ K := by omega
    interval_cases K
    · exact checked_window m 14 98725 (.two 27 39) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 14 98731 (.two 28 41) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 14 98734 (.two 29 43) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 14 98736 (.two 30 45) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 14 98736 (.two 31 47) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_15 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 15 ≤ s+1) (h1 : 15+s ≤ K) (h2 : K ≤ 15+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 15 x := by
  by_cases far : 35 ≤ K
  · exact checked_window m 15 197108 (.far 35) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 29 ≤ K := by omega
    interval_cases K
    · exact checked_window m 15 197096 (.two 29 42) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 15 197102 (.two 30 44) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 15 197105 (.two 31 46) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 15 197106 (.two 32 48) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 15 197107 (.two 33 50) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 15 197107 (.two 34 52) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_16 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 16 ≤ s+1) (h1 : 16+s ≤ K) (h2 : K ≤ 16+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 16 x := by
  by_cases far : 36 ≤ K
  · exact checked_window m 16 393787 (.far 36) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 31 ≤ K := by omega
    interval_cases K
    · exact checked_window m 16 393775 (.two 31 45) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 16 393781 (.two 32 47) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 16 393784 (.two 33 49) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 16 393786 (.two 34 51) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 16 393786 (.two 35 53) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_17 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 17 ≤ s+1) (h1 : 17+s ≤ K) (h2 : K ≤ 17+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 17 x := by
  by_cases far : 39 ≤ K
  · exact checked_window m 17 787079 (.far 39) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 33 ≤ K := by omega
    interval_cases K
    · exact checked_window m 17 787067 (.two 33 48) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 17 787073 (.two 34 50) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 17 787076 (.two 35 52) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 17 787077 (.two 36 54) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 17 787078 (.two 37 56) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 17 787078 (.two 38 58) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_18 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 18 ≤ s+1) (h1 : 18+s ≤ K) (h2 : K ≤ 18+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 18 x := by
  by_cases far : 41 ≤ K
  · exact checked_window m 18 1573591 (.far 41) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 35 ≤ K := by omega
    interval_cases K
    · exact checked_window m 18 1573579 (.two 35 51) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 18 1573585 (.two 36 53) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 18 1573588 (.two 37 55) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 18 1573589 (.two 38 57) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 18 1573590 (.two 39 59) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 18 1573590 (.two 40 61) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_19 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 19 ≤ s+1) (h1 : 19+s ≤ K) (h2 : K ≤ 19+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 19 x := by
  by_cases far : 41 ≤ K
  · exact checked_window m 19 3146539 (.far 41) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 37 ≤ K := by omega
    interval_cases K
    · exact checked_window m 19 3146527 (.two 37 54) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 19 3146533 (.two 38 56) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 19 3146536 (.two 39 58) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 19 3146538 (.two 40 60) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_20 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 20 ≤ s+1) (h1 : 20+s ≤ K) (h2 : K ≤ 20+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 20 x := by
  by_cases far : 43 ≤ K
  · exact checked_window m 20 6292356 (.far 43) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 39 ≤ K := by omega
    interval_cases K
    · exact checked_window m 20 6292344 (.two 39 57) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 20 6292350 (.two 40 59) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 20 6292353 (.two 41 61) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 20 6292355 (.two 42 63) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_21 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 21 ≤ s+1) (h1 : 21+s ≤ K) (h2 : K ≤ 21+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 21 x := by
  by_cases far : 46 ≤ K
  · exact checked_window m 21 12583906 (.far 46) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 41 ≤ K := by omega
    interval_cases K
    · exact checked_window m 21 12583894 (.two 41 60) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 21 12583900 (.two 42 62) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 21 12583903 (.two 43 64) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 21 12583904 (.two 44 66) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 21 12583905 (.two 45 68) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_22 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 22 ≤ s+1) (h1 : 22+s ≤ K) (h2 : K ≤ 22+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 22 x := by
  by_cases far : 48 ≤ K
  · exact checked_window m 22 25166916 (.far 48) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 43 ≤ K := by omega
    interval_cases K
    · exact checked_window m 22 25166904 (.two 43 63) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 22 25166910 (.two 44 65) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 22 25166913 (.two 45 67) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 22 25166914 (.two 46 69) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 22 25166915 (.two 47 71) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_23 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 23 ≤ s+1) (h1 : 23+s ≤ K) (h2 : K ≤ 23+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 23 x := by
  by_cases far : 49 ≤ K
  · exact checked_window m 23 50332842 (.far 49) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 45 ≤ K := by omega
    interval_cases K
    · exact checked_window m 23 50332830 (.two 45 66) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 23 50332836 (.two 46 68) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 23 50332839 (.two 47 70) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 23 50332841 (.two 48 72) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_24 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 24 ≤ s+1) (h1 : 24+s ≤ K) (h2 : K ≤ 24+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 24 x := by
  by_cases far : 51 ≤ K
  · exact checked_window m 24 100664597 (.far 51) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 47 ≤ K := by omega
    interval_cases K
    · exact checked_window m 24 100664585 (.two 47 69) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 24 100664591 (.two 48 71) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 24 100664594 (.two 49 73) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 24 100664596 (.two 50 75) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_25 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 25 ≤ s+1) (h1 : 25+s ≤ K) (h2 : K ≤ 25+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 25 x := by
  by_cases far : 54 ≤ K
  · exact checked_window m 25 201328005 (.far 54) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 49 ≤ K := by omega
    interval_cases K
    · exact checked_window m 25 201327993 (.two 49 72) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 25 201327999 (.two 50 74) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 25 201328002 (.two 51 76) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 25 201328003 (.two 52 78) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 25 201328004 (.two 53 80) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_26 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 26 ≤ s+1) (h1 : 26+s ≤ K) (h2 : K ≤ 26+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 26 x := by
  by_cases far : 56 ≤ K
  · exact checked_window m 26 402654713 (.far 56) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 51 ≤ K := by omega
    interval_cases K
    · exact checked_window m 26 402654701 (.two 51 75) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 26 402654707 (.two 52 77) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 26 402654710 (.two 53 79) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 26 402654711 (.two 54 81) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 26 402654712 (.two 55 83) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_27 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 27 ≤ s+1) (h1 : 27+s ≤ K) (h2 : K ≤ 27+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 27 x := by
  by_cases far : 57 ≤ K
  · exact checked_window m 27 805308017 (.far 57) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 53 ≤ K := by omega
    interval_cases K
    · exact checked_window m 27 805308005 (.two 53 78) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 27 805308011 (.two 54 80) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 27 805308014 (.two 55 82) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 27 805308016 (.two 56 84) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_28 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 28 ≤ s+1) (h1 : 28+s ≤ K) (h2 : K ≤ 28+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 28 x := by
  by_cases far : 59 ≤ K
  · exact checked_window m 28 1610614510 (.far 59) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 55 ≤ K := by omega
    interval_cases K
    · exact checked_window m 28 1610614498 (.two 55 81) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 28 1610614504 (.two 56 83) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 28 1610614507 (.two 57 85) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 28 1610614509 (.two 58 87) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_29 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 29 ≤ s+1) (h1 : 29+s ≤ K) (h2 : K ≤ 29+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 29 x := by
  by_cases far : 62 ≤ K
  · exact checked_window m 29 3221227376 (.far 62) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 57 ≤ K := by omega
    interval_cases K
    · exact checked_window m 29 3221227364 (.two 57 84) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 29 3221227370 (.two 58 86) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 29 3221227373 (.two 59 88) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 29 3221227374 (.two 60 90) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 29 3221227375 (.two 61 92) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_30 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 30 ≤ s+1) (h1 : 30+s ≤ K) (h2 : K ≤ 30+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 30 x := by
  by_cases far : 64 ≤ K
  · exact checked_window m 30 6442452982 (.far 64) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 59 ≤ K := by omega
    interval_cases K
    · exact checked_window m 30 6442452970 (.two 59 87) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 30 6442452976 (.two 60 89) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 30 6442452979 (.two 61 91) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 30 6442452980 (.two 62 93) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 30 6442452981 (.two 63 95) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_31 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 31 ≤ s+1) (h1 : 31+s ≤ K) (h2 : K ≤ 31+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 31 x := by
  by_cases far : 65 ≤ K
  · exact checked_window m 31 12884904064 (.far 65) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 61 ≤ K := by omega
    interval_cases K
    · exact checked_window m 31 12884904052 (.two 61 90) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 31 12884904058 (.two 62 92) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 31 12884904061 (.two 63 94) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 31 12884904063 (.two 64 96) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_32 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 32 ≤ s+1) (h1 : 32+s ≤ K) (h2 : K ≤ 32+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 32 x := by
  by_cases far : 67 ≤ K
  · exact checked_window m 32 25769806095 (.far 67) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 63 ≤ K := by omega
    interval_cases K
    · exact checked_window m 32 25769806083 (.two 63 93) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 32 25769806089 (.two 64 95) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 32 25769806092 (.two 65 97) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 32 25769806094 (.two 66 99) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_33 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 33 ≤ s+1) (h1 : 33+s ≤ K) (h2 : K ≤ 33+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 33 x := by
  by_cases far : 70 ≤ K
  · exact checked_window m 33 51539610019 (.far 70) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 65 ≤ K := by omega
    interval_cases K
    · exact checked_window m 33 51539610007 (.two 65 96) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 33 51539610013 (.two 66 98) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 33 51539610016 (.two 67 100) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 33 51539610017 (.two 68 102) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 33 51539610018 (.two 69 104) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_34 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 34 ≤ s+1) (h1 : 34+s ≤ K) (h2 : K ≤ 34+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 34 x := by
  by_cases far : 72 ≤ K
  · exact checked_window m 34 103079217723 (.far 72) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 67 ≤ K := by omega
    interval_cases K
    · exact checked_window m 34 103079217711 (.two 67 99) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 34 103079217717 (.two 68 101) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 34 103079217720 (.two 69 103) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 34 103079217721 (.two 70 105) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 34 103079217722 (.two 71 107) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_35 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 35 ≤ s+1) (h1 : 35+s ≤ K) (h2 : K ≤ 35+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 35 x := by
  by_cases far : 73 ≤ K
  · exact checked_window m 35 206158432983 (.far 73) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 69 ≤ K := by omega
    interval_cases K
    · exact checked_window m 35 206158432971 (.two 69 102) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 35 206158432977 (.two 70 104) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 35 206158432980 (.two 71 106) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 35 206158432982 (.two 72 108) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_36 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 36 ≤ s+1) (h1 : 36+s ≤ K) (h2 : K ≤ 36+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 36 x := by
  by_cases far : 75 ≤ K
  · exact checked_window m 36 412316863352 (.far 75) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 71 ≤ K := by omega
    interval_cases K
    · exact checked_window m 36 412316863340 (.two 71 105) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 36 412316863346 (.two 72 107) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 36 412316863349 (.two 73 109) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 36 412316863351 (.two 74 111) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_37 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 37 ≤ s+1) (h1 : 37+s ≤ K) (h2 : K ≤ 37+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 37 x := by
  by_cases far : 78 ≤ K
  · exact checked_window m 37 824633723934 (.far 78) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 73 ≤ K := by omega
    interval_cases K
    · exact checked_window m 37 824633723922 (.two 73 108) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 37 824633723928 (.two 74 110) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 37 824633723931 (.two 75 112) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 37 824633723932 (.two 76 114) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 37 824633723933 (.two 77 116) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_38 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 38 ≤ s+1) (h1 : 38+s ≤ K) (h2 : K ≤ 38+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 38 x := by
  by_cases far : 80 ≤ K
  · exact checked_window m 38 1649267444936 (.far 80) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 75 ≤ K := by omega
    interval_cases K
    · exact checked_window m 38 1649267444924 (.two 75 111) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 38 1649267444930 (.two 76 113) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 38 1649267444933 (.two 77 115) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 38 1649267444934 (.two 78 117) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 38 1649267444935 (.two 79 119) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_39 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 39 ≤ s+1) (h1 : 39+s ≤ K) (h2 : K ≤ 39+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 39 x := by
  by_cases far : 81 ≤ K
  · exact checked_window m 39 3298534886774 (.far 81) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 77 ≤ K := by omega
    interval_cases K
    · exact checked_window m 39 3298534886762 (.two 77 114) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 39 3298534886768 (.two 78 116) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 39 3298534886771 (.two 79 118) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 39 3298534886773 (.two 80 120) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_40 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 40 ≤ s+1) (h1 : 40+s ≤ K) (h2 : K ≤ 40+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 40 x := by
  by_cases far : 83 ≤ K
  · exact checked_window m 40 6597069770281 (.far 83) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 79 ≤ K := by omega
    interval_cases K
    · exact checked_window m 40 6597069770269 (.two 79 117) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 40 6597069770275 (.two 80 119) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 40 6597069770278 (.two 81 121) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 40 6597069770280 (.two 82 123) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_41 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 41 ≤ s+1) (h1 : 41+s ≤ K) (h2 : K ≤ 41+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 41 x := by
  by_cases far : 86 ≤ K
  · exact checked_window m 41 13194139537121 (.far 86) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 81 ≤ K := by omega
    interval_cases K
    · exact checked_window m 41 13194139537109 (.two 81 120) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 41 13194139537115 (.two 82 122) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 41 13194139537118 (.two 83 124) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 41 13194139537119 (.two 84 126) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 41 13194139537120 (.two 85 128) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_42 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 42 ≤ s+1) (h1 : 42+s ≤ K) (h2 : K ≤ 42+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 42 x := by
  by_cases far : 88 ≤ K
  · exact checked_window m 42 26388279070621 (.far 88) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 83 ≤ K := by omega
    interval_cases K
    · exact checked_window m 42 26388279070609 (.two 83 123) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 42 26388279070615 (.two 84 125) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 42 26388279070618 (.two 85 127) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 42 26388279070619 (.two 86 129) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 42 26388279070620 (.two 87 131) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_43 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 43 ≤ s+1) (h1 : 43+s ≤ K) (h2 : K ≤ 43+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 43 x := by
  by_cases far : 89 ≤ K
  · exact checked_window m 43 52776558137437 (.far 89) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 85 ≤ K := by omega
    interval_cases K
    · exact checked_window m 43 52776558137425 (.two 85 126) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 43 52776558137431 (.two 86 128) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 43 52776558137434 (.two 87 130) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 43 52776558137436 (.two 88 132) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_44 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 44 ≤ s+1) (h1 : 44+s ≤ K) (h2 : K ≤ 44+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 44 x := by
  by_cases far : 91 ≤ K
  · exact checked_window m 44 105553116270882 (.far 91) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 87 ≤ K := by omega
    interval_cases K
    · exact checked_window m 44 105553116270870 (.two 87 129) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 44 105553116270876 (.two 88 131) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 44 105553116270879 (.two 89 133) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 44 105553116270881 (.two 90 135) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_45 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 45 ≤ s+1) (h1 : 45+s ≤ K) (h2 : K ≤ 45+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 45 x := by
  by_cases far : 94 ≤ K
  · exact checked_window m 45 211106232537580 (.far 94) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 89 ≤ K := by omega
    interval_cases K
    · exact checked_window m 45 211106232537568 (.two 89 132) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 45 211106232537574 (.two 90 134) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 45 211106232537577 (.two 91 136) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 45 211106232537578 (.two 92 138) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 45 211106232537579 (.two 93 140) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_46 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 46 ≤ s+1) (h1 : 46+s ≤ K) (h2 : K ≤ 46+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 46 x := by
  by_cases far : 96 ≤ K
  · exact checked_window m 46 422212465070778 (.far 96) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 91 ≤ K := by omega
    interval_cases K
    · exact checked_window m 46 422212465070766 (.two 91 135) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 46 422212465070772 (.two 92 137) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 46 422212465070775 (.two 93 139) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 46 422212465070776 (.two 94 141) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 46 422212465070777 (.two 95 143) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_47 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 47 ≤ s+1) (h1 : 47+s ≤ K) (h2 : K ≤ 47+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 47 x := by
  by_cases far : 97 ≤ K
  · exact checked_window m 47 844424930136972 (.far 97) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 93 ≤ K := by omega
    interval_cases K
    · exact checked_window m 47 844424930136960 (.two 93 138) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 47 844424930136966 (.two 94 140) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 47 844424930136969 (.two 95 142) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 47 844424930136971 (.two 96 144) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_48 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 48 ≤ s+1) (h1 : 48+s ≤ K) (h2 : K ≤ 48+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 48 x := by
  by_cases far : 99 ≤ K
  · exact checked_window m 48 1688849860269155 (.far 99) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 95 ≤ K := by omega
    interval_cases K
    · exact checked_window m 48 1688849860269143 (.two 95 141) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 48 1688849860269149 (.two 96 143) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 48 1688849860269152 (.two 97 145) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 48 1688849860269154 (.two 98 147) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_49 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 49 ≤ s+1) (h1 : 49+s ≤ K) (h2 : K ≤ 49+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 49 x := by
  by_cases far : 102 ≤ K
  · exact checked_window m 49 3377699720533311 (.far 102) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 97 ≤ K := by omega
    interval_cases K
    · exact checked_window m 49 3377699720533299 (.two 97 144) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 49 3377699720533305 (.two 98 146) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 49 3377699720533308 (.two 99 148) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 49 3377699720533309 (.two 100 150) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 49 3377699720533310 (.two 101 152) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_50 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 50 ≤ s+1) (h1 : 50+s ≤ K) (h2 : K ≤ 50+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 50 x := by
  by_cases far : 104 ≤ K
  · exact checked_window m 50 6755399441061407 (.far 104) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 99 ≤ K := by omega
    interval_cases K
    · exact checked_window m 50 6755399441061395 (.two 99 147) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 50 6755399441061401 (.two 100 149) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 50 6755399441061404 (.two 101 151) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 50 6755399441061405 (.two 102 153) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 50 6755399441061406 (.two 103 155) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_51 (m K L s : ℕ) (hm : 151 ≤ m) (hs : 4 ≤ s)
    (h0 : 51 ≤ s+1) (h1 : 51+s ≤ K) (h2 : K ≤ 51+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m 51 x := by
  by_cases far : 105 ≤ K
  · exact checked_window m 51 13510798882117379 (.far 105) hm (by decide) (by decide) (by decide) (by decide) x (window_far _ _ _ _ _ _ hx far)
  · have lowK : 101 ≤ K := by omega
    interval_cases K
    · exact checked_window m 51 13510798882117367 (.two 101 150) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 51 13510798882117373 (.two 102 152) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 51 13510798882117376 (.two 103 154) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
    · exact checked_window m 51 13510798882117378 (.two 104 156) hm (by decide) (by decide) (by decide) (by decide) x (window_two _ _ _ _ _ _ hx (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem early_away (m J K L s : ℕ) (hm : 151 ≤ m) (hJ : 5 ≤ J) (small : J < 52) (hs : 4 ≤ s)
    (h0 : J ≤ s+1) (h1 : J+s ≤ K) (h2 : K ≤ J+s+1)
    (h3 : K+s ≤ L) (h4 : L ≤ K+s+1) (x : ℚ) (hx : ExtraSpec m K L s x) : away m J x := by
  interval_cases J
  · exact early_5 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_6 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_7 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_8 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_9 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_10 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_11 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_12 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_13 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_14 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_15 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_16 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_17 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_18 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_19 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_20 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_21 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_22 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_23 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_24 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_25 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_26 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_27 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_28 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_29 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_30 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_31 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_32 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_33 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_34 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_35 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_36 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_37 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_38 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_39 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_40 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_41 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_42 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_43 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_44 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_45 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_46 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_47 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_48 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_49 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_50 m K L s hm hs h0 h1 h2 h3 h4 x hx
  · exact early_51 m K L s hm hs h0 h1 h2 h3 h4 x hx
end PascalDiagonal

namespace PascalDiagonal

def lowSlope (m j S w : ℚ) := S^2*lowerM m j S-2*m^5*(m+1)*(2*S/w+18)
def highSlope (m j S w K : ℚ) := S*upperM m j S-2*m^4*(m+1)*(2*m-10*(K^2+3*K+4))/w
def farSlope (m j S : ℚ) := S*lowerM m j S-(4/15)*m^5*(m+1)

end PascalDiagonal

/-! Conversion of polynomial signs into strict mass inequalities. -/
namespace PascalDiagonal

theorem z_upper (m j : ℕ) (hm : 151 ≤ m) : tail m 0 j ≤ 2/(2:ℚ)^j := by
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [scaledTail,mul_comm] using (zero_tail_bounds m j hm).2

theorem z_lower (m j : ℕ) (hm : 151 ≤ m) :
    (2*m-10*((j:ℚ)^2+3*j+4))/((m:ℚ)*2^j) ≤ tail m 0 j := by
  have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [scaledTail,mul_comm,mul_left_comm,mul_assoc] using (zero_tail_bounds m j hm).1

theorem far_bounds (m j : ℕ) (hm : 151 ≤ m) :
    (0 < farSlope m j ((2:ℚ)^j) → winHigh m (.far (2*j+4)) < gap m j) ∧
    (upperM m j ((2:ℚ)^j) < 0 → upperGap m j < winLow m (.far (2*j+4))) := by
  let S := (2:ℚ)^j
  have hS : 0 < S := by dsimp [S];positivity
  have hm' : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hF : 0 < factorM m S := by unfold factorM;positivity
  have Hp : (2:ℚ)^(2*j+4)=16*S^2 := by dsimp [S];rw [pow_add,mul_comm 2 j,pow_mul];ring
  obtain ⟨a,b⟩ := bounded_gap m j hm
  change lowerM m j S ≤ gap m j*factorM m S at a
  change upperGap m j*factorM m S ≤ upperM m j S at b
  constructor
  · intro h
    have z := z_upper m (2*j+4) hm
    rw [Hp] at z
    change (16/15:ℚ)*tail m 0 (2*j+4) < _
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ) ≤ 16/15))
    apply (mul_lt_mul_iff_left₀ (mul_pos hS hF)).mp
    have q : (16/15:ℚ)*(2/(16*S^2))*(S*factorM m S)=(4/15)*m^5*(m+1) := by
      unfold factorM;field_simp;ring
    rw [q];change 0 < farSlope m j S at h
    unfold farSlope at h
    have hs := mul_le_mul_of_nonneg_left a hS.le
    linarith only [h,hs]
  · intro h
    change upperGap m j < 0
    by_contra! nh
    exact (not_lt_of_ge (mul_nonneg nh hF.le)) (b.trans_lt h)

theorem near_bounds (m j i K : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j) (hk : K+1=2*j+i) :
    let S := (2:ℚ)^j
    let w := (2:ℚ)^i/2
    (0 < lowSlope m j S w → winHigh m (.two K (3*j-3)) < gap m j) ∧
    (highSlope m j S w K < 0 → upperGap m j < winLow m (.two K (3*j-3))) := by
  let S := (2:ℚ)^j
  let w := (2:ℚ)^i/2
  have hS : 0 < S := by dsimp [S];positivity
  have hw : 0 < w := by dsimp [w];positivity
  have hmp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hF : 0 < factorM m S := by unfold factorM;positivity
  have hpow : (2:ℚ)^K=S^2*w := by
    have h := congrArg (fun z : ℕ => (2:ℚ)^z) hk
    rw [pow_succ,pow_add,mul_comm 2 j,pow_mul] at h
    dsimp [S,w];linarith
  have h3 : (2:ℚ)^(3*j-3)=S^3/8 := by
    have h := congrArg (fun z : ℕ => (2:ℚ)^z) (show (3*j-3)+3=j*3 by omega)
    rw [pow_add,pow_mul] at h;dsimp [S];linarith
  obtain ⟨a,b⟩ := bounded_gap m j hm
  change lowerM m j S ≤ gap m j*factorM m S at a
  change upperGap m j*factorM m S ≤ upperM m j S at b
  change (0 < lowSlope m j S w → _) ∧ (highSlope m j S w K < 0 → _)
  constructor
  · intro h
    have h₁ := z_upper m K hm
    have h₂ := z_upper m (3*j-3) hm
    rw [hpow] at h₁;rw [h3] at h₂
    change tail m 0 K+(16/15:ℚ)*tail m 0 (3*j-3) < _
    apply lt_of_le_of_lt (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℚ) ≤ 16/15)))
    apply (mul_lt_mul_iff_left₀ (show 0 < S^2*factorM m S by positivity)).mp
    have e : (2/(S^2*w)+(16/15:ℚ)*(2/(S^3/8)))*(S^2*factorM m S) ≤
        2*m^5*(m+1)*(2*S/w+18) := by
      unfold factorM
      field_simp (disch := positivity)
      apply sub_nonneg.mp;ring_nf;positivity
    unfold lowSlope at h
    have hs := mul_le_mul_of_nonneg_left a (sq_nonneg S)
    linarith only [h,hs,e]
  · intro h
    have h₁ := z_lower m K hm
    rw [hpow] at h₁
    apply lt_of_lt_of_le _ h₁
    apply (mul_lt_mul_iff_left₀ (mul_pos hS hF)).mp
    have e : ((2*m-10*((K:ℚ)^2+3*K+4))/(m*(S^2*w)))*(S*factorM m S) =
        2*m^4*(m+1)*(2*m-10*((K:ℚ)^2+3*K+4))/w := by
      unfold factorM;field_simp <;> ring
    rw [e];unfold highSlope at h
    have hs := mul_le_mul_of_nonneg_left b hS.le
    linarith only [hs,h]

end PascalDiagonal

namespace PascalDiagonal

theorem twice_formula (j : ℕ) (hj : 52 ≤ j) :
    (twicePivot j:ℚ)=12*(2:ℚ)^j+2*shiftB j+48 := by
  have hh := Nat.choose_succ_right_eq j 1
  simp only [Nat.reduceAdd,Nat.choose_one_right] at hh
  have bin : (j.choose 2:ℚ)*2=(j:ℚ)*(j-1) := by
    have h := congrArg (fun x:ℕ => (x:ℚ)) hh
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one] using h
  unfold twicePivot shiftB;push_cast;linarith

end PascalDiagonal

namespace PascalDiagonal
open PascalCertificate (E)
def expr_slope_0_0_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-13)) PascalCertificate.j₀ PascalCertificate.s₀ (1/2)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_0_0_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-13)) j S (1/2) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_0_0_lo (by decide +kernel)
def expr_slope_0_0_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-12)) PascalCertificate.j₀ PascalCertificate.s₀ (1/2) (2*PascalCertificate.j₀+(-1)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_0_0_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-12)) j S (1/2) (2*j+(-1)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_0_0_hi (by decide +kernel)
def expr_slope_0_1_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-25/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (1/2)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_0_1_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-25/2)) j S (1/2) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_0_1_lo (by decide +kernel)
def expr_slope_0_1_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-23/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (1/2) (2*PascalCertificate.j₀+(-1)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_0_1_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-23/2)) j S (1/2) (2*j+(-1)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_0_1_hi (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal
open PascalCertificate (E)
def expr_slope_1_0_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-7)) PascalCertificate.j₀ PascalCertificate.s₀ (1)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_1_0_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-7)) j S (1) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_1_0_lo (by decide +kernel)
def expr_slope_1_0_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-6)) PascalCertificate.j₀ PascalCertificate.s₀ (1) (2*PascalCertificate.j₀+(0)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_1_0_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-6)) j S (1) (2*j+(0)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_1_0_hi (by decide +kernel)
def expr_slope_1_1_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-13/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (1)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_1_1_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-13/2)) j S (1) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_1_1_lo (by decide +kernel)
def expr_slope_1_1_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-11/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (1) (2*PascalCertificate.j₀+(0)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_1_1_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-11/2)) j S (1) (2*j+(0)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_1_1_hi (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal
open PascalCertificate (E)
def expr_slope_2_0_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-4)) PascalCertificate.j₀ PascalCertificate.s₀ (2)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_2_0_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-4)) j S (2) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_2_0_lo (by decide +kernel)
def expr_slope_2_0_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-3)) PascalCertificate.j₀ PascalCertificate.s₀ (2) (2*PascalCertificate.j₀+(1)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_2_0_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-3)) j S (2) (2*j+(1)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_2_0_hi (by decide +kernel)
def expr_slope_2_1_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-7/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (2)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_2_1_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-7/2)) j S (2) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_2_1_lo (by decide +kernel)
def expr_slope_2_1_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-5/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (2) (2*PascalCertificate.j₀+(1)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_2_1_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-5/2)) j S (2) (2*j+(1)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_2_1_hi (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal
open PascalCertificate (E)
def expr_slope_3_0_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-2)) PascalCertificate.j₀ PascalCertificate.s₀ (4)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_3_0_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-2)) j S (4) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_3_0_lo (by decide +kernel)
def expr_slope_3_0_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-1)) PascalCertificate.j₀ PascalCertificate.s₀ (4) (2*PascalCertificate.j₀+(2)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_3_0_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-1)) j S (4) (2*j+(2)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_3_0_hi (by decide +kernel)
def expr_slope_3_1_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-5/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (4)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_3_1_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-5/2)) j S (4) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_3_1_lo (by decide +kernel)
def expr_slope_3_1_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-3/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (4) (2*PascalCertificate.j₀+(2)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_3_1_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-3/2)) j S (4) (2*j+(2)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_3_1_hi (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal
open PascalCertificate (E)
def expr_slope_4_0_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-1)) PascalCertificate.j₀ PascalCertificate.s₀ (8)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_4_0_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-1)) j S (8) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_4_0_lo (by decide +kernel)
def expr_slope_4_0_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(0)) PascalCertificate.j₀ PascalCertificate.s₀ (8) (2*PascalCertificate.j₀+(3)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_4_0_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(0)) j S (8) (2*j+(3)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_4_0_hi (by decide +kernel)
def expr_slope_4_1_lo : E := PascalCertificate.lowSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-3/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (8)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_4_1_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowSlope (6*S+shiftB j+(-3/2)) j S (8) := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_4_1_lo (by decide +kernel)
def expr_slope_4_1_hi : E := -(PascalCertificate.highSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-1/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀ (8) (2*PascalCertificate.j₀+(3)))
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_4_1_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    highSlope (6*S+shiftB j+(-1/2)) j S (8) (2*j+(3)) < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_4_1_hi (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal
open PascalCertificate (E)
def expr_slope_5_0_lo : E := PascalCertificate.farSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(-1)) PascalCertificate.j₀ PascalCertificate.s₀
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_5_0_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < farSlope (6*S+shiftB j+(-1)) j S := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_5_0_lo (by decide +kernel)
def expr_slope_5_0_hi : E := -(PascalCertificate.upperM (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(0)) PascalCertificate.j₀ PascalCertificate.s₀)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_5_0_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    upperM (6*S+shiftB j+(0)) j S < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_5_0_hi (by decide +kernel)
def expr_slope_5_1_lo : E := PascalCertificate.farSlope (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (-1/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_5_1_lo (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < farSlope (6*S+shiftB j+(-1/2)) j S := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_5_1_lo (by decide +kernel)
def expr_slope_5_1_hi : E := -(PascalCertificate.upperM (6*PascalCertificate.s₀+PascalCertificate.shiftB PascalCertificate.j₀+(E.rat (1/2:ℚ))) PascalCertificate.j₀ PascalCertificate.s₀)
set_option maxRecDepth 36000 in
set_option maxHeartbeats 30000000 in
theorem slope_5_1_hi (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    upperM (6*S+shiftB j+(1/2)) j S < 0 := by
  let x := j-52
  let z := S-need j
  have hx : 0 ≤ x := sub_nonneg.mpr hj
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+z := by rw [←h₁];dsimp [z];ring
  apply neg_pos.mp
  rw [h₁,h₂]
  exact PascalCertificate.eval_pos x z hx hz expr_slope_5_1_hi (by decide +kernel)
end PascalDiagonal

namespace PascalDiagonal
theorem big_0 (m j k l s : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j)
    (hk : k+1=2*j+0) (hl : 3*j-3 ≤ l)
    (x : ℚ) (hx : ExtraSpec m k l s x) : away m j x := by
  let a := twicePivot j
  let M := (2*a-97-48)/4
  let S := (2:ℚ)^j
  have hpow : 0 < (2:ℕ)^j := by positivity
  have ha : 7*j+12 ≤ a := by dsimp [a,twicePivot];omega
  have hM : 151 ≤ M := by dsimp [M];omega
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs : need j ≤ S := need_le j hj
  have hf := twice_formula j hj
  change (a:ℚ) = _ at hf
  have hk' : (k:ℚ) = 2*j+(-1) := by
    have h := congrArg (fun z:ℕ => (z:ℚ)) hk;push_cast at h;linarith
  apply window_away m j M (.two k (3*j-3)) hm hM (by omega) _ _ x (window_two _ _ _ _ _ _ hx hl)
  · apply (near_bounds M j 0 k (by omega) hj hk).1
    by_cases pe : a%2=0
    · have ident : 4*M+148=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+148=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-13) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_0_0_lo j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+146=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+146=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-25/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_0_1_lo j S hj' hs using 2 <;> norm_num
  · apply (near_bounds (M+1) j 0 k (by omega) hj hk).2
    by_cases pe : a%2=0
    · have ident : 4*M+148=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+148=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-12) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_0_0_hi j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+146=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+146=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-23/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_0_1_hi j S hj' hs using 2 <;> norm_num
end PascalDiagonal

namespace PascalDiagonal
theorem big_1 (m j k l s : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j)
    (hk : k+1=2*j+1) (hl : 3*j-3 ≤ l)
    (x : ℚ) (hx : ExtraSpec m k l s x) : away m j x := by
  let a := twicePivot j
  let M := (2*a-97-24)/4
  let S := (2:ℚ)^j
  have hpow : 0 < (2:ℕ)^j := by positivity
  have ha : 7*j+12 ≤ a := by dsimp [a,twicePivot];omega
  have hM : 151 ≤ M := by dsimp [M];omega
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs : need j ≤ S := need_le j hj
  have hf := twice_formula j hj
  change (a:ℚ) = _ at hf
  have hk' : (k:ℚ) = 2*j+(0) := by
    have h := congrArg (fun z:ℕ => (z:ℚ)) hk;push_cast at h;linarith
  apply window_away m j M (.two k (3*j-3)) hm hM (by omega) _ _ x (window_two _ _ _ _ _ _ hx hl)
  · apply (near_bounds M j 1 k (by omega) hj hk).1
    by_cases pe : a%2=0
    · have ident : 4*M+124=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+124=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-7) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_1_0_lo j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+122=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+122=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-13/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_1_1_lo j S hj' hs using 2 <;> norm_num
  · apply (near_bounds (M+1) j 1 k (by omega) hj hk).2
    by_cases pe : a%2=0
    · have ident : 4*M+124=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+124=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-6) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_1_0_hi j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+122=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+122=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-11/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_1_1_hi j S hj' hs using 2 <;> norm_num
end PascalDiagonal

namespace PascalDiagonal
theorem big_2 (m j k l s : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j)
    (hk : k+1=2*j+2) (hl : 3*j-3 ≤ l)
    (x : ℚ) (hx : ExtraSpec m k l s x) : away m j x := by
  let a := twicePivot j
  let M := (2*a-97-12)/4
  let S := (2:ℚ)^j
  have hpow : 0 < (2:ℕ)^j := by positivity
  have ha : 7*j+12 ≤ a := by dsimp [a,twicePivot];omega
  have hM : 151 ≤ M := by dsimp [M];omega
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs : need j ≤ S := need_le j hj
  have hf := twice_formula j hj
  change (a:ℚ) = _ at hf
  have hk' : (k:ℚ) = 2*j+(1) := by
    have h := congrArg (fun z:ℕ => (z:ℚ)) hk;push_cast at h;linarith
  apply window_away m j M (.two k (3*j-3)) hm hM (by omega) _ _ x (window_two _ _ _ _ _ _ hx hl)
  · apply (near_bounds M j 2 k (by omega) hj hk).1
    by_cases pe : a%2=0
    · have ident : 4*M+112=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+112=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-4) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_2_0_lo j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+110=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+110=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-7/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_2_1_lo j S hj' hs using 2 <;> norm_num
  · apply (near_bounds (M+1) j 2 k (by omega) hj hk).2
    by_cases pe : a%2=0
    · have ident : 4*M+112=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+112=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-3) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_2_0_hi j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+110=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+110=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-5/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_2_1_hi j S hj' hs using 2 <;> norm_num
end PascalDiagonal

namespace PascalDiagonal
theorem big_3 (m j k l s : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j)
    (hk : k+1=2*j+3) (hl : 3*j-3 ≤ l)
    (x : ℚ) (hx : ExtraSpec m k l s x) : away m j x := by
  let a := twicePivot j
  let M := (2*a-97-6)/4
  let S := (2:ℚ)^j
  have hpow : 0 < (2:ℕ)^j := by positivity
  have ha : 7*j+12 ≤ a := by dsimp [a,twicePivot];omega
  have hM : 151 ≤ M := by dsimp [M];omega
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs : need j ≤ S := need_le j hj
  have hf := twice_formula j hj
  change (a:ℚ) = _ at hf
  have hk' : (k:ℚ) = 2*j+(2) := by
    have h := congrArg (fun z:ℕ => (z:ℚ)) hk;push_cast at h;linarith
  apply window_away m j M (.two k (3*j-3)) hm hM (by omega) _ _ x (window_two _ _ _ _ _ _ hx hl)
  · apply (near_bounds M j 3 k (by omega) hj hk).1
    by_cases pe : a%2=0
    · have ident : 4*M+104=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+104=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_3_0_lo j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+106=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+106=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-5/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_3_1_lo j S hj' hs using 2 <;> norm_num
  · apply (near_bounds (M+1) j 3 k (by omega) hj hk).2
    by_cases pe : a%2=0
    · have ident : 4*M+104=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+104=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-1) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_3_0_hi j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+106=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+106=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-3/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_3_1_hi j S hj' hs using 2 <;> norm_num
end PascalDiagonal

namespace PascalDiagonal
theorem big_4 (m j k l s : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j)
    (hk : k+1=2*j+4) (hl : 3*j-3 ≤ l)
    (x : ℚ) (hx : ExtraSpec m k l s x) : away m j x := by
  let a := twicePivot j
  let M := (2*a-97-3)/4
  let S := (2:ℚ)^j
  have hpow : 0 < (2:ℕ)^j := by positivity
  have ha : 7*j+12 ≤ a := by dsimp [a,twicePivot];omega
  have hM : 151 ≤ M := by dsimp [M];omega
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs : need j ≤ S := need_le j hj
  have hf := twice_formula j hj
  change (a:ℚ) = _ at hf
  have hk' : (k:ℚ) = 2*j+(3) := by
    have h := congrArg (fun z:ℕ => (z:ℚ)) hk;push_cast at h;linarith
  apply window_away m j M (.two k (3*j-3)) hm hM (by omega) _ _ x (window_two _ _ _ _ _ _ hx hl)
  · apply (near_bounds M j 4 k (by omega) hj hk).1
    by_cases pe : a%2=0
    · have ident : 4*M+100=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+100=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-1) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_4_0_lo j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+102=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+102=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-3/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      convert slope_4_1_lo j S hj' hs using 2 <;> norm_num
  · apply (near_bounds (M+1) j 4 k (by omega) hj hk).2
    by_cases pe : a%2=0
    · have ident : 4*M+100=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+100=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(0) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_4_0_hi j S hj' hs using 2 <;> norm_num
    · have ident : 4*M+102=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+102=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(-1/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift,hk']
      convert slope_4_1_hi j S hj' hs using 2 <;> norm_num
end PascalDiagonal

namespace PascalDiagonal
theorem big_5 (m j k l s : ℕ) (hm : 151 ≤ m) (hj : 52 ≤ j)
    (hk : 2*j+4 ≤ k)
    (x : ℚ) (hx : ExtraSpec m k l s x) : away m j x := by
  let a := twicePivot j
  let M := (2*a-97-0)/4
  let S := (2:ℚ)^j
  have hpow : 0 < (2:ℕ)^j := by positivity
  have ha : 7*j+12 ≤ a := by dsimp [a,twicePivot];omega
  have hM : 151 ≤ M := by dsimp [M];omega
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs : need j ≤ S := need_le j hj
  have hf := twice_formula j hj
  change (a:ℚ) = _ at hf
  apply window_away m j M (.far (2*j+4)) hm hM (by omega) _ _ x (window_far _ _ _ _ _ _ hx hk)
  · apply (far_bounds M j (by omega)).1
    by_cases pe : a%2=0
    · have ident : 4*M+100=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+100=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-1) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      exact slope_5_0_lo j S hj' hs
    · have ident : 4*M+98=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+98=2*a := by exact_mod_cast ident
      have hshift : ((M:ℕ):ℚ)=6*S+shiftB j+(-1/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      exact slope_5_1_lo j S hj' hs
  · apply (far_bounds (M+1) j (by omega)).2
    by_cases pe : a%2=0
    · have ident : 4*M+100=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+100=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(0) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      exact slope_5_0_hi j S hj' hs
    · have ident : 4*M+98=2*a := by dsimp [M];omega
      have id' : (4:ℚ)*M+98=2*a := by exact_mod_cast ident
      have hshift : (((M+1):ℕ):ℚ)=6*S+shiftB j+(1/2) := by
        dsimp only [S];push_cast;linarith only [hf,id']
      rw [hshift]
      exact slope_5_1_hi j S hj' hs
end PascalDiagonal

/-! Cuts outside the bottom-row transition band. -/
namespace PascalDiagonal
open Finset OMA.S_mse_4815847

theorem base_positive (m : ℕ) (hm : 151 ≤ m) : 0 < base m := by
  let j := m+52
  have hj : 52 ≤ j := by dsimp [j];omega
  have hp := (pivot_signs j hj).1
  have hle : m ≤ pivot j := (show m ≤ j by dsimp [j];omega).trans (pivot_ge j hj).2
  have ht := hp.trans_le (gaps_antitone m (pivot j) j hm hle (by omega)).1
  unfold gap at ht;linarith [tail_nonneg m 1 j]

theorem any_balance (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (h : (∑ p ∈ (entries n).filter (fun p => ¬P p),p.1.choose p.2)=∑ p ∈ (entries n).filter P,p.1.choose p.2) :
    mass n P=2^n-n-1 := by
  have e : mass n (fun p => ¬P p)=mass n P := by unfold mass;exact_mod_cast h
  have eq := sum_filter_add_sum_filter_not (entries n) P (fun p => (p.1.choose p.2:ℤ))
  change mass n P+mass n (fun p => ¬P p)=_ at eq
  have tot := total_mass n
  simp [mass] at tot
  rw [e,tot,pow_succ] at eq;linarith

set_option maxRecDepth 30000 in
theorem four_upper (m : ℕ) (hm : 151 ≤ m) : upperGap m 4 < 0 :=
  ((gaps_antitone 151 m 4 (by decide) hm (by decide)).2).trans_lt
    (sign_neg 151 4 (by decide) (by decide))

theorem bottom_jump (m b A : ℕ) (hm : 151 ≤ m) (hb : 0 < b) (hA : 0 < A) (hAb : 4*A < b) :
    base m-totalLayers m b A 0+q m 2 0 > 0 := by
  let X := crossAt b A 0
  have J5 : 5 ≤ X 0 := by
    by_contra! h;have z := (cross_iff b A 0 0 4 hA).mp (show X 0 ≤ 4 by omega)
    simp only [zero_add,one_mul] at z;omega
  have K9 : 9 ≤ X 1 := by
    have h := (cross_summary b A 0 hA hb hAb)
    change 1 ≤ X 0 ∧ 4 ≤ b/A ∧ X 0 ≤ b/A+1 ∧ X 0+b/A ≤ X 1 ∧ _ at h
    omega
  obtain ⟨x,ht,hx⟩ := extra_spec m b A 0 hm hA hb hAb
  have h1 := tail_mono_in_j m 1 (by omega) J5
  have h2 := tail_le_double m 1 5 (by omega) (by decide) (by decide)
  have h3 := scaled_le m 1 5 (by omega) (by decide)
  norm_num [scaled] at h3
  have h4 := tail_mono_in_j m 0 (by omega) K9
  have h5 := z_upper m 9 hm
  norm_num only [pow_succ,one_mul] at h5
  have hm' : (151:ℚ) ≤ m := by exact_mod_cast hm
  have h6 : (3/4:ℚ) < q m 2 0 := by
    rw [seed_2_0 _ hm]
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show (0:ℚ) ≤ m-151 by linarith) (show (0:ℚ) ≤ m by positivity)]
  change totalLayers m b A 0=tail m 1 (X 0)+x at ht
  have h7 := hx.all_le
  change x ≤ (16/15)*tail m 0 (X 1) at h7
  linarith [base_positive m hm]

theorem before_pivot (m b A : ℕ) (d : ℤ) (hm : 151 ≤ m) (hb : 0 < b) (hA : 0 < A)
    (hAb : 4*A < b) (hd : d < startScore m b A) :
    mass (2*m) (fun p => tilt b A p ≤ d) < 2^(2*m)-2*m-1 := by
  let v := (2*m,m-2)
  have hv : v ∈ entries (2*m) := by dsimp [v,entries];simp;omega
  have hscore : tilt b A v=startScore m b A := by
    dsimp [v,tilt,startScore];push_cast [Nat.cast_sub (show 2 ≤ m by omega)];ring
  let S := (entries (2*m)).filter (fun p => tilt b A p ≤ d)
  let T := (entries (2*m)).filter (fun p => tilt b A p ≤ startScore m b A+(0:ℕ))
  have hvS : v ∉ S := by simp [S,hscore,hd.not_ge]
  have hsub : insert v S ⊆ T := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hs
    · exact mem_filter.mpr ⟨hv,by simp [hscore]⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by simpa using ((mem_filter.mp hs).2.trans hd.le)⟩
  have add := sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ × ℕ => (p.1.choose p.2:ℤ)) hsub (by intros;positivity)
  rw [sum_insert hvS] at add
  change ((2*m).choose (m-2):ℤ)+mass (2*m) (fun p => tilt b A p ≤ d) ≤ mass (2*m) (fun p => tilt b A p ≤ startScore m b A+(0:ℕ)) at add
  obtain ⟨ep,he₀,he₁,hg⟩ := stair_deficit m b A 0 hm hA (by omega) hb
  have jump := bottom_jump m b A hm hb hA hAb
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  have hchoose : q m 2 0=((2*m).choose (m-2):ℚ)/central m := by simp [q]
  rw [hchoose] at jump
  have hp : 0 < (((2:ℤ)^(2*m)-2*m-1-mass (2*m) (fun p => tilt b A p ≤ startScore m b A+(0:ℕ)) :ℤ):ℚ)/central m +
      ((2*m).choose (m-2):ℚ)/central m := by rw [hg];linarith
  rw [←add_div,div_pos_iff_of_pos_right hc] at hp
  have hh : 0 < (2:ℤ)^(2*m)-2*m-1-mass (2*m) (fun p => tilt b A p ≤ startScore m b A+(0:ℕ))+(2*m).choose (m-2) := by exact_mod_cast hp
  omega

theorem after_pivot (m b A : ℕ) (d : ℤ) (hm : 151 ≤ m) (hd : startScore m b A+b ≤ d) :
    2^(2*m)-2*m-1 < mass (2*m) (fun p => tilt b A p ≤ d) := by
  obtain ⟨e,h₁,h₂,h⟩ := diag_deficit m 4 (by omega)
  have hh := four_upper m hm
  unfold upperGap gap at hh
  have hneg : _ < (0:ℚ) := h.trans_lt (by linarith [end_small m hm e h₂])
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  have hr := neg_of_div_neg_left hneg hc.le
  have hz : (2:ℤ)^(2*m)-2*m-1-mass (2*m) (low (3*(m:ℤ)-1) (2*(m:ℤ)-(4:ℕ))) < 0 := by exact_mod_cast hr
  have hinc := mass_mono (2*m) (low (3*(m:ℤ)-1) (2*(m:ℤ)-(4:ℕ))) (fun p => tilt b A p ≤ d) (by
    intro p hp hl
    have r := (mem_filter.mp hp).1
    have hr := mem_range.mp (mem_product.mp r).1
    have h₃ : (p.1:ℤ) ≤ 2*m := by omega
    have h₄ : (p.1:ℤ)+p.2 ≤ 3*m-1 := by unfold low at hl;omega
    unfold tilt;unfold startScore at hd
    nlinarith only [hd,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℤ) A),
      mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℤ) b)])
  omega
end PascalDiagonal

open Finset OMA.S_mse_4815847
namespace PascalDiagonal

def AllWindows := ∀ (m J K L s : ℕ), 151 ≤ m → 5 ≤ J → 4 ≤ s →
  J ≤ s+1 → J+s ≤ K → K ≤ J+s+1 → K+s ≤ L → L ≤ K+s+1 →
  ∀ x : ℚ,ExtraSpec m K L s x → away m J x

theorem inside_pivot (windows : AllWindows) (m b A e : ℕ) (hm : 151 ≤ m) (hA : 0 < A)
    (he : e < b) (hslope : 4*A < b) :
    mass (2*m) (fun p => tilt b A p ≤ startScore m b A+e) ≠ (2:ℤ)^(2*m)-2*m-1 := by
  intro eq
  let X := crossAt b A e
  obtain ⟨x,ht,hx⟩ := extra_spec m b A e hm hA he hslope
  obtain ⟨eps,h₀,h₁,hd⟩ := stair_deficit m b A e hm hA (by omega) he
  rw [eq,sub_self,Int.cast_zero,zero_div,ht] at hd
  have cf := cross_summary b A e hA he hslope
  rcases cf with ⟨hJ,hq,hs₀,hs₁,hs₂,hs₃,hs₄⟩
  have ha : away m (X 0) x := by
    by_cases h : 5 ≤ X 0
    · exact windows m _ _ _ _ hm h hq hs₀ hs₁ hs₂ hs₃ hs₄ x hx
    · right
      have hc := tail_mono_in_j m 1 (by omega) (show X 0 ≤ 4 by omega)
      have hf := four_upper m hm
      unfold upperGap gap at hf ⊢
      linarith only [hx.nonneg,hc,hf]
  change 0=base m-(tail m 1 (X 0)+x)+eps at hd
  rcases ha with hp|hn
  · unfold gap at hp;linarith
  · unfold upperGap gap at hn;linarith

theorem all_tilts (windows : AllWindows) (m b A : ℕ) (d : ℤ) (hm : 151 ≤ m) (hA : 0 < A) (hslope : 4*A < b) :
    mass (2*m) (fun p => tilt b A p ≤ d) ≠ (2:ℤ)^(2*m)-2*m-1 := by
  by_cases hleft : d < startScore m b A
  · exact (before_pivot m b A d hm (by omega) hA hslope hleft).ne
  by_cases hright : startScore m b A+b ≤ d
  · exact (after_pivot m b A d hm hright).ne'
  let e := (d-startScore m b A).toNat
  have he : e < b := by dsimp [e];omega
  have hd : d=startScore m b A+(e:ℤ) := by dsimp [e];omega
  rw [hd]
  exact inside_pivot windows m b A e hm hA he hslope

theorem moderate_of_windows (windows : AllWindows) :
    OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro n hn hnEven a b d ha hb hu hv hd h32 hba hcross hz h54 hsep
  obtain ⟨m,rfl⟩ : ∃ m,n=2*m := ⟨n/2,by omega⟩
  let B := b.toNat
  let A := (a-b).toNat
  have hA : 0 < A := by dsimp [A];omega
  have hB : (B:ℤ)=b := by dsimp [B];omega
  have ha' : (B:ℤ)+A=a := by dsimp [B,A];omega
  have s : 4*A < B := by dsimp [A,B];omega
  intro heq
  have hh := any_balance (2*m) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) (by simpa only [not_le] using heq)
  have actual := all_tilts windows m B A d (by omega) hA s
  unfold tilt at actual
  rw [ha',hB] at actual
  push_cast at hh
  exact actual hh

end PascalDiagonal

namespace PascalDiagonal

theorem windows_proved : AllWindows := by
  intro m j k l s hm hj hs h0 h1 h2 h3 h4 x hx
  by_cases early : j < 52
  · exact early_away m j k l s hm hj early hs h0 h1 h2 h3 h4 x hx
  have hj' : 52 ≤ j := by omega
  have hl : 3*j-3 ≤ l := by omega
  by_cases far : 2*j+4 ≤ k
  · exact big_5 m j k l s hm hj' far x hx
  have cases : k+1=2*j+0 ∨ k+1=2*j+1 ∨ k+1=2*j+2 ∨ k+1=2*j+3 ∨ k+1=2*j+4 := by omega
  rcases cases with h|h|h|h|h
  · exact big_0 m j k l s hm hj' h hl x hx
  · exact big_1 m j k l s hm hj' h hl x hx
  · exact big_2 m j k l s hm hj' h hl x hx
  · exact big_3 m j k l s hm hj' h hl x hx
  · exact big_4 m j k l s hm hj' h hl x hx
end PascalDiagonal

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1.H2 :=
  PascalDiagonal.moderate_of_windows PascalDiagonal.windows_proved
