import Mathlib
import Mathlib.NumberTheory.LSeries.PrimesInAP
import OMAStatements.S_oeis_a375345



namespace PrimeCountdown
open OMA.S_oeis_a375345

def totalStep (T j : ℕ) := T + T.gcd j - 1

theorem b_total (n m j : ℕ) (hn : n=m+j+1) (hj : 0 < j) :
    b n (m+1) + (j-1) = totalStep (b n m+j) j := by
  have idx : n-(m+1)=j := by omega
  simp only [b,idx,totalStep,Nat.gcd_add_self_left]
  omega

theorem reverse_jump {g j U : ℕ} (hg : 1 < g) :
    (∃ T : ℕ, 0 < T ∧ T.gcd j=g ∧ totalStep T j=U) ↔
    ∃ r s : ℕ, 0 < r ∧ r.Coprime s ∧ j=g*s ∧ U+1=g*(r+1) := by
  constructor
  · rintro ⟨T,pos,h,step⟩
    obtain ⟨r,hr⟩ := Nat.gcd_dvd_left T j
    obtain ⟨s,hs⟩ := Nat.gcd_dvd_right T j
    rw [h] at hr hs
    have cg : g*(r.gcd s)=g := by simpa only [hr,hs,Nat.gcd_mul_left] using h
    have co : r.Coprime s := Nat.eq_of_mul_eq_mul_left (by omega : 0<g)
      (by simpa using cg : g*(r.gcd s)=g*1)
    have pr : 0<r := by
      by_contra! zero
      have h₀ : r=0 := by omega
      rw [h₀,Nat.mul_zero] at hr
      omega
    refine ⟨r,s,pr,co,hs,?_⟩
    simp only [totalStep,h] at step
    rw [Nat.mul_succ,←hr]
    omega
  · rintro ⟨r,s,pos,co,rfl,h⟩
    have cg : (g*r).gcd (g*s)=g := by simp only [Nat.gcd_mul_left,co.gcd_eq_one,Nat.mul_one]
    refine ⟨g*r,Nat.mul_pos (by omega) pos,cg,?_⟩
    simp only [totalStep,cg]
    rw [Nat.mul_succ] at h
    omega

theorem next_reverse_window {T j g p k : ℕ} (hg : g=T.gcd j) (hp : 1<p)
    (div : p ∣ g) (units : ∀ r, j<r → r<k → T.Coprime r) : k ≤ j+p := by
  by_contra! late
  have dj : p∣j := div.trans (hg ▸ Nat.gcd_dvd_right T j)
  have dt : p∣T := div.trans (hg ▸ Nat.gcd_dvd_left T j)
  have h := Nat.eq_one_of_dvd_coprimes (units (j+p) (by omega) late) dt (dvd_add dj (dvd_refl _))
  omega

#print axioms b_total
#print axioms reverse_jump
#print axioms next_reverse_window
end PrimeCountdown


namespace PrimeCountdown

def finish : ℕ → ℕ → ℕ
  | 0,T => T
  | j+1,T => finish j (totalStep T (j+1))

theorem step_growth {T j : ℕ} (hj : 0<j) : T ≤ totalStep T j := by
  have pos := Nat.gcd_pos_of_pos_right T hj
  unfold totalStep
  omega

theorem grows (k T : ℕ) : T ≤ finish k T := by
  induction k generalizing T with
  | zero => rfl
  | succ j ih => exact (step_growth (Nat.succ_pos j)).trans (ih _)

theorem one_step_barrier {T j B : ℕ} (hj : 0<j) (le : T ≤ B)
    (div : T.gcd j ∣ B+1) : totalStep T j ≤ B := by
  let g := T.gcd j
  have pos : 0<g := Nat.gcd_pos_of_pos_right _ hj
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left T j
  obtain ⟨b,hb⟩ := div
  change T=g*a at ha
  change B+1=g*b at hb
  have h : g*a < g*b := by omega
  have ab : a<b := Nat.lt_of_mul_lt_mul_left h
  have bound := Nat.mul_le_mul_left g (show a+1≤b by omega)
  rw [Nat.mul_succ] at bound
  change T+g-1 ≤ B
  omega

def DividesMenu (M : ℕ) : ℕ → ℕ → Prop
  | 0,_ => True
  | j+1,T => T.gcd (j+1) ∣ M ∧ DividesMenu M j (totalStep T (j+1))

theorem barrier {T k M B : ℕ} (hm : DividesMenu M k T) (le : T ≤ B)
    (div : M ∣ B+1) : finish k T ≤ B := by
  induction k generalizing T with
  | zero => exact le
  | succ k ih =>
    exact ih hm.2 (one_step_barrier (Nat.succ_pos _) le (hm.1.trans div))

/-- Extra counts the consecutive unit steps immediately above k. They
are charged to the next nonunit gcd, or to the least factor of the output. -/
theorem countdown_charge (k T extra : ℕ) (two : 2 ≤ T)
    (units : ∀ j, k<j → j≤k+extra → T.Coprime j) :
    k+extra < 2*(finish k T-T)+(finish k T).minFac := by
  induction k generalizing T extra with
  | zero =>
    simp only [finish,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    by_contra! h
    have c := units T.minFac (Nat.minFac_pos _) (by omega)
    have eq := Nat.eq_one_of_dvd_coprimes c (Nat.minFac_dvd _) (dvd_refl _)
    exact (Nat.minFac_prime (by omega : T≠1)).ne_one eq
  | succ k ih =>
    let g := T.gcd (k+1)
    have pos : 0<g := Nat.gcd_pos_of_pos_right _ (by omega)
    by_cases one : g=1
    · have st : totalStep T (k+1)=T := by change T+g-1=T; omega
      simp only [finish,st]
      have h := ih T (extra+1) two (by
        intro j lo hi
        by_cases eq : j=k+1
        · subst j; exact one
        · exact units j (by omega) (by omega))
      omega
    · have et : extra<g := by
        by_contra! h
        have c := units (k+1+g) (by omega) (by omega)
        have a : g∣T := Nat.gcd_dvd_left .. 
        have b : g∣k+1 := Nat.gcd_dvd_right ..
        exact one (Nat.eq_one_of_dvd_coprimes c a (dvd_add b (dvd_refl _)))
      let T' := totalStep T (k+1)
      have grow : T ≤ T' := step_growth (by omega)
      have h := ih T' 0 (by omega) (by intros; omega)
      have h' := grows k T'
      have eq : T'=T+g-1 := rfl
      change k+1+extra < 2*(finish k T'-T)+(finish k T').minFac
      omega

#print axioms one_step_barrier
#print axioms barrier
#print axioms countdown_charge
end PrimeCountdown

namespace PrimeCountdown
open OMA.S_oeis_a375345

theorem finish_eq_b (n m k : ℕ) (hn : n=m+k+1) :
    finish k (b n m+k) = a375345 n := by
  induction k generalizing m with
  | zero =>
    have idx : n-1=m := by omega
    simp [finish,a375345,idx]
  | succ k ih =>
    rw [finish,← b_total n m (k+1) hn (by omega)]
    exact ih (m+1) (by omega)

theorem menu_rise {k T M : ℕ} (pos : 0<M) (menu : DividesMenu M k T) :
    finish k T < T+M := by
  let B := M*(T/M)+M-1
  have rem := Nat.mod_add_div T M
  have small := Nat.mod_lt T pos
  have bval : B+1=M*(T/M)+M := by dsimp [B]; omega
  have dvs : M ∣ B+1 := ⟨T/M+1,by rw [bval,Nat.mul_succ]⟩
  have h := barrier menu (show T≤B by omega) dvs
  omega

/-- Every input past this explicit threshold gives a prime whenever all
of the gcds encountered divide M. No size cap on the input is assumed. -/
theorem prime_of_menu {n M : ℕ} (pos : 0<M) (big : 4*M+16 ≤ n)
    (menu : DividesMenu M (n-1) (n+(n-1))) : (a375345 n).Prime := by
  let T := n+(n-1)
  let H := finish (n-1) T
  have original : H=a375345 n := by
    simpa [H,T,b] using finish_eq_b n 0 (n-1) (by omega)
  have large : 2≤T := by dsimp [T]; omega
  have grow : T ≤ H := grows _ _
  have rise : H<T+M := menu_rise pos menu
  have charge := countdown_charge (n-1) T 0 large (by intros; omega)
  change n-1+0 < 2*(H-T)+H.minFac at charge
  rw [←original]
  by_contra nonprime
  have square := Nat.minFac_sq_le_self (by omega : 0<H) nonprime
  have tval : T+1=2*n := by dsimp [T]; omega
  have hp : n ≤ 2*H.minFac := by omega
  have ss := Nat.pow_le_pow_left hp 2
  have upper : 4*H ≤ 9*n := by omega
  nlinarith [Nat.mul_le_mul_right n (show 16≤n by omega)]

#print axioms finish_eq_b
#print axioms menu_rise
#print axioms prime_of_menu
end PrimeCountdown

namespace PrimeCountdown

/-- After the jump from (T,j) with divisor g, let the next jump clock be j−s.
During the intervening unit steps the total is T+g−1. The next divisor h
can be sought among divisors of the usually much smaller signed determinant. -/
theorem gap_dvd {T j g h a b s : ℕ} (Ta : T=g*a) (jb : j=g*b)
    (ts : s≤j) (ht : h ∣ T+g-1) (hj : h ∣ j-s) (hg : 0<g) :
    (h:ℤ) ∣ ((a:ℤ)+1)*s-b := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv⟩ := hj
  have Ht : (T:ℤ)+g-1=h*u := by
    have eq : T+g=h*u+1 := by omega
    have Z : (T:ℤ)+g=h*u+1 := by exact_mod_cast eq
    omega
  have Hj : (j:ℤ)-s=h*v := by
    have eq : j=h*v+s := by omega
    have Z : (j:ℤ)=h*v+s := by exact_mod_cast eq
    omega
  have Tz : (T:ℤ)=g*a := by exact_mod_cast Ta
  have jz : (j:ℤ)=g*b := by exact_mod_cast jb
  refine ⟨(b:ℤ)*u-((a:ℤ)+1)*v,?_⟩
  linear_combination (b:ℤ)*Ht-((a:ℤ)+1)*Hj-(b:ℤ)*Tz+((a:ℤ)+1)*jz

#print axioms gap_dvd
end PrimeCountdown

namespace PrimeCountdown
open OMA.S_oeis_a375345

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small : ∀ n : Fin 436, 2 ≤ n.val → (a375345 n.val).Prime := by
  decide +kernel

theorem prime_if_gcds_divide_105 {n : ℕ} (hn : 2 ≤ n)
    (menu : DividesMenu 105 (n-1) (n+(n-1))) : (a375345 n).Prime := by
  by_cases big : 436 ≤ n
  · exact prime_of_menu (by decide) big menu
  · exact small ⟨n,by omega⟩ hn

#print axioms prime_if_gcds_divide_105
end PrimeCountdown

namespace PrimeCountdown
open OMA.S_oeis_a375345

private theorem shear (d j : ℕ) : (d+2*j).gcd j=d.gcd j := by
  rw [show d+2*j=d+j+j by omega,Nat.gcd_add_self_left,Nat.gcd_add_self_left]

private theorem translate_gcd {T j q : ℕ} (big : 2*j<T) (div : T-2*j ∣ q) :
    (T+2*q).gcd (j+q)=T.gcd j := by
  let d:=T-2*j
  obtain ⟨v,hv⟩:=div
  change q=d*v at hv
  have h (v : ℕ) : d.gcd (j+d*v)=d.gcd j := by
    induction v with
    | zero => simp
    | succ v ih => rw [Nat.mul_succ,← Nat.add_assoc,Nat.gcd_add_self_right,ih]
  calc
    _ = (d+2*(j+q)).gcd (j+q) := by congr 1; dsimp [d]; omega
    _ = d.gcd (j+q) := shear .. 
    _ = d.gcd j := hv ▸ h v
    _ = (d+2*j).gcd j := (shear ..).symm
    _ = T.gcd j := by congr 1; dsimp [d]; omega

theorem prime_absorbs {H k : ℕ} (p : H.Prime) (large : k<H) : finish k H=H := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have co := p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) large)
    simp only [finish,totalStep,co.gcd_eq_one,Nat.add_sub_cancel]
    exact ih (by omega)

theorem translate_trajectory (k T : ℕ) (large : 2*k<T) (prime : (finish k T).Prime) :
    ∃ M : ℕ, 0<M ∧ (finish k T).Coprime M ∧ ∀ q, M∣q →
      finish (k+q) (T+2*q)=finish q (finish k T+2*q) := by
  induction k generalizing T with
  | zero => exact ⟨1,by decide,Nat.coprime_one_right _,by simp [finish]⟩
  | succ k ih =>
    let j := k+1
    let d := T-2*j
    let U := totalStep T j
    have tj : T≤U := step_growth (by dsimp [j]; omega)
    change (finish k U).Prime at prime
    have Hbig := grows k U
    have hd : 0<d := by dsimp [d,j]; omega
    have dh : d<finish k U := by dsimp [d,j]; omega
    have cd := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd dh)
    obtain ⟨M,mp,cm,hM⟩ := ih U (by omega) prime
    refine ⟨M*d,Nat.mul_pos mp hd,cm.mul_right cd,?_⟩
    intro q div
    have mq := (dvd_mul_right M d).trans div
    have dq := (dvd_mul_left d M).trans div
    have h : (T+2*q).gcd (j+q)=T.gcd j := translate_gcd large dq
    have pos := Nat.gcd_pos_of_pos_right T (by dsimp [j]; omega : 0<j)
    have step : totalStep (T+2*q) (j+q)=U+2*q := by
      change T+2*q+(T+2*q).gcd (j+q)-1=T+T.gcd j-1+2*q
      rw [h]
      omega
    rw [show k+1+q=(k+q)+1 by omega,finish]
    change finish (k+q) (totalStep (T+2*q) (k+q+1))=_
    rw [show k+q+1=j+q by dsimp [j]; omega,step]
    exact hM q mq

/-- Every original trajectory with a prime terminal value occurs, with both
coordinates translated, for unboundedly many inputs with a prime terminal value. -/
theorem unbounded_translates {n : ℕ} (two : 2≤n) (hp : (a375345 n).Prime)
    (N : ℕ) : ∃ q : ℕ, N<q ∧ a375345 (n+q) = a375345 n+2*q ∧
      (a375345 (n+q)).Prime := by
  let T := n+(n-1)
  let H := a375345 n
  have old : finish (n-1) T=H := by
    simpa [T,H,b] using finish_eq_b n 0 (n-1) (by omega)
  have growth := grows (n-1) T
  have three : 2<H := by rw [old] at growth; dsimp [T] at growth; omega
  obtain ⟨M,hm,co,shift⟩ := translate_trajectory (n-1) T
    (by dsimp [T]; omega) (old ▸ hp)
  rw [old] at co shift
  have hprime : H.Prime := hp
  have cop2 : H.Coprime 2 := hprime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) three)
  obtain ⟨p,large,pp,congr⟩ := Nat.forall_exists_prime_gt_and_modEq (H+2*N)
    (q:=2*M) (by omega) (cop2.mul_right co)
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (by omega : H≤p)).mp congr.symm
  let q := M*v
  have dif : p-H=2*q := by simpa [q,Nat.mul_assoc] using hv
  have total : H+2*q=p := by omega
  have lifted := shift q (dvd_mul_right M v)
  rw [total,prime_absorbs pp (by omega)] at lifted
  have eq : a375345 (n+q)=p := by
    have full := finish_eq_b (n+q) 0 (n-1+q) (by omega)
    simp only [b] at full
    rw [←full,←lifted]
    congr 1
    dsimp [T]
    omega
  exact ⟨q,by omega,eq.trans total.symm,eq ▸ pp⟩

#print axioms unbounded_translates
#print axioms translate_trajectory
end PrimeCountdown
