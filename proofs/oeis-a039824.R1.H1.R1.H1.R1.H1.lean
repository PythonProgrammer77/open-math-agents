import OMAReductions.R_oeis_a039824_R1_H1_R1_H1_R1
import Mathlib

/-!
# Propagation of weak decreases in Ralf Stephan's product

Contribution by @PythonProgrammer77 with OpenAI Codex. The upstream project supplies
Stephan's product and the ancestor reductions, including the carry-free block coefficient
theorems used below. The result here controls adjacent slopes for every row from 65 onward.
It proves the central propagation subproblem; the other conditions of the distinct-value
conjecture are outside this statement.

The proof propagates slopes outside a window about n(n−1)/2 using a telescoping convolution.
Inside the window it bounds second differences and two signed slopes by Fourier inversion.
The factors admit a real approximation near zero and cancellation at π. Rational integral
estimates separate the positive contribution from both tails for n ≥ 144. Exact extraction
of integer polynomial coefficients handles the finite bridge.

Problem source: https://oeis.org/A039824
-/

section
open Finset Polynomial OMA.S_oeis_a039824
namespace StephanTail

noncomputable def factor (i : ℕ) : ℕ[X] := 1+∑j ∈ range i, X^(2*j+1)
noncomputable def rest (n : ℕ) : ℕ[X] := ∏i ∈ Icc 2 n, factor i
noncomputable def c (p : ℕ[X]) (k : ℤ) : ℕ := if k < 0 then 0 else p.coeff k.toNat

theorem balance (i : ℕ) :
    factor i + X^2 + X^(2*i+1) = (1+X) + (factor i)*X^2 := by
  induction i with
  | zero => simp [factor];ring
  | succ i ih =>
    have step : factor (i+1)=factor i+X^(2*i+1) := by simp [factor,sum_range_succ,add_assoc]
    have power : (X:ℕ[X])^(2*(i+1)+1)=X^(2*i+1)*X^2 := by
      rw [←pow_add];congr 1
    rw [step,power]
    calc
      _ = (factor i+X^2+X^(2*i+1))+X^(2*i+1)*X^2 := by ring
      _ = _ := by rw [ih]; ring

theorem tail_balance (n : ℕ) (hn : 1≤n) :
    P (n+1)+P n*X^1+rest n*X^(2*(n+1)+1)=
    P (n+1)*X^1+P n+rest n*X^1 := by
  have spec (i : ℕ) : factor i = 1+∑j ∈ range i, X^(2*j+1) := rfl
  have step (i : ℕ) (hi : 1 ≤ i) : rest (i+1)=rest i*factor (i+1) := by
    exact prod_Icc_succ_top (by omega) factor
  have old := OMA.R_oeis_a039824_R1_H1_R1_H1_R1.restore_first_factor spec
    (show rest 1=1 by simp [rest]) step n hn
  rw [OMA.R_oeis_a039824_R1.product_step spec,old]
  let q := rest n
  let f := factor (n+1)
  let d := 2*(n+1)+1
  have bal : f+X^2+X^d=1+X+f*X^2 := balance (n+1)
  calc
    _ = q*(f+X^2+X^d) + q*X*f+q*X := by dsimp [q,f,d];ring
    _ = _ := by rw [bal];dsimp [q,f];ring

theorem endpoints (n : ℕ) (hn : 1≤n) (k : ℤ) :
    c (P (n+1)) (k+1) + c (P n) k + c (rest n) (k-2*(n+1:ℕ)) =
    c (P (n+1)) k + c (P n) (k+1) + c (rest n) k := by
  have co := congrArg (fun p : ℕ[X] => c p (k+1)) (tail_balance n hn)
  simp only [OMA.R_oeis_a039824_R1_H1_R1_H1_R1.extended_add (V:=c) (fun _ _ => rfl),
    OMA.R_oeis_a039824_R1_H1_R1_H1_R1.extended_shift (V:=c) (fun _ _ => rfl)] at co
  push_cast at *
  simp only [add_sub_cancel_right] at co
  rw [show k+1-(2*((n:ℤ)+1)+1)=k-2*((n:ℤ)+1) by ring] at co
  exact co

end StephanTail
end

section
open Finset Polynomial OMA.S_oeis_a039824
namespace StephanTail

theorem product_window (p : ℕ[X]) (i : ℕ) (k : ℤ) :
    c (p*factor i) k = c p k + ∑ j ∈ range i, c p (k-(2*(j:ℤ)+1)) := by
  induction i with
  | zero => simp [factor]
  | succ i ih =>
    have step : factor (i+1)=factor i+X^(2*i+1) := by simp [factor,sum_range_succ,add_assoc]
    rw [step,mul_add,OMA.R_oeis_a039824_R1_H1_R1_H1_R1.extended_add (V:=c) (fun _ _ => rfl),
      ih,OMA.R_oeis_a039824_R1_H1_R1_H1_R1.extended_shift (V:=c) (fun _ _ => rfl),sum_range_succ]
    push_cast;omega

noncomputable def slope (n : ℕ) (k : ℤ) : ℤ := (c (P n) (k+1):ℤ) - c (P n) k

theorem slope_window (n : ℕ) (k : ℤ) :
    slope (n+1) k = slope n k + ∑ j ∈ range (n+1), slope n (k-(2*(j:ℤ)+1)) := by
  have spec (i : ℕ) : factor i = 1+∑j ∈ range i, X^(2*j+1) := rfl
  unfold slope
  rw [OMA.R_oeis_a039824_R1.product_step spec,product_window,product_window]
  push_cast
  rw [sum_sub_distrib]
  simp_rw [show ∀ j : ℕ, k+1-(2*(j:ℤ)+1)=k-(2*j+1)+1 by intro j;ring]
  ring

/-- A positive increasing segment survives convolution up to its former end. -/
theorem lift_left (n : ℕ) (L k : ℤ) (hk : 0≤k) (hL : k≤L)
    (old : ∀ j : ℤ, 0≤j → j≤L → 0<slope n j) : 0<slope (n+1) k := by
  rw [slope_window]
  apply add_pos_of_pos_of_nonneg (old k hk hL)
  apply sum_nonneg
  intro j _
  by_cases h : 0≤k-(2*(j:ℤ)+1)
  · exact (old _ h (by omega)).le
  · unfold slope
    simp only [c,if_pos (show k-(2*(j:ℤ)+1)<0 by omega),Nat.cast_zero,sub_zero]
    positivity

/-- Beyond the old decreasing segment shifted by the degree, all summands decrease. -/
theorem lift_right (n : ℕ) (U k : ℤ) (hU : U+2*n+1≤k)
    (old : ∀ j : ℤ, U≤j → slope n j≤0) : slope (n+1) k≤0 := by
  rw [slope_window]
  apply add_nonpos (old k (by omega))
  apply sum_nonpos
  intro j hj
  have le := mem_range.mp hj
  apply old;omega

end StephanTail
end

section
open Polynomial OMA.S_oeis_a039824 Finset
namespace StephanTail

def center : ℕ → ℤ
  | 0 => 0
  | n+1 => center n+n
def left (n : ℕ) : ℤ := center n-(n:ℤ)/2
def right (n : ℕ) : ℤ := center n+(n:ℤ)/2

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
theorem base_row :
    (∀ k : ℤ, 0≤k → k≤left 64 → 0<slope 64 k) ∧
    (∀ k : ℤ, right 64≤k → slope 64 k≤0) := by
  have L : left 64=1984 := by decide
  have U : right 64=2048 := by decide
  let b : ℕ := 2^320
  let z : ℕ := ∏ i ∈ range 64, (1+b*((b^(2*(i+1))-1)/(b^2-1)))
  let val (k : ℕ) :=
    let block := (z >>> (320*16*(k/16))) % 2^(320*16)
    (block >>> (320*(k%16))) % b
  have spec (k : ℕ) : val k=(P 64).coeff k :=
    (OMA.R_oeis_a039824_R1_H1_R1_H1_R1.block_digit z 320 16 k (by decide)).trans
      (OMA.R_oeis_a039824_R1_H1_R1_H1_R1.packed_coefficient 64 320 k (by decide) (by decide))
  have calcRow : ∀ k : Fin 4097, (k.val≤1984 → val k.val < val (k.val+1)) ∧
      (2048≤k.val → val (k.val+1) ≤ val k.val) := by decide +kernel
  have formula (k : ℤ) (h : 0≤k) : slope 64 k=(val (k.toNat+1):ℤ)-val k.toNat := by
    rw [spec,spec];simp [slope,c,show ¬k+1<0 by omega,show ¬k<0 by omega,
      show (k+1).toNat=k.toNat+1 by omega]
  constructor
  · intro k low high
    rw [L] at high
    have w : val k.toNat < val (k.toNat+1) := (calcRow ⟨k.toNat,by omega⟩).1 (show k.toNat≤1984 by omega)
    rw [formula k low];omega
  · intro k high
    rw [U] at high
    by_cases bound : k≤4096
    · have w : val (k.toNat+1) ≤ val k.toNat := (calcRow ⟨k.toNat,by omega⟩).2 (show 2048≤k.toNat by omega)
      rw [formula k (by omega)];omega
    · have d := (OMA.R_oeis_a039824_R1.product_data (factor:=factor) (fun _ => rfl) 64).2
      have zero (j : ℤ) (gt : 4096<j) : c (P 64) j=0 := by
        simp only [c,if_neg (show ¬ j<0 by omega)]
        apply coeff_eq_zero_of_natDegree_lt;rw [d];omega
      simp only [slope,zero k (by omega),zero (k+1) (by omega),Nat.cast_zero,sub_zero,le_refl]

theorem chain {f : ℤ → ℤ} (a b : ℤ) (ab : a≤b)
    (h : ∀ i : ℤ, a ≤ i → i<b → f (i+1)≤f i) : f b ≤ f a := by
  have aux (j : ℕ) : a+(j:ℤ)≤b → f (a+j)≤f a := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast;intro bound
      rw [←add_assoc]
      exact (h _ (by omega) (by omega)).trans (ih (by omega))
  simpa only [show a+((b-a).toNat:ℤ)=b by omega] using aux (b-a).toNat (by omega)

/-- Two anchor slopes and decreasing slopes on a linearly wide interval in each row suffice. -/
theorem central_criterion
    (anchors : ∀ n : ℕ, 65≤n → 0<slope n (left n) ∧ slope n (right n)≤0)
    (curvature : ∀ n : ℕ, 65≤n → ∀ k : ℤ,
      center n-(3*(n:ℤ)/2+3) ≤ k → k ≤ center n+(3*(n:ℤ)/2+3) → slope n (k+1) ≤ slope n k) :
    OMA.R_oeis_a039824_R1_H1_R1_H1_R1.H1 := by
  have tails (n : ℕ) (hn : 64≤n) :
      (∀ k : ℤ, 0≤k → k≤left n → 0<slope n k) ∧
      (∀ k : ℤ, right n≤k → slope n k≤0) := by
    induction n, hn using Nat.le_induction with
    | base => exact base_row
    | succ n hn ih =>
      have hleft : left (n+1)=center n+n-((n:ℤ)+1)/2 := by simp [left,center]
      have hright : right (n+1)=center n+n+((n:ℤ)+1)/2 := by simp [right,center]
      have loc := curvature (n+1) (by omega)
      simp only [center,Nat.cast_add,Nat.cast_one] at loc
      obtain ⟨lo,hi⟩ := anchors (n+1) (by omega)
      constructor
      · intro k nonneg le
        by_cases old : k≤left n
        · exact lift_left n (left n) k nonneg old ih.1
        · apply lt_of_lt_of_le lo
          apply chain k (left (n+1)) le
          intro i a b
          dsimp [left] at old
          rw [hleft] at b
          exact loc i (by omega) (by omega)
      · intro k le
        by_cases old : right n+2*n+1≤k
        · exact lift_right n (right n) k old ih.2
        · apply le_trans _ hi
          apply chain (right (n+1)) k le
          intro i a b
          dsimp [right] at old
          rw [hright] at a
          exact loc i (by omega) (by omega)
  intro n k hn _ _ fall
  have s (j : ℕ) : slope n j=(↑((P n).coeff (j+1)):ℤ)-↑((P n).coeff j) := by
    simp only [slope,c,if_neg (show ¬(j:ℤ)+1<0 by omega),if_neg (show ¬(j:ℤ)<0 by omega),
      show ((j:ℤ)+1).toNat=j+1 by omega,Int.toNat_natCast]
  obtain ⟨l,r⟩ := tails n (by omega)
  have low : left n < (k:ℤ) := by
    by_contra! h
    have e := l k (by omega) h
    rw [s] at e;omega
  have out : slope n (k+1)≤0 := by
    by_cases h : right n≤(k:ℤ)+1
    · exact r _ h
    · have t := curvature n hn k (by dsimp [left] at low;omega) (by dsimp [right] at h;omega)
      rw [s] at t
      omega
  rw [show (k:ℤ)+1=↑(k+1:ℕ) by push_cast;rfl,s] at out
  exact_mod_cast (sub_nonpos.mp out)

end StephanTail
end

section
open Finset Polynomial OMA.S_oeis_a039824
namespace StephanTail

/-- The degree at the center of the estimates is the triangular number. -/
theorem center_eq (n : ℕ) : center n = (n.choose 2:ℕ) := by
  induction n with
  | zero => simp [center]
  | succ n ih => simp [center,ih,Nat.choose_succ_succ,add_comm]

noncomputable def rowLow (n : ℕ) := n.choose 2-(3*n/2+3)
noncomputable def rowRad (n : ℕ) := 3*n/2+3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem finite_bridge (n : ℕ) (lo : 65≤n) (hi : n≤143) :
    (0<slope n (left n) ∧ slope n (right n)≤0) ∧
    (∀ k : ℤ, center n-(3*(n:ℤ)/2+3)≤k → k≤center n+(3*(n:ℤ)/2+3) →
      slope n (k+1)≤ slope n k) := by
  let w := 840
  let b : ℕ := 2^w
  let z (m : ℕ) := ∏ i ∈ range m, (1+b*((b^(2*(i+1))-1)/(b^2-1)))
  let slice (m : ℕ) := (z m >>> (w*rowLow m)) % 2^(w*(2*rowRad m+3))
  let val (m j : ℕ) := (slice m >>> (w*j)) % b
  let cert (m : ℕ) : Bool :=
    let L := rowRad m-m/2
    let R := rowRad m+m/2
    decide (val m L < val m (L+1)) && decide (val m (R+1) ≤ val m R) &&
      (List.range (2*rowRad m+1)).all (fun j => decide (val m j+val m (j+2) ≤ 2*val m (j+1)))
  have ok : cert n = true := by
    by_cases cut : n ≤ 68
    · have group : ∀ i : Fin 4, cert (65+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-65,by omega⟩
      simpa only [show 65+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 72
    · have group : ∀ i : Fin 4, cert (69+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-69,by omega⟩
      simpa only [show 69+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 76
    · have group : ∀ i : Fin 4, cert (73+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-73,by omega⟩
      simpa only [show 73+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 80
    · have group : ∀ i : Fin 4, cert (77+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-77,by omega⟩
      simpa only [show 77+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 84
    · have group : ∀ i : Fin 4, cert (81+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-81,by omega⟩
      simpa only [show 81+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 88
    · have group : ∀ i : Fin 4, cert (85+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-85,by omega⟩
      simpa only [show 85+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 92
    · have group : ∀ i : Fin 4, cert (89+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-89,by omega⟩
      simpa only [show 89+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 96
    · have group : ∀ i : Fin 4, cert (93+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-93,by omega⟩
      simpa only [show 93+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 100
    · have group : ∀ i : Fin 4, cert (97+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-97,by omega⟩
      simpa only [show 97+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 104
    · have group : ∀ i : Fin 4, cert (101+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-101,by omega⟩
      simpa only [show 101+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 108
    · have group : ∀ i : Fin 4, cert (105+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-105,by omega⟩
      simpa only [show 105+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 112
    · have group : ∀ i : Fin 4, cert (109+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-109,by omega⟩
      simpa only [show 109+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 116
    · have group : ∀ i : Fin 4, cert (113+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-113,by omega⟩
      simpa only [show 113+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 120
    · have group : ∀ i : Fin 4, cert (117+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-117,by omega⟩
      simpa only [show 117+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 124
    · have group : ∀ i : Fin 4, cert (121+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-121,by omega⟩
      simpa only [show 121+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 128
    · have group : ∀ i : Fin 4, cert (125+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-125,by omega⟩
      simpa only [show 125+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 132
    · have group : ∀ i : Fin 4, cert (129+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-129,by omega⟩
      simpa only [show 129+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 136
    · have group : ∀ i : Fin 4, cert (133+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-133,by omega⟩
      simpa only [show 133+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 140
    · have group : ∀ i : Fin 4, cert (137+i.val)=true := by decide +kernel
      let i : Fin 4 := ⟨n-137,by omega⟩
      simpa only [show 137+i.val=n by dsimp [i];omega] using group i
    by_cases cut : n ≤ 143
    · have group : ∀ i : Fin 3, cert (141+i.val)=true := by decide +kernel
      let i : Fin 3 := ⟨n-141,by omega⟩
      simpa only [show 141+i.val=n by dsimp [i];omega] using group i
    omega
  have big : rowRad n ≤ n.choose 2 := by
    have h := (Nat.choose_succ_right_eq n 1)
    have h2 : n.choose 2*2=n*(n-1) := by
      simpa using h
    dsimp [rowRad]
    have : 10*(n-1)≤n*(n-1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have rid : (rowRad n:ℤ)=3*(n:ℤ)/2+3 := by norm_cast
  have lid : (rowLow n:ℤ)=center n-(3*(n:ℤ)/2+3) := by
    rw [center_eq,←rid];exact Nat.cast_sub big
  have width : (n+1).factorial < b := by
    have t := Nat.factorial_le (show n+1≤144 by omega)
    exact lt_of_le_of_lt t (by decide)
  have read (j : ℕ) (hj : j<2*rowRad n+3) : val n j=(P n).coeff (rowLow n+j) := by
    have dvd : b ∣ 2^(w*(2*rowRad n+3-j)) :=
      pow_dvd_pow _ (by dsimp [w];omega)
    have pow : 2^(w*(2*rowRad n+3)) = (2:ℕ)^(w*j)*2^(w*(2*rowRad n+3-j)) := by
      rw [←pow_add,←Nat.mul_add];congr 2;omega
    dsimp only [val,slice];rw [Nat.shiftRight_eq_div_pow,pow,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,
      Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,←Nat.mul_add]
    rw [←Nat.shiftRight_eq_div_pow]
    exact OMA.R_oeis_a039824_R1_H1_R1_H1_R1.packed_coefficient n w _ (by decide) width
  have formula (j : ℕ) (hj : j+1<2*rowRad n+3) :
      slope n ((rowLow n+j:ℕ):ℤ)=(val n (j+1):ℤ)-val n j := by
    rw [read _ (by omega),read _ (by omega)]
    have adj : ((rowLow n+j:ℕ):ℤ)+1=↑(rowLow n+(j+1):ℕ) := by push_cast;ring
    simp only [slope,c,adj,if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)),Int.toNat_natCast]
  have rr := rid
  have q : (n/2:ℕ)≤rowRad n := by dsimp [rowRad];omega
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  constructor
  · obtain ⟨a,b'⟩ := ok.1
    have ln : left n = ((rowLow n+(rowRad n-n/2):ℕ):ℤ) := by
      unfold left;rw [Nat.cast_add,Nat.cast_sub q,lid,rid];omega
    have rn : right n = ((rowLow n+(rowRad n+n/2):ℕ):ℤ) := by
      dsimp [right];push_cast;rw [lid,rid];omega
    rw [ln,rn,formula _ (by omega),formula _ (by omega)]
    omega
  · intro k l u
    let j := (k-(rowLow n:ℤ)).toNat
    have jj : (j:ℤ)=k-rowLow n := by dsimp [j];omega
    have lim : j<2*rowRad n+1 := by omega
    have h := ok.2 j lim
    have h1 : k=((rowLow n+j:ℕ):ℤ) := by push_cast;omega
    have h2 : k+1=((rowLow n+(j+1):ℕ):ℤ) := by push_cast;omega
    rw [h2,formula _ (by omega),h1,formula _ (by omega),show j+1+1=j+2 by omega]
    omega
end StephanTail
end

section
open MeasureTheory Polynomial Finset
open scoped Real
namespace StephanFourier

noncomputable def oscillation (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
noncomputable def wave (p : ℕ[X]) (k : ℤ) (t : ℝ) : ℝ :=
  (p.eval₂ (Nat.castRingHom ℂ) (oscillation t) * oscillation (-(k:ℝ)*t)).re

theorem orthogonal (h : ℤ) :
    (∫ t in (0:ℝ)..Real.pi, Real.cos (t*h)) = if h=0 then Real.pi else 0 := by
  by_cases z : h=0
  · simp [z]
  · have hn : (h:ℝ)≠0 := by exact_mod_cast z
    rw [if_neg z,intervalIntegral.integral_comp_mul_right Real.cos hn,integral_cos]
    simp [mul_comm Real.pi (h:ℝ),Real.sin_int_mul_pi]

theorem fourier_terms (p : ℕ[X]) (k : ℤ) (t : ℝ) :
    wave p k t = ∑ j ∈ range (p.natDegree+1), (p.coeff j:ℝ)*Real.cos (t*((j:ℤ)-k)) := by
  rw [wave,eval₂_eq_sum_range, sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  have e : (oscillation t)^j*oscillation (-(k:ℝ)*t)=oscillation (t*((j:ℤ)-k)) := by
    unfold oscillation
    rw [←Complex.exp_nat_mul,←Complex.exp_add];congr 1
    push_cast;ring
  rw [mul_assoc,e]
  have rr (v : ℝ) : (oscillation v).re=Real.cos v := Complex.exp_ofReal_mul_I_re v
  simp only [show (Nat.castRingHom ℂ) (p.coeff j)=(p.coeff j:ℂ) by rfl,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,rr]


theorem inversion (p : ℕ[X]) (k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, wave p k t)=Real.pi*(p.coeff k:ℝ) := by
  simp_rw [fourier_terms]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop : Continuous (fun t : ℝ => (p.coeff j:ℝ)*Real.cos (t*((j:ℤ)-(k:ℤ))))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  have orth (j : ℕ) : (∫ t in (0:ℝ)..Real.pi, Real.cos (t*((j:ℤ)-(k:ℤ))))=
      if j=k then Real.pi else 0 := by
    simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero,Int.natCast_inj] using orthogonal ((j:ℤ)-k)
  simp_rw [orth]
  by_cases mem : k∈range (p.natDegree+1)
  · simp [mul_ite,mem,mul_comm]
  · have h : p.natDegree<k := by rw [mem_range] at mem;omega
    simp [mul_ite,mem,coeff_eq_zero_of_natDegree_lt h]
end StephanFourier
end

section
open Finset Polynomial OMA.S_oeis_a039824
open StephanFourier
namespace StephanEstimate

theorem osc_add (a b : ℝ) : StephanFourier.oscillation (a+b)=StephanFourier.oscillation a*StephanFourier.oscillation b := by
  simp [StephanFourier.oscillation,add_mul,Complex.exp_add]

theorem osc_nat (t : ℝ) (i : ℕ) : StephanFourier.oscillation t ^ i=StephanFourier.oscillation (i*t) := by
  unfold StephanFourier.oscillation;rw [←Complex.exp_nat_mul];push_cast;congr 1;ring

theorem osc_norm (t : ℝ) : ‖StephanFourier.oscillation t‖=1 := by simp [StephanFourier.oscillation]

noncomputable def atom (i : ℕ) (t : ℝ) : ℂ :=
  StephanFourier.oscillation (-((i:ℝ)-1)*t) *
  (StephanTail.factor i).eval₂ (Nat.castRingHom ℂ) (StephanFourier.oscillation t) / (i+1)

theorem atom_expand (i : ℕ) (t : ℝ) :
    atom i t * (i+1) = StephanFourier.oscillation (-((i:ℝ)-1)*t) +
      ∑ j ∈ range i, StephanFourier.oscillation ((2*(j:ℝ)+2-i)*t) := by
  have nz : (i:ℂ)+1≠0 := by exact_mod_cast (show i+1≠0 by omega)
  rw [atom,div_mul_cancel₀ _ nz,StephanTail.factor,eval₂_add,eval₂_one,eval₂_finsetSum,mul_add,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [eval₂_pow,eval₂_X,osc_nat,←osc_add]
  congr 1;push_cast;ring

theorem symmetric_sines (m : ℕ) (t : ℝ) :
    ∑ j ∈ range m, Real.sin ((2*(j:ℝ)+1-m)*t)=0 := by
  let f (j : ℕ) := Real.sin ((2*(j:ℝ)+1-m)*t)
  have reflection : ∑ j ∈ range m, f (m-1-j) = ∑ j ∈ range m, f j :=
    Finset.sum_range_reflect f m
  have neg : ∑ j ∈ range m, f (m-1-j) = - ∑ j ∈ range m, f j := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have diff : ((m-1-j:ℕ):ℝ)=m-1-j := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
    dsimp [f];rw [diff,←Real.sin_neg];congr 1;ring
  change ∑ j ∈ range m, f j=0
  linarith

theorem imag_exact (m : ℕ) (t : ℝ) :
    (atom (m+1) t).im * (m+2) = Real.sin (((m:ℝ)+1)*t)-Real.sin (m*t) := by
  have im (t : ℝ) : (StephanFourier.oscillation t).im=Real.sin t := Complex.exp_ofReal_mul_I_im t
  have h := congrArg Complex.im (atom_expand (m+1) t)
  simp only [Complex.mul_im,Complex.add_im,Complex.natCast_im,Complex.one_im,add_zero,
    Complex.add_re,Complex.natCast_re,Complex.one_re,mul_zero,zero_add,Complex.im_sum,im] at h
  rw [sum_range_succ] at h
  push_cast at h
  simp_rw [show ∀ j : ℕ, 2*(j:ℝ)+2-((m:ℝ)+1)=2*j+1-m by intro j;ring] at h
  rw [symmetric_sines] at h
  simp only [add_sub_cancel_right,zero_add,neg_mul,Real.sin_neg] at h
  convert h using 1 <;> ring_nf

theorem imag_bound (m : ℕ) (t : ℝ) :
    |(atom (m+1) t).im| ≤ |t|/((m:ℝ)+2) := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←abs_of_nonneg (show 0≤(m:ℝ)+2 by positivity),←abs_mul,imag_exact]
  simpa only [show (((m:ℝ)+1)*t)-m*t=t by ring] using Real.abs_sin_sub_sin_le (((m:ℝ)+1)*t) (m*t)

noncomputable def phi (n : ℕ) (t : ℝ) : ℂ :=
  ∏ i ∈ range n, atom (i+1) t

theorem centered_eval (n : ℕ) (t : ℝ) :
    phi n t * ((n+1).factorial:ℂ) =
      StephanFourier.oscillation (-(StephanTail.center n:ℝ)*t) * (P n).eval₂ (Nat.castRingHom ℂ) (StephanFourier.oscillation t) := by
  induction n with
  | zero => simp [phi,StephanTail.center,StephanFourier.oscillation,P]
  | succ n ih =>
    rw [show phi (n+1) t=phi n t * atom (n+1) t by simp [phi,prod_range_succ],
      Nat.factorial_succ,OMA.R_oeis_a039824_R1.product_step (factor:=StephanTail.factor) (fun _ => rfl),eval₂_mul]
    push_cast
    have nz : (n:ℂ)+1+1≠0 := by exact_mod_cast (show n+1+1≠0 by omega)
    have e : atom (n+1) t * ((n:ℂ)+1+1)=
        StephanFourier.oscillation (-(n:ℝ)*t)*(StephanTail.factor (n+1)).eval₂ (Nat.castRingHom ℂ) (StephanFourier.oscillation t) := by
      unfold atom;push_cast;rw [div_mul_cancel₀ _ nz,add_sub_cancel_right]
    have c : -(StephanTail.center (n+1):ℝ)*t =
        -(StephanTail.center n:ℝ)*t + (-(n:ℝ)*t) := by simp [StephanTail.center];ring
    rw [c,osc_add]
    linear_combination (atom (n+1) t * ((n:ℂ)+1+1))*ih +
      (StephanFourier.oscillation (-(StephanTail.center n:ℝ)*t)*(P n).eval₂ (Nat.castRingHom ℂ) (StephanFourier.oscillation t))*e

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

def coord (i j : ℕ) : ℝ := 2*j+1-i

theorem odd_moments (i : ℕ) :
    (∑ j ∈ range i, coord i j)=0 ∧
    (∑ j ∈ range i, (coord i j)^2)=i*((i:ℝ)^2-1)/3 ∧
    (∑ j ∈ range i, (coord i j)^3)=0 ∧
    (∑ j ∈ range i, (coord i j)^4)=i*((i:ℝ)^2-1)*(3*(i:ℝ)^2-7)/15 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have shift (j : ℕ) : coord (i+1) j=coord i j-1 := by dsimp [coord];push_cast;ring
    have top : coord (i+1) i=i := by dsimp [coord];push_cast;ring
    rcases ih with ⟨a,b,c,d⟩
    simp only [sum_range_succ,top,shift,Nat.cast_succ]
    have s1 (x : ℝ) : x-1=x-1 := rfl
    have s2 (x : ℝ) : (x-1)^2=x^2-2*x+1 := by ring
    have s3 (x : ℝ) : (x-1)^3=x^3-3*x^2+3*x-1 := by ring
    have s4 (x : ℝ) : (x-1)^4=x^4-4*x^3+6*x^2-4*x+1 := by ring
    simp only [s4,s3,s2,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,
      mul_one,a,b,c,d,mul_zero]
    simp only [show coord i i=(i:ℝ)+1 by dsimp [coord];ring]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

theorem cos_upper (x : ℝ) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  have positive (u : ℝ) (hu : 0≤u) : Real.cos u ≤ 1-u^2/2+u^4/24 := by
    let f (s : ℝ) := 1-s^2/2+s^4/24-Real.cos s
    have deriv (s : ℝ) : deriv f s = Real.sin s-(s-s^3/6) := by
      dsimp [f];simp (disch := fun_prop);ring
    have monotone : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f];fun_prop) (by dsimp [f];fun_prop)
      intro s hs;rw [deriv]
      exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hs))
    have h := monotone (by simp : (0:ℝ)∈Set.Ici 0) hu hu
    dsimp [f] at h
    norm_num at h
    linarith
  by_cases h : 0≤x
  · exact positive x h
  · have h := positive (-x) (by linarith)
    rw [Real.cos_neg] at h
    nlinarith only [h]

noncomputable def innerSum (i : ℕ) (t : ℝ) := ∑ j ∈ range i, Real.cos (coord i j*t)

theorem inner_bounds (i : ℕ) (hi : 1≤ i) (t : ℝ) (h : ((i:ℝ)*t)^2≤4) :
    (i:ℝ)-i*((i:ℝ)^2-1)*t^2/6 ≤ innerSum i t ∧
    innerSum i t ≤ i-(2/15:ℝ)*i*((i:ℝ)^2-1)*t^2 := by
  obtain ⟨_,sq,_,four⟩ := odd_moments i
  have a := sum_le_sum (s:=range i) (fun j _ => Real.one_sub_sq_div_two_le_cos (x:=coord i j*t))
  have b := sum_le_sum (s:=range i) (fun j _ => cos_upper (coord i j*t))
  have su (j : ℕ) : (coord i j*t)^2/2=(coord i j)^2*(t^2/2) := by ring
  have qu (j : ℕ) : (coord i j*t)^4/24=(coord i j)^4*(t^4/24) := by ring
  simp only [su,qu,sum_add_distrib,sum_sub_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul,
    mul_one,sq,four] at a b
  have z : 0≤(i:ℝ)*((i:ℝ)^2-1)*t^2 := by
    have : (1:ℝ)≤ i := by exact_mod_cast hi
    exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) (sq_nonneg _)
  unfold innerSum
  refine ⟨by linarith,?_⟩
  have weight : (3*(i:ℝ)^2-7)*t^2 ≤ 12 := by nlinarith [sq_nonneg t]
  nlinarith only [b,mul_nonneg z (sub_nonneg.mpr weight)]

end StephanEstimate
end

section
open Finset Polynomial
open StephanFourier
namespace StephanEstimate

noncomputable def oddBlock (i : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range i, StephanFourier.oscillation ((2*j+1)*t)

theorem real_block (i : ℕ) (t : ℝ) :
    (∑ j ∈ range i, StephanFourier.oscillation (coord i j*t))=(innerSum i t:ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum,StephanFourier.oscillation,Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re,innerSum]
  · simp only [Complex.im_sum,StephanFourier.oscillation,Complex.exp_ofReal_mul_I_im,Complex.ofReal_im]
    exact symmetric_sines i t

theorem block_phase (i : ℕ) (t : ℝ) :
    oddBlock i t=StephanFourier.oscillation ((i:ℝ)*t)*(innerSum i t:ℂ) := by
  rw [←real_block,mul_sum]
  unfold oddBlock
  apply sum_congr rfl
  intro j _
  rw [←osc_add];congr 1;dsimp [coord];ring

theorem atom_norm (i : ℕ) (t : ℝ) :
    ‖atom i t‖=‖1+oddBlock i t‖/((i:ℝ)+1) := by
  unfold atom StephanTail.factor
  simp only [eval₂_add,eval₂_one,eval₂_finsetSum,eval₂_pow,eval₂_X,osc_nat,norm_div,
    norm_mul,osc_norm,one_mul]
  have den : ‖(i:ℂ)+1‖=(i:ℝ)+1 := by
    rw [show (i:ℂ)+1=((i+1:ℕ):ℂ) by push_cast;rfl,Complex.norm_natCast];push_cast;rfl
  rw [den];push_cast; rfl

theorem odd_mirror (i : ℕ) (t : ℝ) :
    oddBlock i (Real.pi-t) = -starRingEnd ℂ (oddBlock i t) := by
  unfold oddBlock;rw [map_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have oddPi : StephanFourier.oscillation ((2*(j:ℝ)+1)*Real.pi)= -1 := by
    rw [show (2*(j:ℝ)+1)*Real.pi=(j:ℝ)*(2*Real.pi)+Real.pi by ring,osc_add,←osc_nat]
    simp [StephanFourier.oscillation,Complex.exp_pi_mul_I,Complex.exp_two_pi_mul_I]
  rw [show (2*(j:ℝ)+1)*(Real.pi-t)=(2*(j:ℝ)+1)*Real.pi + (-((2*(j:ℝ)+1)*t)) by ring,osc_add,oddPi]
  simp [StephanFourier.oscillation,←Complex.exp_conj, map_ofNat]

theorem mirror_norm (i : ℕ) (t : ℝ) :
    ‖atom i (Real.pi-t)‖ = ‖1-oddBlock i t‖/((i:ℝ)+1) := by
  rw [atom_norm,odd_mirror,←sub_eq_add_neg,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj,map_one]

theorem inner_range (i : ℕ) (hi : 1 ≤ i) (t : ℝ) (w : ((i:ℝ)*t)^2≤4) :
    0≤ innerSum i t ∧ innerSum i t≤ i := by
  obtain ⟨l,h⟩ := inner_bounds i hi t w
  have i0 : (0:ℝ)≤ i := by positivity
  have i1 : (1:ℝ)≤ i := by exact_mod_cast hi
  have v : 0≤(i:ℝ)*((i:ℝ)^2-1)*t^2 := by
    exact mul_nonneg (mul_nonneg i0 (by nlinarith)) (sq_nonneg _)
  constructor
  · nlinarith only [l,mul_nonneg i0 (sub_nonneg.mpr w),mul_nonneg i0 (sq_nonneg t),i0]
  · linarith

theorem low_factor (i : ℕ) (hi : 1 ≤ i) (t : ℝ) (w : ((i:ℝ)*t)^2≤4) :
    ‖atom i t‖ ≤ Real.exp (-(2/15:ℝ)*i*(i-1)*t^2) := by
  rw [atom_norm,block_phase]
  have pos : (0:ℝ)< i+1 := by positivity
  have h := norm_add_le (1:ℂ) (StephanFourier.oscillation ((i:ℝ)*t)*(innerSum i t:ℂ))
  rw [norm_one,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inner_range i hi t w).1] at h
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ pos).mpr
  nlinarith only [h,(inner_bounds i hi t w).2]

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

/-- A variance bound about the integral center i−1, including its rare endpoint shift. -/
theorem re_lower (i : ℕ) (hi : 1 ≤ i) (t : ℝ) :
    1-((i:ℝ)^2+2*i)*t^2/6 ≤ (atom i t).re := by
  have re (v : ℝ) : (StephanFourier.oscillation v).re = Real.cos v := Complex.exp_ofReal_mul_I_re v
  have z := congrArg Complex.re (atom_expand i t)
  simp only [Complex.mul_re,Complex.add_im,Complex.natCast_im,Complex.one_im,zero_add,mul_zero,
    sub_zero,Complex.add_re,Complex.natCast_re,Complex.one_re,Complex.re_sum,re] at z
  obtain ⟨m1,m2,_,_⟩ := odd_moments i
  have sums : ∑ j ∈ range i, (2*(j:ℝ)+2-i)^2 = i*((i:ℝ)^2-1)/3+i := by
    have each (j : ℕ) : (2*(j:ℝ)+2-i)^2=(coord i j)^2+2*coord i j+1 := by dsimp [coord];ring
    simp only [each,sum_add_distrib,←mul_sum,m1,m2,sum_const,card_range,nsmul_eq_mul,mul_one,mul_zero,add_zero]
  have a := Real.one_sub_sq_div_two_le_cos (x:= -((i:ℝ)-1)*t)
  have b := sum_le_sum (s:=range i) (fun j _ => Real.one_sub_sq_div_two_le_cos (x:=(2*(j:ℝ)+2-i)*t))
  have shift (j : ℕ) : ((2*(j:ℝ)+2-i)*t)^2/2=(2*(j:ℝ)+2-i)^2*(t^2/2) := by ring
  simp only [shift,sum_sub_distrib,←sum_mul,sums,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have i1 : (1:ℝ)≤ i := by exact_mod_cast hi
  have a0 : 0≤(2*(i:ℝ)-1)*t^2 := mul_nonneg (by linarith) (sq_nonneg t)
  apply (mul_le_mul_iff_left₀ (show 0 < (i:ℝ)+1 by positivity)).mp
  nlinarith only [z,a,b,a0]

theorem harmonic (n : ℕ) (hn : 144≤n) :
    ∑ j ∈ range n, (1/(j+2:ℝ)) ≤ n/20 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sum_range_succ]
  | succ n hn ih =>
    rw [sum_range_succ];push_cast
    have h : (1:ℝ)/((n:ℝ)+2)≤1/20 := by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<n+2) (by norm_num : (0:ℝ)<20)).mpr
      have : (144:ℝ)≤n := by exact_mod_cast hn
      linarith
    linarith

theorem sum_weight (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+1)*((j:ℝ)+3) = n*(n+1:ℝ)*(2*n+7)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

theorem sum_falling (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+1)*j = ((n:ℝ)^3-n)/3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

theorem sum_sq (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+1)^2 = n*(n+1:ℝ)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

theorem sum_linear (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+1) = n*(n+1:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

end StephanEstimate
end

section
open Finset Complex
namespace StephanEstimate

theorem block_re (i : ℕ) (t : ℝ) :
    (oddBlock i t).re=innerSum i t*Real.cos (i*t) := by
  rw [block_phase,Complex.mul_re]
  have rr (u : ℝ) : (StephanFourier.oscillation u).re=Real.cos u := Complex.exp_ofReal_mul_I_re u
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,rr]
  ring

theorem block_norm (i : ℕ) (t : ℝ) : ‖oddBlock i t‖=|innerSum i t| := by
  rw [block_phase,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem difference_sq (i : ℕ) (t : ℝ) :
    ‖1-oddBlock i t‖^2=1-2*innerSum i t*Real.cos (i*t)+(innerSum i t)^2 := by
  have e := Complex.sq_norm_sub_sq_re (oddBlock i t)
  rw [block_norm,sq_abs,block_re] at e
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,block_re]
  nlinarith only [e]

theorem mirror_factor (i : ℕ) (hi : 2 ≤ i) (t : ℝ) (w : ((i:ℝ)*t)^2≤4) :
    ‖atom i (Real.pi-t)‖ ≤ (((i:ℝ)-1)/(i+1))*
      Real.exp (-((2/15:ℝ)*(i^2-4)-(i+6))*t^2/2) := by
  have h2 : (2:ℝ)≤ i := by exact_mod_cast hi
  have ip : 0 < (i:ℝ)-1 := by linarith
  have ipp : 0 < (i:ℝ)+1 := by linarith
  let S := innerSum i t
  obtain ⟨s0,si⟩ := inner_range i (by omega) t w
  change 0≤S at s0
  change S≤(i:ℝ) at si
  have deficit : (2/15:ℝ)*i*((i:ℝ)^2-1)*t^2 ≤ i-S := by linarith [(inner_bounds i (by omega) t w).2]
  have c : 1-Real.cos (i*t)≤((i:ℝ)*t)^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=(i:ℝ)*t)]
  have e : ‖1-oddBlock i t‖^2 ≤ ((i:ℝ)-1)^2 - (i-2)*(i-S)+i^3*t^2 := by
    rw [difference_sq]
    change 1-2*S*Real.cos (i*t)+S^2 ≤ _
    nlinarith only [mul_nonneg s0 (sub_nonneg.mpr si),
      mul_nonneg s0 (sub_nonneg.mpr c),mul_nonneg (sub_nonneg.mpr si) (sq_nonneg ((i:ℝ)*t))]
  have cmp1 : ((i:ℝ)-1)^2*(i^2-4)≤(i-2)*i*(i^2-1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h2) ip.le]
  have cmp2 : (i:ℝ)^3≤(i+6)*(i-1)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0≤4*(i:ℝ)-3 by linarith)]
  let A := -((2/15:ℝ)*((i:ℝ)^2-4)-(i+6))*t^2
  have sq : ‖1-oddBlock i t‖^2≤((i:ℝ)-1)^2*(1+A) := by
    dsimp [A]
    nlinarith only [e, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr deficit),
      mul_nonneg (sub_nonneg.mpr cmp1) (sq_nonneg t),mul_nonneg (sub_nonneg.mpr cmp2) (sq_nonneg t)]
  have x : ‖1-oddBlock i t‖ ≤ ((i:ℝ)-1)*Real.exp (A/2) := by
    have f : (Real.exp (A/2))^2=Real.exp A := by rw [pow_two,←Real.exp_add];congr 1;ring
    have h := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp A) (sq_nonneg ((i:ℝ)-1)))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,f]
    nlinarith only [sq,h]
  rw [mirror_norm]
  apply (div_le_iff₀ ipp).mpr
  change ‖1-oddBlock i t‖ ≤ (((i:ℝ)-1)/(i+1))*Real.exp (A/2)*(i+1)
  rw [mul_right_comm,div_mul_cancel₀ _ ipp.ne']
  exact x

end StephanEstimate
end

section
open Finset
namespace StephanEstimate
open StephanFourier

theorem chord_sq (t : ℝ) : ‖1-StephanFourier.oscillation t‖^2=2-2*Real.cos t := by
  have e := Complex.sq_norm_sub_sq_re (StephanFourier.oscillation t)
  have rr : (StephanFourier.oscillation t).re=Real.cos t := Complex.exp_ofReal_mul_I_re t
  rw [osc_norm,rr] at e
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,rr]
  nlinarith only [e]

theorem chord_double (t : ℝ) : ‖1-StephanFourier.oscillation (2*t)‖=2*|Real.sin t| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [chord_sq,Real.cos_two_mul,mul_pow,sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem geometric (i : ℕ) (t : ℝ) :
    (1-StephanFourier.oscillation (2*t))*oddBlock i t =
    StephanFourier.oscillation t*(1-StephanFourier.oscillation (2*i*t)) := by
  induction i with
  | zero => simp [oddBlock,StephanFourier.oscillation]
  | succ i ih =>
    have step : oddBlock (i+1) t=oddBlock i t+StephanFourier.oscillation ((2*i+1)*t) := by
      simp [oddBlock,sum_range_succ]
    have next : StephanFourier.oscillation ((2*(i:ℝ)+1)*t)=
        StephanFourier.oscillation t*StephanFourier.oscillation (2*i*t) := by rw [←osc_add];congr 1;ring
    have next' : StephanFourier.oscillation (2*((i:ℝ)+1)*t)=
        StephanFourier.oscillation (2*t)*StephanFourier.oscillation (2*i*t) := by rw [←osc_add];congr 1;ring
    rw [step,mul_add,ih,next];push_cast;rw [next'];ring

theorem sin_bound (i : ℕ) (t : ℝ) (hs : 0<Real.sin t) :
    ‖oddBlock i t‖ ≤ 1/Real.sin t := by
  have e := congrArg norm (geometric i t)
  simp only [norm_mul,osc_norm,one_mul,chord_double,abs_of_pos hs] at e
  have h := norm_sub_le (1:ℂ) (StephanFourier.oscillation (2*i*t))
  rw [norm_one,osc_norm] at h
  apply (le_div_iff₀ hs).mpr;nlinarith

theorem modulus_le_one (i : ℕ) (t : ℝ) : ‖atom i t‖ ≤ 1 := by
  rw [atom_norm]
  apply (div_le_iff₀ (by positivity)).mpr
  have := norm_sum_le (range i) (fun j : ℕ => StephanFourier.oscillation ((2*j+1)*t))
  simp only [osc_norm,sum_const,card_range,nsmul_eq_mul,mul_one] at this
  have h := norm_add_le (1:ℂ) (oddBlock i t)
  rw [norm_one] at h
  change ‖oddBlock i t‖≤(i:ℝ) at this
  linarith

theorem far_factor (i : ℕ) (t : ℝ) (hs : 0 < Real.sin t) :
    ‖atom i t‖ ≤ (1+1/Real.sin t)/(i+1) ∧
    ‖atom i (Real.pi-t)‖ ≤ (1+1/Real.sin t)/(i+1) := by
  rw [atom_norm,mirror_norm]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := norm_add_le (1:ℂ) (oddBlock i t)
    rw [norm_one] at h;linarith [sin_bound i t hs]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := norm_sub_le (1:ℂ) (oddBlock i t)
    rw [norm_one] at h;linarith [sin_bound i t hs]

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

theorem near_zero (n : ℕ) (hn : 144≤ n) (t : ℝ) (v : ((n:ℝ)*t)^2≤4) :
    ‖phi n t‖ ≤ Real.exp (-(n:ℝ)^3*t^2/24) := by
  have h (j : ℕ) (hj : j∈range n) : ((j+1:ℕ)*t)^2 ≤ 4 := by
    have p : (j+1:ℝ)≤ n := by exact_mod_cast mem_range.mp hj
    push_cast
    have a : (j+1:ℝ)^2≤(n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0≤(n:ℝ)+(j+1) by positivity)]
    nlinarith only [v,mul_le_mul_of_nonneg_right a (sq_nonneg t)]
  rw [phi,norm_prod]
  calc
    _ ≤ ∏ j ∈ range n, Real.exp (-(2/15:ℝ)*((j:ℝ)+1)*j*t^2) := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro j hj
      simpa using low_factor (j+1) (by omega) t (h j hj)
    _ = Real.exp (-(2/15:ℝ)*(((n:ℝ)^3-n)/3)*t^2) := by
      rw [←Real.exp_sum];congr 1
      simp_rw [show ∀ j : ℕ, -(2/15:ℝ)*((j:ℝ)+1)*j*t^2=(((j:ℝ)+1)*j)*(-(2/15:ℝ)*t^2) by intro j;ring]
      rw [←sum_mul,sum_falling];ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h4 : (4:ℝ)≤ n := by exact_mod_cast (show 4≤ n by omega)
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h4) (show 0≤(n:ℝ)+4 by positivity))
        (mul_nonneg (n.cast_nonneg (α:=ℝ)) (sq_nonneg t))]

theorem mirror_first (t : ℝ) : ‖atom 1 (Real.pi-t)‖ ≤ |t|/2 := by
  rw [mirror_norm];norm_num only [Nat.cast_one,one_add_one_eq_two]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have sq := difference_sq 1 t
  norm_num [innerSum,coord] at sq
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x:=t)]

theorem outside_first (m : ℕ) :
    (∏ j ∈ range m, ((j:ℝ)+1)/((j:ℝ)+3))=2/(((m:ℝ)+1)*(m+2)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_range_succ,ih];push_cast
    field_simp;ring

theorem mirror_weight (m : ℕ) :
    ∑ j ∈ range m, ((2/15:ℝ)*(((j:ℝ)+2)^2-4)-(j+2+6)) =
    (2/15:ℝ)*(((m:ℝ)+1)*(m+2)*(2*(m+1)+1)/6-1-4*m) -
      (((m:ℝ)+1)*(m+2)/2-1+6*m) := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ,ih];push_cast;ring

theorem near_pi (n : ℕ) (hn : 144≤ n) (t : ℝ) (v : ((n:ℝ)*t)^2≤4) :
    ‖phi n (Real.pi-t)‖ ≤ |t|/((n:ℝ)*(n+1))*Real.exp (-(n:ℝ)^3*t^2/50) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  let h (j : ℕ) := -((2/15:ℝ)*(((j:ℝ)+2)^2-4)-(j+2+6))*t^2/2
  have sub (j : ℕ) (hj : j∈range m) : (((j+1+1:ℕ):ℝ)*t)^2≤4 := by
    have le : (j+2:ℕ)≤ m+1 := by have := mem_range.mp hj;omega
    have le' : (j+2:ℝ)≤ m+1 := by exact_mod_cast le
    push_cast at v ⊢
    nlinarith only [v,mul_nonneg (mul_nonneg (sub_nonneg.mpr le') (show 0≤((m:ℝ)+1)+(j+2) by positivity)) (sq_nonneg t)]
  have prod : (∏ j ∈ range m, ‖atom (j+1+1) (Real.pi-t)‖) ≤
      ∏ j ∈ range m, (((j:ℝ)+1)/(j+3))*Real.exp (h j) := by
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro j hj
    have z := mirror_factor (j+1+1) (by omega) t (sub j hj)
    push_cast at z
    unfold h
    convert z using 1 <;> first | rfl | ring_nf
  have weight : ((m:ℝ)+1)^3/25 ≤ ∑ j ∈ range m, ((2/15:ℝ)*(((j:ℝ)+2)^2-4)-(j+2+6)) := by
    rw [mirror_weight]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 143≤ m by omega)
    push_cast;rw [←sub_nonneg];ring_nf;positivity
  have expo : (∑ j ∈ range m, h j)≤ -((m:ℝ)+1)^3*t^2/50 := by
    simp only [h,show ∀ x : ℝ, -x*t^2/2=x*(-t^2/2) by intro x;ring,←sum_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr weight) (sq_nonneg t)]
  rw [prod_mul_distrib, outside_first,←Real.exp_sum] at prod
  rw [phi,norm_prod,prod_range_succ']
  have all := mul_le_mul prod (mirror_first t) (norm_nonneg _) (by positivity)
  push_cast
  apply all.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expo) (by positivity : 0≤ |t|/(((m:ℝ)+1)*(m+1+1))))
  apply le_of_eq
  field_simp;ring

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

theorem relative_product (n : ℕ) (a : ℕ→ℂ) :
    ‖(∏ j ∈ range n, a j)-1‖ ≤ Real.exp (∑ j ∈ range n, ‖a j-1‖)-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := ∏ j ∈ range n, a j
    let E := Real.exp (∑ j ∈ range n, ‖a j-1‖)
    have old : ‖z-1‖ ≤ E-1 := ih
    have zle : ‖z‖≤ E := by
      have e := norm_add_le (z-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at e;linarith
    have step := norm_add_le (z*(a n-1)) (z-1)
    rw [norm_mul,show z*(a n-1)+(z-1)=z*a n-1 by ring] at step
    have pe : 0≤ E := (Real.exp_pos _).le
    rw [prod_range_succ,sum_range_succ,Real.exp_add]
    change ‖z*a n-1‖≤ E*Real.exp ‖a n-1‖-1
    nlinarith only [step,old,mul_le_mul_of_nonneg_right zle (norm_nonneg (a n-1)),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp ‖a n-1‖) pe]

theorem normalized_error (a : ℂ) (pos : 0 < a.re) :
    ‖a/(a.re:ℂ)-1‖ = |a.im|/a.re := by
  have z : (a.re:ℂ)≠0 := by exact_mod_cast pos.ne'
  rw [div_sub_one z, norm_div,Complex.norm_of_nonneg pos.le]
  have e : a-(a.re:ℂ)=(a.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

noncomputable def realProduct (n : ℕ) (t : ℝ) := ∏ j ∈ range n, (atom (j+1) t).re

theorem small_atom (n i : ℕ) (hn : 144≤ n) (hi : 1 ≤ i) (ins : i≤ n)
    (t : ℝ) (t0 : 0≤ t) (v : (n:ℝ)*t≤1) :
    ((i:ℝ)^2+2*i)*t^2/6 ≤ 17/100 ∧ 83/100 ≤ (atom i t).re := by
  have nt0 : 0 ≤ (n:ℝ)*t := by positivity
  have nit : (i:ℝ)*t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast ins) t0).trans v
  have nt : (144:ℝ)≤ n := by exact_mod_cast hn
  have rt : t≤1/144 := by nlinarith only [v,mul_nonneg (sub_nonneg.mpr nt) t0]
  have it : 0≤(i:ℝ)*t := by positivity
  have b : ((i:ℝ)^2+2*i)*t^2/6≤17/100 := by
    nlinarith only [mul_le_mul nit nit it zero_le_one,mul_le_mul nit rt t0 zero_le_one]
  exact ⟨b,by linarith [re_lower i hi t]⟩

theorem small_relative (n : ℕ) (hn : 144≤ n) (t : ℝ) (t0 : 0≤ t) (v : (n:ℝ)*t≤1) :
    ‖phi n t-(realProduct n t:ℂ)‖ ≤ realProduct n t*(7/100*(n:ℝ)*t) := by
  let a (j : ℕ) := atom (j+1) t
  let b (j : ℕ) := a j / ((a j).re:ℂ)
  have lb (j : ℕ) (hj : j∈range n) : 83/100 ≤ (a j).re :=
    (small_atom n (j+1) hn (by omega) (mem_range.mp hj) t t0 v).2
  have err (j : ℕ) (hj : j∈range n) :
      ‖b j-1‖ ≤ (100/83*t)*(1/(j+2:ℝ)) := by
    have p : 0<(a j).re := by linarith [lb j hj]
    rw [show b j=a j/((a j).re:ℂ) by rfl,normalized_error _ p]
    apply (div_le_iff₀ p).mpr
    have d : 0<(j:ℝ)+2 := by positivity
    have h := imag_bound j t
    rw [abs_of_nonneg t0] at h
    change |(a j).im|≤ t/((j:ℝ)+2) at h
    apply h.trans
    field_simp
    nlinarith [mul_nonneg t0 (sub_nonneg.mpr (lb j hj))]
  let S := ∑ j ∈ range n, ‖b j-1‖
  have bound : S ≤ 5/83*(n:ℝ)*t := by
    have h := sum_le_sum err
    rw [←mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left (harmonic n hn) (show 0≤100/83*t by positivity)
    dsimp [S];linarith
  have small : S ≤ 5/83 := by nlinarith only [bound,v]
  have ex : Real.exp S-1 ≤ 7/100*(n:ℝ)*t := by
    have h := Real.add_one_le_exp (-S)
    rw [Real.exp_neg] at h
    have H := (le_inv_comm₀ (by linarith : 0 < -S+1) (Real.exp_pos S)).mp h
    have bound' : 1/(-S+1) ≤ 1+7/100*(n:ℝ)*t := by
      apply (div_le_iff₀ (show 0 < -S+1 by linarith)).mpr
      nlinarith only [bound, mul_nonneg (sub_nonneg.mpr small) (mul_nonneg (n.cast_nonneg (α:=ℝ)) t0),
        mul_nonneg (n.cast_nonneg (α:=ℝ)) t0]
    rw [←one_div] at H
    linarith
  let R := realProduct n t
  have rp : 0< R := Finset.prod_pos (fun j hj => by exact lt_of_lt_of_le (by norm_num : (0:ℝ)<83/100) (lb j hj))
  have product : phi n t = (R:ℂ)*(∏ j ∈ range n, b j) := by
    dsimp only [R,realProduct,phi];push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have p : ((a j).re:ℂ)≠0 := by exact_mod_cast (show 0<(a j).re by linarith [lb j hj]).ne'
    dsimp only [b]
    change a j=((a j).re:ℂ)*(a j/((a j).re:ℂ))
    field_simp
  rw [product,show (R:ℂ)*(∏ j ∈ range n, b j)-(R:ℂ)=(R:ℂ)*((∏ j ∈ range n,b j)-1) by ring,norm_mul,Complex.norm_of_nonneg rp.le]
  exact mul_le_mul_of_nonneg_left ((relative_product n b).trans ex) rp.le

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

theorem exp_lower_linear (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 17/100) :
    Real.exp (-(100/83)*x) ≤ 1-x := by
  rw [neg_mul, Real.exp_neg, ←one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (100/83*x)) (show 0≤1-x by linarith)
  nlinarith only [h, mul_nonneg x0 (sub_nonneg.mpr x1)]

theorem positive_lower (n : ℕ) (hn : 144 ≤ n) (t : ℝ) (t0 : 0 ≤ t) (v : (n:ℝ)*t ≤ 1) :
    Real.exp (-(7/100)*(n:ℝ)^3*t^2) ≤ realProduct n t := by
  let w (j : ℕ) := ((j:ℝ)+1)*(j+3)*(t^2/6)
  have wdef (j : ℕ) : w j = (((j+1:ℕ):ℝ)^2+2*(j+1:ℕ))*t^2/6 := by dsimp [w];push_cast;ring
  have bound : (100/83:ℝ)*((n:ℝ)*(n+1)*(2*n+7)/36) ≤ 7/100*(n:ℝ)^3 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
    push_cast;rw [←sub_nonneg];ring_nf;positivity
  have total : (∑ j ∈ range n, -(100/83:ℝ)*w j) = -(100/83:ℝ)*((n:ℝ)*(n+1)*(2*n+7)/36)*t^2 := by
    simp only [←mul_sum, w, ←sum_mul, sum_weight];ring
  calc
    _ ≤ Real.exp (∑ j ∈ range n, -(100/83:ℝ)*w j) := by
      rw [total];apply Real.exp_le_exp.mpr;nlinarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg t)]
    _ = ∏ j ∈ range n, Real.exp (-(100/83:ℝ)*w j) := Real.exp_sum _ _
    _ ≤ realProduct n t := by
      apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
      intro j hj
      have h := small_atom n (j+1) hn (by omega) (mem_range.mp hj) t t0 v
      rw [←wdef] at h
      have e := exp_lower_linear (w j) (by dsimp [w];positivity) h.1
      exact e.trans (by rw [wdef];exact re_lower (j+1) (by omega) t)

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

theorem last_quarter (n : ℕ) (hn : 144 ≤ n) (t B K : ℝ) (B0 : 0 ≤ B)
    (first : ‖atom 1 t‖ ≤ K)
    (last : ∀ i : ℕ, 3*(n:ℝ)/4 ≤ i → ‖atom i t‖ ≤ B) :
    ‖phi n t‖ ≤ K * B^(n/4) := by
  let m := n/4
  let a := n-m-1
  have total : (a+1)+m = n := by dsimp [a,m];omega
  have size : 3*(n:ℝ) ≤ 4*(a+1:ℕ) := by
    exact_mod_cast (show 3*n ≤ 4*(a+1) by dsimp [a,m];omega)
  have pre : (∏ j ∈ range (a+1), ‖atom (j+1) t‖) ≤ K := by
    rw [prod_range_succ']
    have h := prod_le_one (s:=range a) (fun j _ => norm_nonneg (atom (j+1+1) t))
      (fun j _ => modulus_le_one (j+1+1) t)
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans first
  have post : (∏ j ∈ range m, ‖atom (a+1+j+1) t‖) ≤ B^m := by
    calc
      _ ≤ ∏ _j ∈ range m, B := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro j _
        apply last
        push_cast at size ⊢
        linarith [Nat.cast_nonneg (α:=ℝ) j]
      _ = _ := by simp
  rw [phi,norm_prod]
  conv_lhs => rw [←total,prod_range_add]
  exact mul_le_mul pre post (by positivity) (le_trans (norm_nonneg _) first)

theorem far_middle (n : ℕ) (hn : 144 ≤ n) (t : ℝ) (ht : 0 < t) (ts : t ≤ 1/16) :
    ‖phi n t‖ ≤ (3/(2*(n:ℝ)*t))^(n/4) ∧
    ‖phi n (Real.pi-t)‖ ≤ t/2*(3/(2*(n:ℝ)*t))^(n/4) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have cube : t^3 ≤ (1/16:ℝ)^2*t := by
    have h := mul_le_mul ts ts ht.le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le]
  have sint : (16/17:ℝ)*t ≤ Real.sin t := by linarith [Real.sin_ge_sub_cube ht.le]
  have sp : 0 < Real.sin t := by linarith [sint,ht]
  have inv : 1/Real.sin t ≤ 17/(16*t) := by
    apply (div_le_div_iff₀ sp (by positivity)).mpr;linarith
  have num : 1+1/Real.sin t ≤ 9/(8*t) := by
    apply (show 1+1/Real.sin t ≤ 1+17/(16*t) by linarith only [inv]).trans
    field_simp;linarith
  have both (i : ℕ) (hi : 3*(n:ℝ)/4 ≤ i) : (1+1/Real.sin t)/(i+1) ≤ 3/(2*(n:ℝ)*t) := by
    apply (div_le_div_of_nonneg_right num (by positivity : 0≤(i:ℝ)+1)).trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    field_simp
    linarith only [hi]
  constructor
  · simpa using last_quarter n hn t (3/(2*(n:ℝ)*t)) 1 (by positivity) (modulus_le_one 1 t)
      (fun i hi => (far_factor i t sp).1.trans (both i hi))
  · exact last_quarter n hn _ _ _ (by positivity) (by simpa [abs_of_pos ht] using mirror_first t)
      (fun i hi => (far_factor i t sp).2.trans (both i hi))

theorem far_outer (n : ℕ) (hn : 144 ≤ n) (t : ℝ) (ht : 1/16 ≤ t) (tp : t ≤ Real.pi/2) :
    ‖phi n t‖ ≤ (1/6:ℝ)^(n/4) ∧ ‖phi n (Real.pi-t)‖ ≤ (1/6:ℝ)^(n/4) := by
  have s : (1/17:ℝ) ≤ Real.sin t := by
    apply le_trans _ (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) tp ht)
    linarith [Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 1/16)]
  have sp : 0 < Real.sin t := by linarith
  have inv : 1/Real.sin t ≤ 17 := (div_le_iff₀ sp).mpr (by linarith)
  have both (i : ℕ) (hi : 3*(n:ℝ)/4 ≤ i) : (1+1/Real.sin t)/(i+1) ≤ 1/6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (144:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  constructor
  · simpa using last_quarter n hn t (1/6) 1 (by norm_num) (modulus_le_one 1 t)
      (fun i hi => (far_factor i t sp).1.trans (both i hi))
  · simpa using last_quarter n hn (Real.pi-t) (1/6) 1 (by norm_num) (modulus_le_one 1 _)
      (fun i hi => (far_factor i t sp).2.trans (both i hi))

end StephanEstimate
end

section
open Finset Polynomial OMA.S_oeis_a039824
open MeasureTheory
namespace StephanEstimate
open StephanFourier
noncomputable def shifted (n : ℕ) (d t : ℝ) : ℂ := phi n t * StephanFourier.oscillation (-d*t)
noncomputable def bending (n : ℕ) (d t : ℝ) : ℝ := (2-2*Real.cos t)*(shifted n d t).re
noncomputable def rising (n : ℕ) (d t : ℝ) : ℝ := 2*Real.sin (t/2)*(shifted n d t).im

theorem wave_center (n k : ℕ) (t : ℝ) :
    wave (P n) k t = ((n+1).factorial:ℝ)*(shifted n ((k:ℝ)-StephanTail.center n) t).re := by
  have h := congrArg (fun x : ℂ => x*StephanFourier.oscillation (-((k:ℝ)-StephanTail.center n)*t)) (centered_eval n t)
  try dsimp only at h
  rw [show StephanFourier.oscillation (-(StephanTail.center n:ℝ)*t)*(P n).eval₂ (Nat.castRingHom ℂ) (StephanFourier.oscillation t)*
      StephanFourier.oscillation (-((k:ℝ)-StephanTail.center n)*t) =
      (P n).eval₂ (Nat.castRingHom ℂ) (StephanFourier.oscillation t)*
      (StephanFourier.oscillation (-(StephanTail.center n:ℝ)*t)*StephanFourier.oscillation (-((k:ℝ)-StephanTail.center n)*t)) by ring,
      ←osc_add, show -(StephanTail.center n:ℝ)*t + -((k:ℝ)-StephanTail.center n)*t = -(k:ℝ)*t by ring] at h
  rw [show phi n t*((n+1).factorial:ℂ)*StephanFourier.oscillation (-((k:ℝ)-StephanTail.center n)*t) =
      ((n+1).factorial:ℂ)*shifted n ((k:ℝ)-StephanTail.center n) t by unfold shifted;ring] at h
  simpa [wave,Complex.mul_re] using (congrArg Complex.re h.symm)

theorem shifted_add (n : ℕ) (d e t : ℝ) : shifted n (d+e) t =
    shifted n d t * StephanFourier.oscillation (-e*t) := by
  unfold shifted;rw [show -(d+e)*t= -d*t+ -e*t by ring,osc_add,mul_assoc]

theorem shifts (n : ℕ) (d e t : ℝ) :
    (shifted n (d-e) t).re = (shifted n d t).re*Real.cos (e*t)-(shifted n d t).im*Real.sin (e*t) ∧
    (shifted n (d+e) t).re = (shifted n d t).re*Real.cos (e*t)+(shifted n d t).im*Real.sin (e*t) := by
  have re (v : ℝ) : (StephanFourier.oscillation v).re = Real.cos v := Complex.exp_ofReal_mul_I_re v
  have im (v : ℝ) : (StephanFourier.oscillation v).im = Real.sin v := Complex.exp_ofReal_mul_I_im v
  constructor
  · rw [sub_eq_add_neg,shifted_add,Complex.mul_re,re,im,neg_neg]
  · rw [shifted_add,Complex.mul_re,re,im,neg_mul,Real.cos_neg,Real.sin_neg];ring

theorem wave_cont (n k : ℕ) : Continuous (wave (P n) k) := by
  simp_rw [funext (fourier_terms (P n) k)];fun_prop

theorem bend_inversion (n k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, ((n+1).factorial:ℝ)*bending n ((k:ℝ)+1-StephanTail.center n) t) =
      Real.pi*(2*((P n).coeff (k+1):ℝ)-((P n).coeff k:ℝ)-((P n).coeff (k+2):ℝ)) := by
  let d : ℝ := (k:ℝ)+1-StephanTail.center n
  have point (t : ℝ) : ((n+1).factorial:ℝ)*bending n d t =
      2*wave (P n) (k+1:ℕ) t-wave (P n) k t-wave (P n) (k+2:ℕ) t := by
    rw [wave_center,wave_center,wave_center]
    have h := shifts n d 1 t
    push_cast
    rw [show (k:ℝ)-StephanTail.center n=d-1 by dsimp [d];ring,
      show (k:ℝ)+2-StephanTail.center n=d+1 by dsimp [d];ring]
    change _ = 2*(_*(shifted n d t).re)-_-_
    simp only [one_mul] at h
    rw [h.1,h.2];unfold bending;ring
  conv_lhs => enter [1,t];rw [show (k:ℝ)+1-StephanTail.center n=d by rfl,point]
  have c := (wave_cont n (k+1)).const_mul 2
  have subc : Continuous (fun t => 2*wave (P n) (k+1:ℕ) t-wave (P n) k t) := c.sub (wave_cont n k)
  rw [intervalIntegral.integral_sub (subc.intervalIntegrable _ _) ((wave_cont n (k+2)).intervalIntegrable _ _),
    intervalIntegral.integral_sub (c.intervalIntegrable _ _) ((wave_cont n k).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,inversion,inversion,inversion];ring

theorem rise_inversion (n k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, ((n+1).factorial:ℝ)*rising n ((k:ℝ)+1/2-StephanTail.center n) t) =
      Real.pi*(((P n).coeff (k+1):ℝ)-((P n).coeff k:ℝ)) := by
  let d : ℝ := (k:ℝ)+1/2-StephanTail.center n
  have point (t : ℝ) : ((n+1).factorial:ℝ)*rising n d t =
      wave (P n) (k+1:ℕ) t-wave (P n) k t := by
    rw [wave_center,wave_center]
    have h := shifts n d (1/2) t
    push_cast
    rw [show (k:ℝ)-StephanTail.center n=d-1/2 by dsimp [d];ring,
      show (k:ℝ)+1-StephanTail.center n=d+1/2 by dsimp [d];ring,h.1,h.2]
    unfold rising;rw [show (1/2:ℝ)*t=t/2 by ring];ring
  conv_lhs => enter [1,t];rw [show (k:ℝ)+1/2-StephanTail.center n=d by rfl,point]
  rw [intervalIntegral.integral_sub ((wave_cont n (k+1)).intervalIntegrable _ _) ((wave_cont n k).intervalIntegrable _ _),
    inversion,inversion];ring

end StephanEstimate
end

section
open Finset
namespace StephanEstimate

noncomputable def scale (n : ℕ) : ℝ := (n:ℝ)*Real.sqrt n/3

theorem scale_pos (n : ℕ) (hn : 144 ≤ n) : 0 < scale n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold scale;positivity

theorem scale_sq (n : ℕ) : (scale n)^2=(n:ℝ)^3/9 := by
  unfold scale;rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)];ring

theorem scale_ge (n : ℕ) (hn : 144 ≤ n) : 4*(n:ℝ) ≤ scale n := by
  have h : (144:ℝ) ≤ n := by exact_mod_cast hn
  have r : (12:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  unfold scale;nlinarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n)]

theorem exp_poly (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 5/2) :
    (1-(63/100:ℝ)*u^2/8)^8 ≤ Real.exp (-(63/100)*u^2) := by
  have us := mul_le_mul h1 h1 h0 (by norm_num)
  have b : 0 ≤ 1-(63/100:ℝ)*u^2/8 := by nlinarith only [us]
  have e := Real.add_one_le_exp (-(63/100:ℝ)*u^2/8)
  have h := pow_le_pow_left₀ b (show 1-(63/100:ℝ)*u^2/8 ≤ Real.exp (-(63/100:ℝ)*u^2/8) by linarith) 8
  rw [←Real.exp_nat_mul] at h
  convert h using 1 <;> first | rfl | congr 1 <;> norm_num <;> ring

theorem product_poly (n : ℕ) (hn : 144 ≤ n) (t : ℝ) (t0 : 0 ≤ t) (hu : scale n*t ≤ 5/2) :
    (1-(63/100:ℝ)*(scale n*t)^2/8)^8 ≤ realProduct n t := by
  have v : (n:ℝ)*t ≤ 1 := by nlinarith only [hu, mul_le_mul_of_nonneg_right (scale_ge n hn) t0]
  apply (exp_poly _ (mul_nonneg (scale_pos n hn).le t0) hu).trans
  convert positive_lower n hn t t0 v using 1 <;> first | rfl | congr 1 <;> rw [mul_pow,scale_sq] <;> ring

theorem kernel_lower (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ 1/16) :
    99/100*t ≤ 2*Real.sin (t/2) ∧ 99/100*t^2 ≤ 2-2*Real.cos t := by
  have ts := mul_le_mul hs hs ht (by norm_num)
  have cb := mul_le_mul_of_nonneg_right ts ht
  have z := Real.sin_ge_sub_cube (x:=t/2) (by linarith)
  have s : 999/1000*t ≤ 2*Real.sin (t/2) := by nlinarith only [cb,z,ht]
  have d : 2-2*Real.cos t=(2*Real.sin (t/2))^2 := by
    rw [show t=2*(t/2) by ring,Real.cos_two_mul]
    have h := Real.sin_sq_add_cos_sq (t/2)
    rw [show 2*(t/2)/2=t/2 by ring];nlinarith only [h]
  rw [d]
  constructor
  · linarith
  · have p := mul_le_mul s s (by positivity) ((by linarith : 0 ≤ 2*Real.sin (t/2)))
    nlinarith only [p,sq_nonneg t]

end StephanEstimate
end

section
open Finset MeasureTheory
namespace StephanEstimate

noncomputable def coreMass (u : ℝ) := u^2*(1-(63/100:ℝ)*u^2/8)^8

theorem mass_moment (j : ℕ) :
    (∫ u in (0:ℝ)..5/2, u^j*(1-(63/100:ℝ)*u^2/8)^8) =
      ∑ k ∈ range 9, (Nat.choose 8 k:ℝ)*(-(63/800:ℝ))^k*((5/2:ℝ)^(j+2*k+1)/(j+2*k+1)) := by
  let c (k : ℕ) := (Nat.choose 8 k:ℝ)*(-(63/800:ℝ))^k
  have expand (u : ℝ) : u^j*(1-(63/100:ℝ)*u^2/8)^8 =
      ∑ k ∈ range 9, c k * u^(j+2*k) := by
    simp only [c, pow_add,pow_mul,show (1-(63/100:ℝ)*u^2/8) = (-(63/800:ℝ)*u^2)+1 by ring,
      add_pow,one_pow,mul_one,Finset.mul_sum,mul_pow, nsmul_eq_mul, Nat.cast_ofNat]
    apply sum_congr rfl
    intro k _
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous (fun u : ℝ => c k *u^(j+2*k))).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [c]

theorem core_integral : (26/100:ℝ) ≤ ∫ u in (0:ℝ)..5/2, 99/100*(39/100)*coreMass u := by
  simp only [coreMass,intervalIntegral.integral_const_mul,mass_moment]
  norm_num [sum_range_succ,Nat.choose]

theorem bend_integral : (57/100:ℝ) ≤ ∫ u in (0:ℝ)..5/2, 99/100*coreMass u*(975/1000-8/100*u^2) := by
  have e (u : ℝ) : 99/100*coreMass u*(975/1000-8/100*u^2) =
      (99/100*(975/1000))*(u^2*(1-(63/100:ℝ)*u^2/8)^8)-
      (99/100*(8/100))*(u^4*(1-(63/100:ℝ)*u^2/8)^8) := by unfold coreMass;ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop)]
  simp only [intervalIntegral.integral_const_mul,mass_moment]
  norm_num [sum_range_succ,Nat.choose]

end StephanEstimate
end

section
namespace StephanEstimate
open StephanFourier
theorem phase_error (n : ℕ) (hn : 144 ≤ n) (d t : ℝ) (ht : 0 ≤ t) (v : (n:ℝ)*t ≤ 1) :
    |(shifted n d t).re-realProduct n t*Real.cos (d*t)| ≤ realProduct n t*(7/100*(n:ℝ)*t) ∧
    |(shifted n d t).im+realProduct n t*Real.sin (d*t)| ≤ realProduct n t*(7/100*(n:ℝ)*t) := by
  let z := shifted n d t - (realProduct n t:ℂ)*StephanFourier.oscillation (-d*t)
  have norm : ‖z‖ ≤ realProduct n t*(7/100*(n:ℝ)*t) := by
    unfold z shifted
    rw [←sub_mul,norm_mul,osc_norm,mul_one];exact small_relative n hn t ht v
  have a := (Complex.abs_re_le_norm z).trans norm
  have b := (Complex.abs_im_le_norm z).trans norm
  have re (v : ℝ) : (StephanFourier.oscillation v).re=Real.cos v := Complex.exp_ofReal_mul_I_re v
  have im (v : ℝ) : (StephanFourier.oscillation v).im=Real.sin v := Complex.exp_ofReal_mul_I_im v
  simpa [z,Complex.mul_re,Complex.mul_im,re,im,neg_mul] using And.intro a b

theorem cos_margin (a v u : ℝ) (ha : |a| ≤ 153/100*v) (hv : 0 ≤ v)
    (hvu : v ≤ u/4) :
    975/1000-8/100*u^2 ≤ Real.cos a-7/100*v := by
  have h : |a| ≤ 153/400*u := by linarith
  have s := mul_le_mul h h (abs_nonneg _) (by linarith [abs_nonneg a])
  rw [abs_mul_abs_self] at s
  nlinarith only [s,Real.one_sub_sq_div_two_le_cos (x:=a),hvu,sq_nonneg (u-5/4)]

theorem cos_positive (a v : ℝ) (ha : |a| ≤ 153/100*v) (hv : v ≤ 15/16) :
    0 ≤ Real.cos a-7/100*v := by
  have l : |a| ≤ Real.pi/2 := by linarith [Real.pi_gt_d2]
  have h := Real.one_sub_mul_le_cos (abs_nonneg a) l
  rw [Real.cos_abs] at h
  have q : 2/Real.pi ≤ 2/(314/100:ℝ) := by
    apply (div_le_div_iff₀ Real.pi_pos (by norm_num)).mpr
    linarith [Real.pi_gt_d2]
  nlinarith only [h,mul_le_mul_of_nonneg_right q (abs_nonneg a),ha,hv]

theorem bend_positive (n : ℕ) (hn : 144 ≤ n) (d t : ℝ) (hd : |d| ≤ 153/100*(n:ℝ))
    (ht : 0 ≤ t) (u : scale n*t ≤ 15/4) : 0 ≤ bending n d t := by
  have vt := mul_le_mul_of_nonneg_right (scale_ge n hn) ht
  have nt : (n:ℝ)*t ≤ 15/16 := by linarith
  have va : (n:ℝ)*t ≤ 1 := by linarith
  have rp := (Real.exp_pos _).le.trans (positive_lower n hn t ht va)
  have a : |d*t| ≤ 153/100*((n:ℝ)*t) := by rw [abs_mul,abs_of_nonneg ht];nlinarith only [mul_le_mul_of_nonneg_right hd ht]
  have c := mul_nonneg rp (cos_positive (d*t) _ a nt)
  have error := (abs_le.mp (phase_error n hn d t ht va).1).1
  unfold bending
  exact mul_nonneg (by linarith [Real.cos_le_one t]) (by nlinarith only [c,error])

theorem bend_main (n : ℕ) (hn : 144 ≤ n) (d t : ℝ) (hd : |d| ≤ 153/100*(n:ℝ))
    (ht : 0 ≤ t) (u : scale n*t ≤ 5/2) :
    99/100*t^2*(1-(63/100:ℝ)*(scale n*t)^2/8)^8*(975/1000-8/100*(scale n*t)^2) ≤ bending n d t := by
  have nn : (144:ℝ) ≤ n := by exact_mod_cast hn
  have us := mul_nonneg (scale_pos n hn).le ht
  have vt := mul_le_mul_of_nonneg_right (scale_ge n hn) ht
  have va : (n:ℝ)*t ≤ 1 := by linarith
  have ts : t ≤ 1/16 := by nlinarith only [mul_le_mul_of_nonneg_right nn ht,va]
  have a : |d*t| ≤ 153/100*((n:ℝ)*t) := by rw [abs_mul,abs_of_nonneg ht];nlinarith only [mul_le_mul_of_nonneg_right hd ht]
  have c := cos_margin (d*t) ((n:ℝ)*t) (scale n*t) a (by positivity) (by linarith)
  have b : 0 ≤ 975/1000-8/100*(scale n*t)^2 := by nlinarith only [mul_le_mul u u us (by norm_num)]
  have p := product_poly n hn t ht u
  have mr := mul_le_mul p c b ((Real.exp_pos _).le.trans (positive_lower n hn t ht va))
  have error := (abs_le.mp (phase_error n hn d t ht va).1).1
  have re : (1-(63/100:ℝ)*(scale n*t)^2/8)^8*(975/1000-8/100*(scale n*t)^2) ≤ (shifted n d t).re := by
    nlinarith only [mr,error]
  have h := mul_le_mul (kernel_lower t ht ts).2 re (mul_nonneg (by positivity) b) (by linarith [Real.cos_le_one t])
  unfold bending;convert h using 1 <;> first | rfl | ring

end StephanEstimate
end

section
namespace StephanEstimate

theorem sin_margin (a v : ℝ) (vlo : 0 ≤ v) (vhi : v ≤ 1)
    (lo : 49/100*v ≤ a) (hi : a ≤ 51/100*v) : 39/100*v ≤ Real.sin a-7/100*v := by
  have a0 : 0 ≤ a := by linarith
  have a1 : a ≤ 51/100 := by linarith
  have sq := mul_le_mul a1 a1 a0 (by norm_num)
  have cb := mul_le_mul sq hi a0 (by norm_num)
  nlinarith only [cb,Real.sin_ge_sub_cube a0,lo,vlo]

theorem anchor_low (n : ℕ) (hn : 144 ≤ n) (a e t : ℝ) (sign : e=1 ∨ e= -1)
    (lo : 49/100*(n:ℝ) ≤ a) (hi : a ≤ 51/100*(n:ℝ)) (ht : 0 ≤ t) (v : (n:ℝ)*t ≤ 1) :
    99/100*t*(realProduct n t*(39/100*((n:ℝ)*t))) ≤ e*rising n (-e*a) t := by
  have nn : (144:ℝ) ≤ n := by exact_mod_cast hn
  have ts : t ≤ 1/16 := by nlinarith only [mul_le_mul_of_nonneg_right nn ht,v]
  have nt : 0 ≤ (n:ℝ)*t := by positivity
  have rp := (Real.exp_pos _).le.trans (positive_lower n hn t ht v)
  have sm := sin_margin (a*t) ((n:ℝ)*t) nt v
    (by nlinarith only [mul_le_mul_of_nonneg_right lo ht]) (by nlinarith only [mul_le_mul_of_nonneg_right hi ht])
  have left := mul_le_mul_of_nonneg_left sm rp
  have err := abs_le.mp (phase_error n hn (-e*a) t ht v).2
  have imag : realProduct n t*(39/100*((n:ℝ)*t)) ≤ e*(shifted n (-e*a) t).im := by
    rcases sign with rfl | rfl
    · simp only [neg_mul,one_mul,Real.sin_neg,mul_neg] at err ⊢
      linarith
    · simp only [neg_neg,one_mul,neg_one_mul] at err ⊢
      linarith
  have h := mul_le_mul (kernel_lower t ht ts).1 imag (by positivity)
    (show 0 ≤ 2*Real.sin (t/2) by linarith [(kernel_lower t ht ts).1])
  unfold rising;convert h using 1 <;> first | rfl | ring

theorem anchor_positive (n : ℕ) (hn : 144 ≤ n) (a e t : ℝ) (sign : e=1 ∨ e= -1)
    (lo : 49/100*(n:ℝ) ≤ a) (hi : a ≤ 51/100*(n:ℝ)) (ht : 0 ≤ t) (v : (n:ℝ)*t ≤ 1) :
    0 ≤ e*rising n (-e*a) t := by
  have rp := (Real.exp_pos _).le.trans (positive_lower n hn t ht v)
  exact le_trans (by positivity) (anchor_low n hn a e t sign lo hi ht v)

theorem anchor_main (n : ℕ) (hn : 144 ≤ n) (a e t : ℝ) (sign : e=1 ∨ e= -1)
    (lo : 49/100*(n:ℝ) ≤ a) (hi : a ≤ 51/100*(n:ℝ)) (ht : 0 ≤ t) (u : scale n*t ≤ 5/2) :
    (n:ℝ)*(99/100*(39/100))*t^2*(1-(63/100:ℝ)*(scale n*t)^2/8)^8 ≤ e*rising n (-e*a) t := by
  have v : (n:ℝ)*t ≤ 1 := by nlinarith only [u,mul_le_mul_of_nonneg_right (scale_ge n hn) ht]
  apply le_trans _ (anchor_low n hn a e t sign lo hi ht v)
  nlinarith only [mul_le_mul_of_nonneg_right (product_poly n hn t ht u) (show 0 ≤ (n:ℝ)*t^2 by positivity)]

end StephanEstimate
end

section
namespace StephanEstimate

theorem cubic_decay (n : ℕ) (hn : 144 ≤ n) : (n:ℝ)^3*(3/4:ℝ)^(n/4) ≤ 102 := by
  have H (m : ℕ) (hm : 36 ≤ m) : (4*(m:ℝ)+3)^3*(3/4:ℝ)^m ≤ 102 := by
    induction m,hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have mh : (36:ℝ) ≤ m := by exact_mod_cast hm
      have ratio : 4*((m:ℝ)+1)+3 ≤ 151/147*(4*m+3) := by linarith
      have p := pow_le_pow_left₀ (by positivity) ratio 3
      rw [mul_pow] at p
      push_cast;rw [pow_succ (3/4:ℝ)]
      have q := mul_le_mul_of_nonneg_right p (show 0≤(3/4:ℝ)^m by positivity)
      nlinarith only [q,ih]
  have le : (n:ℝ) ≤ 4*((n/4:ℕ):ℝ)+3 := by exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 3) (by positivity)).trans (H _ (by omega))

theorem outer_decay (n : ℕ) (hn : 144 ≤ n) : (n:ℝ)^5*(1/6:ℝ)^(n/4) ≤ 1/100 := by
  have H (m : ℕ) (hm : 36 ≤ m) : (4*(m:ℝ)+3)^5*(1/6:ℝ)^m ≤ 1/100 := by
    induction m,hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have mh : (36:ℝ) ≤ m := by exact_mod_cast hm
      have ratio : 4*((m:ℝ)+1)+3 ≤ 151/147*(4*m+3) := by linarith
      have p := pow_le_pow_left₀ (by positivity) ratio 5
      rw [mul_pow] at p
      push_cast;rw [pow_succ (1/6:ℝ)]
      have q := mul_le_mul_of_nonneg_right p (show 0≤(1/6:ℝ)^m by positivity)
      nlinarith only [q,ih]
  have le : (n:ℝ) ≤ 4*((n/4:ℕ):ℝ)+3 := by exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 5) (by positivity)).trans (H _ (by omega))

theorem exp_sixteen (x : ℝ) (hx : 0 ≤ x) : (1+x/16)^16 ≤ Real.exp x := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x/16)
    (show 1+x/16 ≤ Real.exp (x/16) by linarith [Real.add_one_le_exp (x/16)]) 16
  rw [←Real.exp_nat_mul] at h
  convert h using 1 <;> first | rfl | congr 1 <;> norm_num <;> ring

theorem gaussian_start : Real.exp (-(3/8:ℝ)*(15/4)^2) ≤ 1/90 := by
  rw [neg_mul,Real.exp_neg,←one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).mpr
  have h := exp_sixteen (3/8*(15/4)^2) (by norm_num)
  norm_num at h;linarith

theorem gaussian_anchor_start (n : ℕ) (hn : 144 ≤ n) :
    (n:ℝ)*Real.exp (-(n:ℝ)/24) ≤ 1 := by
  have nh : (144:ℝ) ≤ n := by exact_mod_cast hn
  have h := exp_sixteen 6 (by norm_num)
  norm_num at h
  have b : (144:ℝ) ≤ Real.exp 6 := by linarith
  have p : (n:ℝ)/144 ≤ Real.exp (((n:ℝ)-144)/24) := by linarith [Real.add_one_le_exp (((n:ℝ)-144)/24)]
  have m := mul_le_mul b p (by positivity) (Real.exp_pos _).le
  rw [←Real.exp_add,show (6:ℝ)+((n:ℝ)-144)/24=n/24 by ring] at m
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr;linarith

end StephanEstimate
end

section
open Finset MeasureTheory
namespace StephanEstimate
open StephanFourier

theorem osc_cont : Continuous StephanFourier.oscillation := by unfold StephanFourier.oscillation;fun_prop
theorem atom_cont (i : ℕ) : Continuous (atom i) := by
  have z : (i:ℂ)+1≠0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
  have he : atom i = fun t => (StephanFourier.oscillation (-((i:ℝ)-1)*t) + ∑ j ∈ range i,
      StephanFourier.oscillation ((2*(j:ℝ)+2-i)*t)) / (i+1) := by
    funext t;apply (eq_div_iff z).mpr;exact atom_expand i t
  rw [he];unfold StephanFourier.oscillation;fun_prop

theorem phi_cont (n : ℕ) : Continuous (phi n) := by
  unfold phi;exact continuous_finsetProd _ (fun j _ => atom_cont (j+1))
theorem shifted_cont (n : ℕ) (d : ℝ) : Continuous (shifted n d) := by
  unfold shifted;exact (phi_cont n).mul (osc_cont.comp (by fun_prop : Continuous (fun t : ℝ => -d*t)))
theorem bending_cont (n : ℕ) (d : ℝ) : Continuous (bending n d) := by
  unfold bending;exact (by fun_prop : Continuous (fun t : ℝ => 2-2*Real.cos t)).mul (Complex.continuous_re.comp (shifted_cont n d))
theorem rising_cont (n : ℕ) (d : ℝ) : Continuous (rising n d) := by
  unfold rising;exact (by fun_prop : Continuous (fun t : ℝ => 2*Real.sin (t/2))).mul (Complex.continuous_im.comp (shifted_cont n d))

theorem shifted_norm (n : ℕ) (d t : ℝ) : ‖shifted n d t‖=‖phi n t‖ := by simp [shifted,norm_mul,osc_norm]

theorem bend_abs (n : ℕ) (d t : ℝ) :
    |bending n d t| ≤ t^2*‖phi n t‖ ∧ |bending n d t| ≤ 4*‖phi n t‖ := by
  have small := Real.one_sub_sq_div_two_le_cos (x:=t)
  have big := Real.neg_one_le_cos t
  have r := Complex.abs_re_le_norm (shifted n d t)
  rw [shifted_norm] at r
  rw [bending,abs_mul,abs_of_nonneg (show 0 ≤ 2-2*Real.cos t by linarith [Real.cos_le_one t])]
  constructor <;> exact mul_le_mul (by linarith) r (abs_nonneg _) (by positivity)

theorem rise_abs (n : ℕ) (d t : ℝ) (ht : 0 ≤ t) :
    |rising n d t| ≤ t*‖phi n t‖ ∧ |rising n d t| ≤ 2*‖phi n t‖ := by
  have small : |Real.sin (t/2)| ≤ t/2 := by
    simpa [abs_of_nonneg (show 0 ≤ t/2 by linarith)] using (Real.abs_sin_le_abs : |Real.sin (t/2)| ≤ |t/2|)
  have big : |Real.sin (t/2)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have r := Complex.abs_im_le_norm (shifted n d t)
  rw [shifted_norm] at r
  rw [rising,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> exact mul_le_mul (by linarith) r (abs_nonneg _) (by positivity)

theorem middle_abs (n : ℕ) (hn : 144 ≤ n) (t : ℝ) (nt : 2 ≤ (n:ℝ)*t) (ts : t ≤ 1/16)
    (x y : ℝ) (hx : |x| ≤ t^2*‖phi n t‖) (hy : |y| ≤ 4*‖phi n (Real.pi-t)‖) :
    |x+y| ≤ 3*t*(3/4:ℝ)^(n/4)*(2/((n:ℝ)*t))^32 := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht : 0 < t := by by_contra! e;nlinarith only [nt,mul_nonpos_of_nonneg_of_nonpos nn.le e]
  have large := far_middle n hn t ht ts
  let v := (n:ℝ)*t
  have v0 : 0 < v := by positivity
  have ratio : 2/v ≤ 1 := (div_le_one v0).mpr nt
  have pw := pow_le_pow_of_le_one (div_nonneg (by norm_num) v0.le) ratio (show 32 ≤ n/4 by omega)
  have eq : 3/(2*(n:ℝ)*t)=(3/4:ℝ)*(2/v) := by unfold v;field_simp;ring
  rw [eq,mul_pow] at large
  have s := (abs_add_le x y).trans (add_le_add hx hy)
  have sq := mul_le_mul_of_nonneg_left large.1 (sq_nonneg t)
  have mir := mul_le_mul_of_nonneg_left large.2 (by norm_num : (0:ℝ)≤4)
  have t2 : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_right ts ht.le,ht.le]
  let z := (3/4:ℝ)^(n/4)*(2/v)^(n/4)
  have bound : |x+y| ≤ 3*t*z := by
    have a := mul_le_mul_of_nonneg_right t2 (show 0≤z by dsimp [z];positivity)
    dsimp [z] at a ⊢
    nlinarith only [s,sq,mir,a]
  apply bound.trans
  have zle := mul_le_mul_of_nonneg_left pw (show 0≤(3/4:ℝ)^(n/4) by positivity)
  dsimp [z,v] at *
  nlinarith only [mul_le_mul_of_nonneg_left zle (show 0 ≤ 3*t by positivity)]

end StephanEstimate
end

section
namespace StephanEstimate

theorem scale_cube (n : ℕ) : (scale n)^3=(n:ℝ)^4*Real.sqrt n/27 := by
  rw [pow_succ,scale_sq];unfold scale;ring

theorem sqrt_size (n : ℕ) (hn : 144 ≤ n) : Real.sqrt n ≤ (n:ℝ)/12 := by
  have h : (144:ℝ) ≤ n := by exact_mod_cast hn
  have r : (12:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg n),Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)]

theorem mirror_budget (n : ℕ) (hn : 144 ≤ n) :
    (scale n)^3*(4/((n:ℝ)*(n+1)))*(25/(n:ℝ)^3) ≤ 31/100 := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [scale_cube]
  calc
    _ = 100/27*Real.sqrt n/(n+1) := by field_simp;ring
    _ ≤ _ := by apply (div_le_iff₀ (by positivity)).mpr;linarith [sqrt_size n hn]

theorem middle_budget (n : ℕ) (hn : 144 ≤ n) :
    (scale n)^3*(3*(3/4:ℝ)^(n/4))*((2/(n:ℝ))^2/30) ≤ 13/100 := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [scale_cube]
  calc
    _ = (2/135)*(n:ℝ)^2*(3/4:ℝ)^(n/4)*Real.sqrt n := by field_simp;ring
    _ ≤ _ := by
      have s := mul_le_mul_of_nonneg_left (sqrt_size n hn) (show 0≤(n:ℝ)^2*(3/4:ℝ)^(n/4) by positivity)
      nlinarith only [s,cubic_decay n hn]

theorem outer_budget (n : ℕ) (hn : 144 ≤ n) :
    (scale n)^3*(16*(1/6:ℝ)^(n/4)) ≤ 1/1000 := by
  rw [scale_cube]
  have s := mul_le_mul_of_nonneg_left (sqrt_size n hn) (show 0≤(n:ℝ)^4*(1/6:ℝ)^(n/4) by positivity)
  nlinarith only [s,outer_decay n hn]

theorem anchor_budget (n : ℕ) (hn : 144 ≤ n) :
    (scale n)^3*(1/(n:ℝ))*(12/(n:ℝ)^3*Real.exp (-(n:ℝ)/24)) ≤ 4/100 := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [scale_cube]
  calc
    _ = 4/9*Real.sqrt n*Real.exp (-(n:ℝ)/24) := by field_simp;ring
    _ ≤ _ := by
      have s := mul_le_mul_of_nonneg_right (sqrt_size n hn) (Real.exp_pos (-(n:ℝ)/24)).le
      nlinarith only [s,gaussian_anchor_start n hn]

end StephanEstimate
end

section
open MeasureTheory Set
namespace StephanEstimate

theorem gaussian_linear (a b c : ℝ) (hc : 0 < c) :
    (∫ t in a..b, t*Real.exp (-c*t^2)) ≤ Real.exp (-c*a^2)/(2*c) := by
  let F (t : ℝ) := -Real.exp (-c*t^2)/(2*c)
  have prim (t : ℝ) : HasDerivAt F (t*Real.exp (-c*t^2)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul (-c)).exp.neg.div_const (2*c))
    convert h using 1 <;> first | rfl | dsimp [F];field_simp <;> ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun t _ => prim t)
    ((by fun_prop : Continuous (fun t : ℝ => t*Real.exp (-c*t^2))).intervalIntegrable _ _)
  rw [e];dsimp [F];simp only [neg_div]
  linarith [div_nonneg (Real.exp_pos (-c*b^2)).le (by positivity : 0≤2*c)]

theorem gaussian_bend_tail (b : ℝ) (hb : 15/4 ≤ b) :
    (∫ u in (15/4:ℝ)..b, u^2*Real.exp (-(3/8)*u^2)) ≤ 7/100 := by
  let A : ℝ := 15/4
  let c : ℝ := 3/8
  let F (t : ℝ) := -((4/3)*t^2+32/9)/A*Real.exp (-c*t^2)
  have prim (t : ℝ) : HasDerivAt F (t^3/A*Real.exp (-c*t^2)) t := by
    have h := (((((hasDerivAt_pow 2 t).const_mul (4/3:ℝ)).add_const (32/9)).neg.div_const A).mul
      (((hasDerivAt_pow 2 t).const_mul (-c)).exp))
    convert h using 1 <;> first | rfl | dsimp [F,c,A];ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=A) (b:=b) (fun t _ => prim t)
    ((by fun_prop : Continuous (fun t : ℝ => t^3/A*Real.exp (-c*t^2))).intervalIntegrable _ _)
  have comp (t : ℝ) (ht : t ∈ Icc A b) : t^2*Real.exp (-c*t^2) ≤ t^3/A*Real.exp (-c*t^2) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply (le_div_iff₀ (by dsimp [A];norm_num)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg t)]
  have ord := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((by fun_prop : Continuous (fun t : ℝ => t^2*Real.exp (-c*t^2))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => t^3/A*Real.exp (-c*t^2))).intervalIntegrable _ _) comp
  rw [e] at ord
  have neg : F b ≤ 0 := by
    dsimp [F,A]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by nlinarith only [sq_nonneg b]) (by norm_num)) (Real.exp_pos _).le
  have base : -F A ≤ 7/100 := by dsimp [F,A,c];linarith [gaussian_start]
  exact ord.trans (by linarith)

theorem power_tail (a b : ℝ) (ha : 0 < a) (ab : a ≤ b) :
    (∫ t in a..b, t*(a/t)^32) ≤ a^2/30 := by
  let F (t : ℝ) := -(a^32/30)/t^30
  have prim (t : ℝ) (ht : t ≠ 0) : HasDerivAt F (t*(a/t)^32) t := by
    have h := (hasDerivAt_const t (-(a^32/30))).div (hasDerivAt_pow 30 t) (pow_ne_zero _ ht)
    convert h using 1 <;> first | rfl | dsimp [F];field_simp <;> ring
  have pos (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le ab] at ht;exact (ha.trans_le ht.1).ne'
  have hcont : ContinuousOn (fun t : ℝ => t*(a/t)^32) (uIcc a b) :=
    continuousOn_id.mul ((continuousOn_const.div continuousOn_id pos).pow _)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun t h => prim t (pos t h)) hcont.intervalIntegrable
  rw [e]
  have neg : F b ≤ 0 := by
    have bp := ha.trans_le ab
    dsimp [F];exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have base : F a = -(a^2/30) := by dsimp [F];field_simp <;> ring
  rw [base];linarith

end StephanEstimate
end

section
open MeasureTheory Set
namespace StephanEstimate
noncomputable def weighted (n : ℕ) (f : ℝ→ℝ) (a b : ℝ) := (scale n)^3*(∫ t in a..b, f t)

theorem weighted_split (n : ℕ) (f : ℝ→ℝ) (hf : Continuous f) (a b c : ℝ) :
    weighted n f a c=weighted n f a b+weighted n f b c := by
  simp only [weighted,←mul_add,intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)]

theorem weighted_nonneg (n : ℕ) (hn : 144 ≤ n) (f : ℝ→ℝ) (a b : ℝ) (ab : a ≤ b)
    (pos : ∀ t ∈ Icc a b, 0 ≤ f t) : 0 ≤ weighted n f a b :=
  mul_nonneg (pow_nonneg (scale_pos n hn).le _) (intervalIntegral.integral_nonneg ab pos)

theorem scaled_comparison (n : ℕ) (hn : 144 ≤ n) (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) (ab : a ≤ b) (h : ∀ t ∈ Icc a b, g (scale n*t) ≤ (scale n)^2*f t) :
    (∫ u in scale n*a..scale n*b, g u) ≤ weighted n f a b := by
  have c := intervalIntegral.integral_mono_on (μ:=volume) ab
    ((hg.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
    ((hf.const_mul ((scale n)^2)).intervalIntegrable a b) h
  rw [intervalIntegral.integral_const_mul] at c
  have tr := intervalIntegral.smul_integral_comp_mul_left (a:=a) (b:=b) g (scale n)
  rw [←tr,smul_eq_mul,weighted]
  convert mul_le_mul_of_nonneg_left c (scale_pos n hn).le using 1 <;> first | rfl | ring

theorem lower_integral (n : ℕ) (hn : 144 ≤ n) (f M : ℝ→ℝ) (hf : Continuous f) (a b : ℝ)
    (ab : a ≤ b) (hm : IntervalIntegrable M volume a b)
    (h : ∀ t ∈ Icc a b, |f t| ≤ M t) :
    -((scale n)^3*(∫ t in a..b, M t)) ≤ weighted n f a b := by
  have c : (∫ t in a..b, -(M t)) ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_mono_on (μ:=volume) ab hm.neg (hf.intervalIntegrable _ _) (fun t ht => (abs_le.mp (h t ht)).1)
  rw [intervalIntegral.integral_neg] at c
  unfold weighted
  linarith only [mul_le_mul_of_nonneg_left c (pow_nonneg (scale_pos n hn).le 3)]

theorem middle_region (n : ℕ) (hn : 144 ≤ n) (f : ℝ→ℝ) (hf : Continuous f)
    (h : ∀ t ∈ Icc (2/(n:ℝ)) (1/16), |f t| ≤ 3*t*(3/4:ℝ)^(n/4)*(2/((n:ℝ)*t))^32) :
    -(13/100:ℝ) ≤ weighted n f (2/(n:ℝ)) (1/16) := by
  let a := 2/(n:ℝ)
  let r := 3*(3/4:ℝ)^(n/4)
  have nn : (144:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have a0 : 0<a := by dsimp [a];positivity
  have ab : a ≤ 1/16 := (div_le_iff₀ np).mpr (by linarith)
  have cont : ContinuousOn (fun t : ℝ => r*(t*(a/t)^32)) (uIcc a (1/16)) := by
    rw [uIcc_of_le ab]
    exact continuousOn_const.mul (continuousOn_id.mul ((continuousOn_const.div continuousOn_id
      (fun t ht => (a0.trans_le ht.1).ne')).pow _))
  have c := lower_integral n hn f (fun t => r*(t*(a/t)^32)) hf a (1/16) ab cont.intervalIntegrable (by
    intro t ht;apply (h t ht).trans_eq
    dsimp [r,a];rw [div_div];ring)
  rw [intervalIntegral.integral_const_mul] at c
  have p := power_tail a (1/16) a0 ab
  have u := mul_le_mul_of_nonneg_left p (show 0 ≤ (scale n)^3*r by dsimp [r];positivity [scale_pos n hn])
  have budget : (scale n)^3*r*(a^2/30) ≤ 13/100 := middle_budget n hn
  linarith only [c,u,budget]

theorem outer_region (n : ℕ) (hn : 144 ≤ n) (f : ℝ→ℝ) (hf : Continuous f)
    (h : ∀ t ∈ Icc (1/16:ℝ) (Real.pi/2), |f t| ≤ 8*(1/6:ℝ)^(n/4)) :
    -(1/1000:ℝ) ≤ weighted n f (1/16) (Real.pi/2) := by
  have ab : (1/16:ℝ) ≤ Real.pi/2 := by linarith [Real.pi_gt_d2]
  have c := lower_integral n hn f (fun _ => 8*(1/6:ℝ)^(n/4)) hf _ _ ab intervalIntegrable_const h
  rw [intervalIntegral.integral_const,smul_eq_mul] at c
  have u := mul_le_mul_of_nonneg_right (show Real.pi/2-1/16 ≤ 2 by linarith [Real.pi_lt_d2])
    (show 0≤(scale n)^3*(1/6:ℝ)^(n/4) by positivity [scale_pos n hn])
  nlinarith only [u,c,outer_budget n hn]

end StephanEstimate
end

section
open MeasureTheory Set
namespace StephanEstimate

theorem mirror_region (n : ℕ) (hn : 144 ≤ n) (f : ℝ→ℝ) (hf : Continuous f) (L : ℝ) (L0 : 0 ≤ L)
    (h : ∀ t ∈ Icc 0 (2/(n:ℝ)), |f t| ≤ L*‖phi n (Real.pi-t)‖) :
    -(L/4*(31/100)) ≤ weighted n f 0 (2/(n:ℝ)) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let c : ℝ := (n:ℝ)^3/50
  let j : ℝ := L/((n:ℝ)*(n+1))
  have cp : 0<c := by dsimp [c];positivity
  have jp : 0≤j := by dsimp [j];positivity
  have b0 : (0:ℝ) ≤ 2/(n:ℝ) := by positivity
  have u := lower_integral n hn f (fun t => j*(t*Real.exp (-c*t^2))) hf 0 (2/n) b0
    ((by fun_prop : Continuous (fun t : ℝ => j*(t*Real.exp (-c*t^2)))).intervalIntegrable _ _) (by
      intro t ht
      have nt : (n:ℝ)*t ≤ 2 := by linarith only [(le_div_iff₀ nn).mp ht.2]
      have np := mul_nonneg nn.le ht.1
      have b := near_pi n hn t (by nlinarith only [mul_le_mul nt nt np (by norm_num)])
      rw [abs_of_nonneg ht.1] at b
      apply (h t ht).trans ((mul_le_mul_of_nonneg_left b L0).trans_eq _)
      dsimp [j,c];rw [show -(n:ℝ)^3*t^2/50= -((n:ℝ)^3/50)*t^2 by ring];ring)
  rw [intervalIntegral.integral_const_mul] at u
  have g := gaussian_linear 0 (2/(n:ℝ)) c cp
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero] at g
  have simpC : 1/(2*c)=25/(n:ℝ)^3 := by unfold c;field_simp <;> ring
  rw [simpC] at g
  have z := mul_le_mul_of_nonneg_left g (show 0≤(scale n)^3*j by positivity [scale_pos n hn])
  have eq : (scale n)^3*j*(25/(n:ℝ)^3) = L/4*((scale n)^3*(4/((n:ℝ)*(n+1)))*(25/(n:ℝ)^3)) := by
    dsimp [j];ring
  have b := mul_le_mul_of_nonneg_left (mirror_budget n hn) (show 0≤L/4 by positivity)
  rw [←eq] at b
  linarith only [u,z,b]

theorem left_bend_tail (n : ℕ) (hn : 144 ≤ n) (d : ℝ) :
    -(7/100:ℝ) ≤ weighted n (bending n d) ((15/4)/(scale n)) (2/(n:ℝ)) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sp := scale_pos n hn
  have ab : (15/4)/(scale n) ≤ 2/(n:ℝ) := by
    apply (div_le_div_iff₀ sp nn).mpr;linarith [scale_ge n hn]
  let g (u : ℝ) := -(u^2*Real.exp (-(3/8)*u^2))
  have h := scaled_comparison n hn (bending n d) g (bending_cont n d) (by dsimp [g];fun_prop) _ _ ab (by
    intro t ht
    have t0 := (show 0≤(15/4)/(scale n) by positivity).trans ht.1
    have nt : (n:ℝ)*t ≤ 2 := by linarith only [(le_div_iff₀ nn).mp ht.2]
    have bn := near_zero n hn t (by nlinarith only [mul_le_mul nt nt (mul_nonneg nn.le t0) (by norm_num)])
    have e := abs_le.mp ((bend_abs n d t).1.trans (mul_le_mul_of_nonneg_left bn (sq_nonneg t)))
    have ex : -(3/8:ℝ)*(scale n*t)^2= -(n:ℝ)^3*t^2/24 := by rw [mul_pow,scale_sq];ring
    dsimp [g];rw [ex]
    nlinarith only [mul_le_mul_of_nonneg_left e.1 (sq_nonneg (scale n))])
  have eq : scale n*((15/4)/scale n)=15/4 := by field_simp
  rw [eq] at h
  have u := gaussian_bend_tail (scale n*(2/n)) (by rw [←eq];exact mul_le_mul_of_nonneg_left ab sp.le)
  dsimp only [g] at h
  rw [intervalIntegral.integral_neg] at h;linarith

theorem left_anchor_tail (n : ℕ) (hn : 144 ≤ n) (f : ℝ→ℝ) (hf : Continuous f)
    (h : ∀ t ∈ Icc (1/(n:ℝ)) (2/(n:ℝ)), |f t| ≤ t/(n:ℝ)*‖phi n t‖) :
    -(4/100:ℝ) ≤ weighted n f (1/(n:ℝ)) (2/(n:ℝ)) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let c : ℝ := (n:ℝ)^3/24
  have cp : 0<c := by dsimp [c];positivity
  have ab : 1/(n:ℝ) ≤ 2/(n:ℝ) := by apply div_le_div_of_nonneg_right (by norm_num) nn.le
  have u := lower_integral n hn f (fun t => (1/(n:ℝ))*(t*Real.exp (-c*t^2))) hf _ _ ab
    ((by fun_prop : Continuous (fun t : ℝ => (1/(n:ℝ))*(t*Real.exp (-c*t^2)))).intervalIntegrable _ _) (by
      intro t ht
      have t0 := (show (0:ℝ)≤1/(n:ℝ) by positivity).trans ht.1
      have nt : (n:ℝ)*t ≤ 2 := by linarith only [(le_div_iff₀ nn).mp ht.2]
      have b := near_zero n hn t (by nlinarith only [mul_le_mul nt nt (mul_nonneg nn.le t0) (by norm_num)])
      apply (h t ht).trans ((mul_le_mul_of_nonneg_left b (div_nonneg t0 nn.le)).trans_eq _)
      dsimp [c];rw [show -(n:ℝ)^3*t^2/24= -((n:ℝ)^3/24)*t^2 by ring];ring)
  rw [intervalIntegral.integral_const_mul] at u
  have g := gaussian_linear (1/(n:ℝ)) (2/(n:ℝ)) c cp
  have eq : -c*(1/(n:ℝ))^2= -(n:ℝ)/24 := by dsimp [c];field_simp <;> ring
  have eq' : Real.exp (-(n:ℝ)/24)/(2*c)=12/(n:ℝ)^3*Real.exp (-(n:ℝ)/24) := by dsimp [c];field_simp <;> ring
  rw [eq,eq'] at g
  have v := mul_le_mul_of_nonneg_left g (show 0≤(scale n)^3*(1/(n:ℝ)) by positivity [scale_pos n hn])
  linarith only [v,u,anchor_budget n hn]

end StephanEstimate
end

section
open MeasureTheory Set
namespace StephanEstimate

theorem fold_positive (n : ℕ) (hn : 144 ≤ n) (f : ℝ→ℝ) (hf : Continuous f) (m b : ℝ)
    (low : m ≤ weighted n f 0 (2/(n:ℝ)))
    (mirror : -b ≤ weighted n (fun t => f (Real.pi-t)) 0 (2/(n:ℝ)))
    (mainAbs : ∀ t ∈ Icc (2/(n:ℝ)) (1/16), |f t| ≤ t^2*‖phi n t‖)
    (globAbs : ∀ t : ℝ, 0 ≤ t → |f t| ≤ 4*‖phi n t‖)
    (margin : 0 < m-b-13/100-1/1000) : 0 < ∫ t in (0:ℝ)..Real.pi, f t := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let F (t : ℝ) := f t+f (Real.pi-t)
  have ref : Continuous (fun t : ℝ => f (Real.pi-t)) := hf.comp (continuous_const.sub continuous_id)
  have cf : Continuous F := hf.add ref
  have mid := middle_region n hn F cf (by
    intro t ht;apply middle_abs n hn t (by linarith only [(div_le_iff₀ nn).mp ht.1]) ht.2 _ _ (mainAbs t ht)
    apply globAbs;linarith [ht.2,Real.pi_gt_d2])
  have out := outer_region n hn F cf (by
    intro t ht
    have far := far_outer n hn t ht.1 ht.2
    have a := globAbs t (by linarith [ht.1])
    have b := globAbs (Real.pi-t) (by linarith [ht.2,Real.pi_pos])
    exact (abs_add_le _ _).trans (by linarith [a,b,far.1,far.2]))
  have first : weighted n F 0 (2/(n:ℝ)) = weighted n f 0 (2/n)+weighted n (fun t => f (Real.pi-t)) 0 (2/n) := by
    simp only [weighted,F,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (ref.intervalIntegrable _ _),mul_add]
  have all : 0 < weighted n F 0 (Real.pi/2) := by
    rw [weighted_split n F cf 0 (2/n) (Real.pi/2),weighted_split n F cf (2/n) (1/16) (Real.pi/2),first]
    linarith
  have folded : (∫ t in (0:ℝ)..Real.pi/2, F t) = ∫ t in (0:ℝ)..Real.pi, f t := by
    unfold F
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (ref.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left,sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  unfold weighted at all;rw [folded] at all
  exact (mul_pos_iff_of_pos_left (pow_pos (scale_pos n hn) 3)).mp all

theorem bend_left (n : ℕ) (hn : 144 ≤ n) (d : ℝ) (hd : |d| ≤ 153/100*(n:ℝ)) :
    (50/100:ℝ) ≤ weighted n (bending n d) 0 (2/(n:ℝ)) := by
  let s := scale n
  have sp : 0<s := scale_pos n hn
  have endpt : s*((5/2)/s)=5/2 := by field_simp
  let g (u : ℝ) := 99/100*coreMass u*(975/1000-8/100*u^2)
  have core := scaled_comparison n hn (bending n d) g (bending_cont n d) (by dsimp [g,coreMass];fun_prop)
    0 ((5/2)/s) (by positivity) (by
      intro t ht
      have u : s*t ≤ 5/2 := by linarith only [(le_div_iff₀ sp).mp ht.2]
      have h := mul_le_mul_of_nonneg_left (bend_main n hn d t hd ht.1 u) (sq_nonneg s)
      dsimp only [g,coreMass]
      convert h using 1 <;> first | rfl | unfold s;ring)
  change (∫ u in s*0..s*((5/2)/s), g u) ≤ _ at core
  rw [mul_zero,endpt] at core
  have middle := weighted_nonneg n hn (bending n d) ((5/2)/s) ((15/4)/s)
    (div_le_div_of_nonneg_right (by norm_num) sp.le) (by
      intro t ht
      exact bend_positive n hn d t hd ((show 0≤(5/2)/s by positivity).trans ht.1)
        (by change s*t ≤ 15/4;linarith only [(le_div_iff₀ sp).mp ht.2]))
  have tail := left_bend_tail n hn d
  rw [weighted_split n _ (bending_cont n d) 0 ((5/2)/s) (2/n),
    weighted_split n _ (bending_cont n d) ((5/2)/s) ((15/4)/s) (2/n)]
  have m : 57/100 ≤ ∫ u in (0:ℝ)..5/2, g u := bend_integral
  linarith only [m,core,middle,tail]

theorem bend_full (n : ℕ) (hn : 144 ≤ n) (d : ℝ) (hd : |d| ≤ 153/100*(n:ℝ)) :
    0 < ∫ t in (0:ℝ)..Real.pi, bending n d t := by
  apply fold_positive n hn _ (bending_cont n d) (50/100) (31/100) (bend_left n hn d hd)
  · have h := mirror_region n hn (fun t => bending n d (Real.pi-t)) ((bending_cont n d).comp (continuous_const.sub continuous_id))
      4 (by norm_num) (fun t _ => (bend_abs n d (Real.pi-t)).2)
    norm_num at h ⊢;exact h
  · exact fun t _ => (bend_abs n d t).1
  · exact fun t _ => (bend_abs n d t).2
  · norm_num

end StephanEstimate
end

section
open MeasureTheory Set
namespace StephanEstimate

theorem anchor_full (n : ℕ) (hn : 144 ≤ n) (a e : ℝ) (sign : e=1 ∨ e= -1)
    (lo : 49/100*(n:ℝ) ≤ a) (hi : a ≤ 51/100*(n:ℝ)) :
    0 < e*(∫ t in (0:ℝ)..Real.pi, rising n (-e*a) t) := by
  let s := scale n
  let f (t : ℝ) := e*rising n (-e*a) t/(n:ℝ)
  have cf : Continuous f := ((rising_cont n (-e*a)).const_mul e).div_const _
  have nn : (144:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have sp : 0<s := scale_pos n hn
  have one : |e|=1 := by rcases sign with rfl|rfl <;> norm_num
  have ab (t : ℝ) : |f t|=|rising n (-e*a) t|/(n:ℝ) := by simp [f,abs_div,abs_mul,one,abs_of_pos np]
  have small (t : ℝ) (ht : 0≤ t) : |f t| ≤ t/(n:ℝ)*‖phi n t‖ := by
    rw [ab];apply (div_le_div_of_nonneg_right (rise_abs n (-e*a) t ht).1 np.le).trans_eq;ring
  have big (t : ℝ) (ht : 0≤ t) : |f t| ≤ (2/(n:ℝ))*‖phi n t‖ := by
    rw [ab];apply (div_le_div_of_nonneg_right (rise_abs n (-e*a) t ht).2 np.le).trans_eq;ring
  have beginpos : 0 ≤ (5/2)/s := by positivity
  have endpt : s*((5/2)/s)=5/2 := by field_simp
  let g (u : ℝ) := 99/100*(39/100)*coreMass u
  have core := scaled_comparison n hn f g cf (by dsimp [g,coreMass];fun_prop) 0 ((5/2)/s) beginpos (by
    intro t ht
    have u : s*t ≤ 5/2 := by linarith only [(le_div_iff₀ sp).mp ht.2]
    have m := (le_div_iff₀ np).mpr (show 99/100*(39/100)*t^2*(1-(63/100:ℝ)*(s*t)^2/8)^8*(n:ℝ) ≤
        e*rising n (-e*a) t by convert anchor_main n hn a e t sign lo hi ht.1 u using 1 <;> first | rfl | ring)
    change _ ≤ s^2*f t
    dsimp [g,coreMass,f]
    convert mul_le_mul_of_nonneg_left m (sq_nonneg s) using 1 <;> first | rfl | unfold s;ring)
  change (∫ u in s*0..s*((5/2)/s), g u) ≤ _ at core
  rw [mul_zero,endpt] at core
  have endMain : (5/2)/s ≤ 1/(n:ℝ) := by apply (div_le_div_iff₀ sp np).mpr;linarith [scale_ge n hn]
  have mid := weighted_nonneg n hn f _ _ endMain (by
    intro t ht
    apply div_nonneg _ np.le
    exact anchor_positive n hn a e t sign lo hi (beginpos.trans ht.1) (by linarith only [(le_div_iff₀ np).mp ht.2]))
  have tail := left_anchor_tail n hn f cf (fun t ht => small t ((show (0:ℝ)≤1/n by positivity).trans ht.1))
  have m : 26/100 ≤ ∫ u in (0:ℝ)..5/2, g u := core_integral
  have low : 22/100 ≤ weighted n f 0 (2/(n:ℝ)) := by
    rw [weighted_split n f cf 0 ((5/2)/s) (2/n),weighted_split n f cf ((5/2)/s) (1/n) (2/n)]
    linarith only [m,core,mid,tail]
  have refl := mirror_region n hn (fun t => f (Real.pi-t)) (cf.comp (continuous_const.sub continuous_id)) (2/n) (by positivity)
    (fun t ht => big (Real.pi-t) (by
      have p : (2:ℝ)/n ≤ 1 := (div_le_one np).mpr (by linarith)
      linarith [ht.2,Real.pi_gt_d2]))
  have mirror : -(2/1000:ℝ) ≤ weighted n (fun t => f (Real.pi-t)) 0 (2/(n:ℝ)) := by
    have h : (2:ℝ)/n ≤ 1/72 := (div_le_iff₀ np).mpr (by linarith)
    linarith only [refl,h]
  have pos := fold_positive n hn f cf (22/100) (2/1000) low mirror (by
    intro t ht
    have t0 := (show (0:ℝ)≤2/n by positivity).trans ht.1
    apply (small t t0).trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
    have p : (1:ℝ)/n ≤ t := by linarith [(show (1:ℝ)/n ≤ 2/n by apply div_le_div_of_nonneg_right (by norm_num) np.le),ht.1]
    calc
      t/(n:ℝ) = t*(1/n) := by ring
      _ ≤ t*t := mul_le_mul_of_nonneg_left p t0
      _ = _ := by ring) (by
    intro t ht;apply (big t ht).trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
    apply (div_le_iff₀ np).mpr;linarith) (by norm_num)
  unfold f at pos
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at pos
  exact (div_pos_iff_of_pos_right np).mp pos

end StephanEstimate
end

section
open OMA.S_oeis_a039824 Polynomial MeasureTheory
namespace StephanTail
open StephanEstimate

theorem center_large (n : ℕ) (hn : 10 ≤ n) : 3*(n:ℤ) ≤ center n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => simp only [center,Nat.cast_succ];omega

theorem slope_cast (n : ℕ) (k : ℤ) (hk : 0 ≤ k) :
    (slope n k:ℝ)=((P n).coeff (k.toNat+1):ℝ)-((P n).coeff k.toNat:ℝ) := by
  simp only [slope,c,if_neg (show ¬ k+1<0 by omega),if_neg (show ¬ k<0 by omega),
    show (k+1).toNat=k.toNat+1 by omega,Int.cast_sub,Int.cast_natCast]

theorem curvature_large (n : ℕ) (hn : 144 ≤ n) (k : ℤ)
    (lo : center n-(3*(n:ℤ)/2+3) ≤ k) (hi : k ≤ center n+(3*(n:ℤ)/2+3)) :
    slope n (k+1) ≤ slope n k := by
  have ce := center_large n (by omega)
  have hk : 0 ≤ k := by omega
  let d : ℝ := (k.toNat:ℝ)+1-center n
  have kl : (k.toNat:ℝ)=(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
  have nn : (144:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2*(k+1-center n) ≤ 3*(n:ℤ)+8 := by omega
  have h2 : -(3*(n:ℤ)+8) ≤ 2*(k+1-center n) := by omega
  have h1' : 2*((k:ℝ)+1-(center n:ℝ)) ≤ 3*n+8 := by exact_mod_cast h1
  have h2' : -(3*(n:ℝ)+8) ≤ 2*((k:ℝ)+1-center n) := by exact_mod_cast h2
  have hd : |d| ≤ 153/100*(n:ℝ) := by dsimp [d];rw [kl,abs_le];constructor <;> linarith
  have h := bend_full n hn d hd
  have inv := bend_inversion n k.toNat
  rw [intervalIntegral.integral_const_mul] at inv
  have f : (0:ℝ)<(n+1).factorial := by positivity
  have pos := mul_pos f h
  change _ = Real.pi*_ at inv
  change (n+1).factorial*(∫ t in (0:ℝ)..Real.pi, bending n ((k.toNat:ℝ)+1-center n) t)=_ at inv
  unfold d at pos
  rw [inv] at pos
  have z := (mul_pos_iff_of_pos_left Real.pi_pos).mp pos
  apply (Int.cast_le (R:=ℝ)).mp
  rw [slope_cast n k hk,slope_cast n (k+1) (by omega),show (k+1).toNat=k.toNat+1 by omega]
  linarith

theorem signed_slope (n : ℕ) (hn : 144 ≤ n) (k : ℤ) (hk : 0 ≤ k) (e a : ℝ)
    (sign : e=1 ∨ e= -1) (eq : (k.toNat:ℝ)+1/2-center n= -e*a)
    (lo : 49/100*(n:ℝ) ≤ a) (hi : a ≤ 51/100*(n:ℝ)) : 0 < e*(slope n k:ℝ) := by
  have z := anchor_full n hn a e sign lo hi
  have inv := rise_inversion n k.toNat
  rw [intervalIntegral.integral_const_mul,eq] at inv
  have f : (0:ℝ)<(n+1).factorial := by positivity
  have h := mul_pos f z
  rw [slope_cast n k hk]
  have bound : 0 < e*(Real.pi*(((P n).coeff (k.toNat+1):ℝ)-((P n).coeff k.toNat:ℝ))) := by
    rw [←inv];nlinarith only [h]
  rw [←mul_assoc,mul_comm e Real.pi,mul_assoc] at bound
  exact (mul_pos_iff_of_pos_left Real.pi_pos).mp bound

theorem anchors_large (n : ℕ) (hn : 144 ≤ n) : 0<slope n (left n) ∧ slope n (right n)≤0 := by
  have ce := center_large n (by omega)
  have hl : 0 ≤ left n := by dsimp [left];omega
  have hr : 0 ≤ right n := by dsimp [right];omega
  have l : ((left n).toNat:ℝ)=(center n:ℝ)-(((n:ℤ)/2:ℤ):ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hl)
  have r : ((right n).toNat:ℝ)=(center n:ℝ)+(((n:ℤ)/2:ℤ):ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hr)
  have large : (144:ℝ)≤n := by exact_mod_cast hn
  have low : (n:ℝ)-1 ≤ 2*(((n:ℤ)/2:ℤ):ℝ) := by exact_mod_cast (show (n:ℤ)-1≤2*((n:ℤ)/2) by omega)
  have hi : 2*(((n:ℤ)/2:ℤ):ℝ) ≤ n := by exact_mod_cast (show 2*((n:ℤ)/2)≤(n:ℤ) by omega)
  have a := signed_slope n hn (left n) hl 1 ((((n:ℤ)/2:ℤ):ℝ)-1/2) (Or.inl rfl)
    (by rw [l];ring) (by linarith) (by linarith)
  have b := signed_slope n hn (right n) hr (-1) ((((n:ℤ)/2:ℤ):ℝ)+1/2) (Or.inr rfl)
    (by rw [r];ring) (by linarith) (by linarith)
  constructor
  · exact_mod_cast (show (0:ℝ)<slope n (left n) by linarith)
  · exact_mod_cast (show (slope n (right n):ℝ)≤0 by linarith)

theorem unimodal_band : OMA.R_oeis_a039824_R1_H1_R1_H1_R1.H1 := by
  apply central_criterion
  · intro n hn
    by_cases small : n≤143
    · exact (finite_bridge n hn small).1
    · exact anchors_large n (by omega)
  · intro n hn
    by_cases small : n≤143
    · exact (finite_bridge n hn small).2
    · exact curvature_large n (by omega)

end StephanTail
end

theorem OMA.solution : OMA.R_oeis_a039824_R1_H1_R1_H1_R1.H1 := StephanTail.unimodal_band
