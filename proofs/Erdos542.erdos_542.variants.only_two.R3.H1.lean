import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Finite range of the two-exception variant of Erdős 542

The merged range reduction credits mrnato255 and samyycX for earlier computational
certificates. Here 149 consecutive intervals certify every threshold from 12
through 250000 in the Lean kernel.

At an interval's lower end, give nonnegative weights to multiples. Each selected
denominator can collect its weight from these resources, and two different
selected denominators cannot collect from the same multiple. A new denominator
can share a reserved weight with old divisors of its projection. The width of the
interval makes those projections injective. Among denominators no larger than
the square root of the lower end, at most one can be selected. It suffices to pay
their largest deficit and the sum of the remaining deficits.

The computed weights are proposals. Separate inequalities check the covering
rows, the reserved weights and the total cost. Packed binary arithmetic checks
several integer inequalities together; the lemmas below justify their
interpretation in terms of the original reciprocal sum.
-/

section
/- Integer prices on multiples certify a complete interval of finite thresholds. -/
namespace PP77Finite
open Finset

def demand (D a : ℕ) : ℕ := (D+a-1)/a

theorem round_up (D a : ℕ) (p : 0<a) : (D:ℚ)/a ≤ (demand D a:ℚ) := by
  apply (div_le_iff₀ (show (0:ℚ)<a by exact_mod_cast p)).mpr
  have h := Nat.lt_mul_div_succ (D+a-1) p
  rw [Nat.mul_succ,Nat.mul_comm a ((D+a-1)/a)] at h
  exact_mod_cast (show D ≤ demand D a * a by unfold demand;omega)


end PP77Finite
end

section
/- Base-two digit arithmetic for checking several integer interval bounds at once. -/
namespace PP77DensePacket

def packet (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + B * packet B (fun i => f (i+1)) n

theorem packet_add (B n : ℕ) (f g : ℕ → ℕ) :
    packet B (fun i => f i + g i) n = packet B f n + packet B g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [packet,ih]; ring

theorem packet_scale (B n c : ℕ) (f : ℕ → ℕ) :
    packet B (fun i => c*f i) n = c*packet B f n := by
  induction n generalizing f with
  | zero => simp [packet]
  | succ n ih => simp only [packet,ih]; ring

theorem packet_digit (B n i : ℕ) (f : ℕ → ℕ) (bp : 0 < B) (h : ∀ k, k < n → f k < B) :
    (packet B f n / B^i) % B = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [packet]
  | succ n ih =>
    have fst := h 0 (Nat.succ_pos n)
    cases i with
    | zero => simp [packet,Nat.mod_eq_of_lt fst]
    | succ i =>
      have e : packet B f (n+1) / B = packet B (fun k => f (k+1)) n := by
        simp [packet,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt fst]
      rw [pow_succ',←Nat.div_div_eq_div_mul,e,ih _ _ (fun k hk => h (k+1) (by omega))]
      simp

theorem extract_bit (w p k x : ℕ) (hk : k < w) :
    ((x/2^p)%2^w).testBit k = x.testBit (p+k) := by
  rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hk]

theorem packet_bit (w n i k : ℕ) (f : ℕ → ℕ) (hk : k < w)
    (hf : ∀ j, j < n → f j < 2^w) :
    (packet (2^w) f n).testBit (w*i+k) =
      (if i < n then f i else 0).testBit k := by
  rw [←extract_bit w (w*i) k _ hk,pow_mul,packet_digit _ _ _ _ (by positivity) hf]


end PP77DensePacket
end

section
/- A set bit in each digit verifies the simultaneous inequalities with no borrowing. -/
namespace PP77DensePacket

theorem packet_ext (B n : ℕ) (a b : ℕ → ℕ) (he : ∀ i, i < n → a i=b i) :
    packet B a n=packet B b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [packet,he 0 (Nat.succ_pos _),ih (fun j => a (j+1)) (fun j => b (j+1)) (fun j hj => he _ (by omega))]

theorem guards {w s n H : ℕ} (sw : s < w) (a b : ℕ → ℕ)
    (low : ∀ i, i < n → a i ≤ 2^s+H+b i)
    (small : ∀ i, i < n → 2^s+H+b i < 2^w)
    (ok : ((packet (2^w) (fun i => 2^s+H+b i) n - packet (2^w) a n) &&&
          packet (2^w) (fun _ => 2^s) n) = packet (2^w) (fun _ => 2^s) n) :
    ∀ i, i < n → a i ≤ H+b i := by
  let diff (i : ℕ) := 2^s+H+b i-a i
  have eq : packet (2^w) (fun i => 2^s+H+b i) n = packet (2^w) diff n+packet (2^w) a n := by
    rw [←packet_add]
    exact packet_ext _ _ _ _ (fun i hi => (Nat.sub_add_cancel (low i hi)).symm)
  rw [eq,Nat.add_sub_cancel] at ok
  intro i hi
  have h := congrArg (fun v : ℕ => v.testBit (w*i+s)) ok
  have ltpow : 2^s < 2^w := Nat.pow_lt_pow_right (by decide) sw
  have bound (j : ℕ) (hj : j < n) : diff j < 2^w := (Nat.sub_le _ _).trans_lt (small j hj)
  simp only [Nat.testBit_and,packet_bit w n i s diff sw bound,
    packet_bit w n i s (fun _ => 2^s) sw (fun _ _ => ltpow),if_pos hi,
    Nat.testBit_two_pow,Bool.and_true,decide_true] at h
  have d := Nat.ge_two_pow_of_testBit (x:=diff i) (i:=s) (by simpa using h)
  dsimp [diff] at d
  have px : 0 < 2^s := by positivity
  omega

end PP77DensePacket
end

section
/- Recover the sum of all prices at indices divisible by b by folding the base expansion. -/
namespace PP77FiniteWord
open PP77DensePacket Finset

theorem append_packet (B : ℕ) (f : ℕ → ℕ) (s t : ℕ) :
    packet B f (s+t)=packet B f s + B^s*packet B (fun i=>f (s+i)) t := by
  induction s generalizing f with
  | zero => simp [packet]
  | succ s ih =>
    rw [Nat.succ_add,packet,packet,ih,pow_succ']
    simp only [show ∀ i : ℕ, (s+i)+1=(s+1)+i by omega]
    ring

theorem packet_lt {B : ℕ} (bp : 0<B) (f : ℕ → ℕ) (s : ℕ) (lim : ∀ i, i<s → f i<B) :
    packet B f s < B^s := by
  induction s generalizing f with
  | zero => simp [packet]
  | succ s ih =>
    have h := ih (fun i=>f (i+1)) (fun i hi=>lim _ (by omega))
    have l := lim 0 (Nat.zero_lt_succ _)
    have p := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at p
    rw [packet,pow_succ']
    omega

def mask (bits : ℕ) : ℕ := (1 <<< bits)-1

theorem and_mask (x k : ℕ) : x &&& mask k = x%2^k := by
  simp only [mask,Nat.one_shiftLeft]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

def foldSmall (b : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let s := 33*b*(2^k)
    foldSmall b k ((x &&& mask s)+(x >>> s))

abbrev B : ℕ := 2^33

theorem fold_correct (b k : ℕ) (bp : 0<b) (f : ℕ→ℕ) (u : ℕ)
    (maxval : ∀ i, i < b*2^k → f i ≤ u) (space : u*2^k<B) :
    (foldSmall b k (packet B f (b*2^k)))%B = ∑ j∈range (2^k), f (b*j) := by
  induction k generalizing f u with
  | zero =>
    simp only [pow_zero,mul_one,foldSmall,Finset.sum_range_one,mul_zero] at *
    have e := packet_digit B b 0 f (by decide) (fun i hi=>(maxval i hi).trans_lt space)
    simpa [bp] using e
  | succ k ih =>
    let t := b*2^k
    have len : b*2^(k+1)=t+t := by dsimp [t];rw [pow_succ];ring
    have qp : 0<2^k := pow_pos (by decide) _
    have small : u<B := by
      have le := Nat.le_mul_of_pos_right u (pow_pos (by decide : 0<2) (k+1))
      exact le.trans_lt space
    have lo := packet_lt (B:=B) (by decide) f t (fun i hi=>(maxval i (by rw [len];omega)).trans_lt small)
    have cut : 2^(33*b*2^k)=B^t := by
      change 2^(33*b*2^k)=(2^33)^(b*2^k)
      rw [←pow_mul,Nat.mul_assoc]
    have pos : 0<B^t := pow_pos (by decide) _
    change (foldSmall b k ((_ &&& mask (33*b*2^k))+(_ >>> (33*b*2^k))))%B=_
    rw [len,append_packet,and_mask,Nat.shiftRight_eq_div_pow,cut,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt lo,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lo,Nat.zero_add,
      ←packet_add]
    have clip (i : ℕ) (hi : i<t) : f i+f (t+i) ≤ u+u :=
      Nat.add_le_add (maxval _ (by rw [len];omega)) (maxval _ (by rw [len];omega))
    have grow : (u+u)*2^k<B := by rw [show (u+u)*2^k=u*2^(k+1) by rw [pow_succ];ring];exact space
    rw [ih _ _ clip grow]
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    dsimp [t]
    rw [Nat.mul_add]

end PP77FiniteWord
end

section
/- A repeated binary mask selects the same contiguous bit interval from each digit. -/
namespace PP77FiniteWord
open PP77DensePacket

def repeatMask (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let old := repeatMask step k
           old+(old <<< (step*(2^k)))

theorem repeat_eq (step k : ℕ) :
    repeatMask step k=packet (2^step) (fun _=>1) (2^k) := by
  induction k with
  | zero => simp [repeatMask,packet]
  | succ k ih =>
    rw [repeatMask,ih,pow_succ,Nat.mul_two,append_packet,Nat.shiftLeft_eq,←pow_mul]
    ring

def bars (step width off depth : ℕ) : ℕ :=
  let p:=repeatMask step depth
  ((p <<< width)-p) <<< off

theorem bars_eq (step width off depth : ℕ) :
    bars step width off depth =
      packet (2^step) (fun _ => (2^width-1) <<< off) (2^depth) := by
  unfold bars
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have c : repeatMask step depth * 2^width - repeatMask step depth =
      (2^width-1)*repeatMask step depth := by rw [Nat.sub_mul,one_mul,mul_comm]
  rw [c,repeat_eq]
  have eq : (fun _ : ℕ => (2^width-1) <<< off) =
      fun _ => ((2^width-1)*2^off)*1 := by funext;simp [Nat.shiftLeft_eq]
  rw [eq,packet_scale]
  ring

theorem test_bars {step width off depth a u : ℕ} (space : off+width ≤ step)
    (atA : a<2^depth) (inside : u<step) :
    (bars step width off depth).testBit (step*a+u) = decide (off≤u ∧ u<off+width) := by
  have pp : (2^width-1) <<< off < 2^step := by
    rw [Nat.shiftLeft_eq]
    have p : 0<2^width := pow_pos (by decide) _
    calc
      _ < 2^width*2^off := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) _)
      _ = 2^(off+width) := by rw [add_comm,pow_add]
      _ ≤ 2^step := Nat.pow_le_pow_right (by decide) space
  rw [bars_eq,packet_bit (hk:=inside) (hf:=fun _ _ => pp),if_pos atA,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases a : off≤u
  · have d : u-off<width ↔ u<off+width := by omega
    simp [a,d]
  · simp [a]

end PP77FiniteWord
end

section
/- Simultaneously select the price at each j-th position of the original word. -/
namespace PP77FiniteWord

def weave (j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | depth+1,t,x =>
    let step := 2*t*j
    let ev := x &&& bars step t 0 depth
    let od := (x >>> ((j-1)*t)) &&& bars step t t depth
    weave j depth (2*t) (ev ||| od)

theorem weave_bit (j : ℕ) (jp : 0<j) (depth t x g r : ℕ) (gsmall : g<2^depth) (rsmall : r<t) :
    (weave j depth t x).testBit (t*g+r)=x.testBit (j*t*g+r) := by
  induction depth generalizing t x g r with
  | zero =>
    have gz : g=0 := by simpa using gsmall
    simp [gz,weave]
  | succ depth ih =>
    let v := g/2
    have vg : v<2^depth := by
      dsimp [v];apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      simpa [pow_succ] using gsmall
    have sp : 2*t ≤ 2*t*j := Nat.le_mul_of_pos_right _ jp
    have sj : (j-1)*t+t=j*t := by rw [←Nat.succ_mul];congr 1;omega
    let ev := x &&& bars (2*t*j) t 0 depth
    let od := (x >>> ((j-1)*t)) &&& bars (2*t*j) t t depth
    have branch (i : ℕ) (ri : i<2*t) :
        (weave j (depth+1) t x).testBit (2*t*v+i) =
          ((x.testBit (2*t*j*v+i) && decide (i<t)) ||
           (x.testBit ((j-1)*t+(2*t*j*v+i)) && decide (t ≤ i))) := by
      change (weave j depth (2*t) (ev ||| od)).testBit (2*t*v+i)=_
      rw [ih _ _ v i vg ri, show j*(2*t)*v=2*t*j*v by ring]
      simp only [ev,od,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
      rw [test_bars (by omega) vg (ri.trans_le sp),test_bars (by omega) vg (ri.trans_le sp)]
      simp only [Nat.zero_le,true_and,Nat.zero_add,show i<t+t by omega,and_true]
    have parity := Nat.mod_add_div g 2
    change g%2+2*v=g at parity
    have modlt:=Nat.mod_lt g (by decide : 0<2)
    rcases (show g=2*v ∨ g=2*v+1 by omega) with ge | ge
    · rw [ge,show t*(2*v)+r=2*t*v+r by ring,branch r (by omega)]
      simp only [rsmall,decide_true,Bool.and_true,show ¬t≤r by omega,decide_false,Bool.and_false,Bool.or_false]
      congr 1
      ring
    · rw [ge,show t*(2*v+1)+r=2*t*v+(t+r) by ring,branch (t+r) (by omega)]
      simp only [show ¬t+r<t by omega,decide_false,Bool.and_false,show t≤t+r by omega,decide_true,Bool.and_true,Bool.false_or]
      congr 1
      calc
        _ = ((j-1)*t+t)+2*t*j*v+r := by ring
        _ = _ := by rw [sj];ring

end PP77FiniteWord
end

section
/- Multiply each packed price total by its own denominator using the binary digits of the denominator. -/
namespace PP77FiniteWord
open PP77DensePacket

def stripe (depth k : ℕ) : ℕ := bars (33*(2^k*2)) (33*2^k) (33*2^k) (depth-(k+1))

theorem stripe_at {depth k i r : ℕ} (kd : k<depth) (ir : i<2^depth) (rb : r<33) :
    (stripe depth k).testBit (33*i+r) = decide (i/2^k%2=1) := by
  let t : ℕ := 2^k
  let q := i/(t*2)
  let u := i%(t*2)
  have tp : 0<t := pow_pos (by decide) _
  have modlim : u<t*2 := Nat.mod_lt _ (by omega)
  have span : 2^depth=2^(depth-(k+1))*(t*2) := by
    dsimp [t];rw [←pow_succ,←pow_add];congr 1;omega
  have qbound : q<2^(depth-(k+1)) := (Nat.div_lt_iff_lt_mul (by omega : 0<t*2)).mpr (span ▸ ir)
  have eq : 33*i+r=33*(t*2)*q+(33*u+r) := by
    have decomp : t*2*q+u=i := Nat.div_add_mod i (t*2)
    calc
      _ = 33*(t*2*q+u)+r := congrArg (fun a : ℕ=>33*a+r) decomp.symm
      _ = _ := by ring
  rw [eq,stripe,test_bars (by dsimp [t];omega) qbound (by omega : 33*u+r<33*(t*2))]
  have modsplit : u=i%t+t*(i/t%2) := Nat.mod_mul
  have lt := Nat.mod_lt i tp
  rcases Nat.mod_two_eq_zero_or_one (i/t) with z|z
  · change _=decide (i/t%2=1)
    rw [z,mul_zero,add_zero] at modsplit
    simp [z,show ¬33*t≤33*u+r by omega,t]
  · change _=decide (i/t%2=1)
    rw [z,mul_one] at modsplit
    simp [z,show 33*t≤33*u+r by omega,show 33*u+r<33*t+33*t by omega,t]

theorem stripe_keep (f : ℕ→ℕ) {depth k : ℕ} (kd : k<depth) (small : ∀ i, i<2^depth → f i<B) :
    (packet B f (2^depth) &&& stripe depth k)=
      packet B (fun i => (i/2^k%2)*f i) (2^depth) := by
  have size (i : ℕ) (hi : i<2^depth) : (i/2^k%2)*f i<B := by
    rcases Nat.mod_two_eq_zero_or_one (i/2^k) with h|h <;> simp [h,small i hi]
  apply Nat.eq_of_testBit_eq
  intro bit
  let i:=bit/33
  let r:=bit%33
  have rb : r<33 := Nat.mod_lt _ (by decide)
  have eq : bit=33*i+r := by simpa [i,r,Nat.add_comm] using (Nat.mod_add_div bit 33).symm
  rw [eq,Nat.testBit_and,packet_bit 33 (2^depth) i r f rb small,packet_bit 33 _ i r _ rb size]
  by_cases hi : i<2^depth
  · rw [if_pos hi,if_pos hi,stripe_at kd hi rb]
    rcases Nat.mod_two_eq_zero_or_one (i/2^k) with h|h <;> simp [h]
  · simp [hi]

def indexScale (x depth : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => indexScale x depth k + ((x &&& stripe depth k) <<< k)

theorem index_part (f : ℕ→ℕ) {depth k : ℕ} (small : ∀ i, i<2^depth → f i<B)
    (kl : k≤depth) : indexScale (packet B f (2^depth)) depth k=
      packet B (fun i=>(i%2^k)*f i) (2^depth) := by
  induction k with
  | zero =>
    simp only [indexScale,pow_zero,Nat.mod_one,zero_mul]
    simpa using (packet_scale B (2^depth) 0 (fun _=>0)).symm
  | succ k ih =>
    have kd : k<depth := kl
    rw [indexScale,ih kd.le,stripe_keep f kd small,Nat.shiftLeft_eq,Nat.mul_comm _ (2^k),
      ←packet_scale,←packet_add]
    apply packet_ext
    intro i _
    rw [pow_succ,Nat.mod_mul]
    ring

theorem index_full (f : ℕ→ℕ) (depth : ℕ) (small : ∀ i, i<2^depth → f i<B) :
    indexScale (packet B f (2^depth)) depth depth=packet B (fun i=>i*f i) (2^depth) := by
  rw [index_part f small le_rfl]
  apply packet_ext
  intro i hi
  rw [Nat.mod_eq_of_lt hi]

end PP77FiniteWord
end

section
/- Limit the decoded prices to the finite problem and check the price total by the same folding rule. -/
namespace PP77FiniteWord
open PP77DensePacket Finset

def price (x n i : ℕ) : ℕ :=
  if i=0 ∨ n < i then 0 else (x >>> (33*i)) % 2^13

def tape (x n : ℕ) : ℕ :=
  let z := (x &&& bars 33 13 0 (n.log2+1)) &&& mask (33*(n+1))
  (z >>> 33) <<< 33

theorem price_lt (x n i : ℕ) : price x n i < 2^13 := by
  unfold price
  split_ifs <;> first | decide | exact Nat.mod_lt _ (by decide)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem tape_bit (x n i r : ℕ) (rb : r < 33) :
    (tape x n).testBit (33*i+r)=(price x n i).testBit r := by
  unfold tape
  simp only [Nat.testBit_shiftLeft]
  by_cases hz : i=0
  · subst i
    simp [price,Nat.not_le_of_gt rb]
  have big : 33 ≤ 33*i+r := by omega
  simp only [big,decide_true,Bool.true_and,Nat.testBit_shiftRight]
  simp only [show 33+(33*i+r-33)=33*i+r by omega]
  simp only [Nat.testBit_and,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases hi : i ≤ n
  · have ig : i < 2^(n.log2+1) := hi.trans_lt Nat.lt_log2_self
    have tg := test_bars (step:=33) (width:=13) (off:=0) (by decide) ig rb
    simp only [tg]
    simp only [price,hz,Nat.not_lt_of_ge hi,or_self,if_false,
      Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [show 33*i+r < 33*(n+1) by omega,Bool.and_comm]
  · simp [price,show n < i by omega,show ¬33*i+r < 33*(n+1) by omega]

theorem tape_eq (x n len : ℕ) (enough : n < len) :
    tape x n = packet B (price x n) len := by
  apply Nat.eq_of_testBit_eq
  intro bit
  let i:=bit/33
  let r:=bit%33
  have rb : r < 33 := Nat.mod_lt _ (by decide)
  have eq : bit=33*i+r := by simpa [i,r,Nat.add_comm] using (Nat.mod_add_div bit 33).symm
  have fit (j : ℕ) (_ : j < len) : price x n j < B := (price_lt _ _ _).trans (by decide)
  rw [eq,tape_bit _ _ _ _ rb,packet_bit 33 len i r _ rb fit]
  split_ifs with hi
  · rfl
  · simp [price,show n < i by omega]

theorem padding {n b : ℕ} (bp : 0<b) : n<b*2^((n/b).log2+1) := by
  have h := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_log2_self (n:=n/b))
  simpa [Nat.mul_comm] using h

theorem small_price {x n b : ℕ} (bp : 0<b) (limit : n≤250000) :
    (foldSmall b ((n/b).log2+1) (tape x n))%B =
      ∑ j∈Icc 1 (n/b),price x n (b*j) := by
  let k:=(n/b).log2+1
  have size : n<b*2^k := padding bp
  have pw : 2^k≤2^18 := by
    have ly : (n/b).log2 < 18 := by
      by_cases h : n/b=0
      · simp [h]
      · apply (Nat.log2_lt h).mpr
        exact ((Nat.div_le_self _ _).trans limit).trans_lt (by decide)
    exact Nat.pow_le_pow_right (by decide) ly
  rw [tape_eq _ _ _ size,fold_correct b k bp (price x n) (2^13) (fun i _ => (price_lt _ _ i).le)
     ((Nat.mul_le_mul_left (2^13) pw).trans_lt (by decide))]
  have sub : Icc 1 (n/b) ⊆ range (2^k) := fun i hi => mem_range.mpr ((mem_Icc.mp hi).2.trans_lt Nat.lt_log2_self)
  symm
  apply sum_subset sub
  intro i hi hn
  by_cases z : i=0
  · simp [z,price]
  · have large : n/b < i := by
      by_contra! le
      exact hn (mem_Icc.mpr ⟨by omega,le⟩)
    have high : n<b*i := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul bp).mp large
    simp [price,high]

end PP77FiniteWord
end

section
/- Packed sums on consecutive denominators using positive selected multipliers. -/
namespace PP77FiniteWord
open Finset PP77DensePacket

def window (x a j d : ℕ) : ℕ :=
  let span:=33*2^d
  let sub:=(x >>> (33*j*a)) &&& mask (j*span)
  (if j=1 then sub else weave j d 33 sub) &&& mask span

theorem window_eq {x n a j d : ℕ} (jp : 0 < j) :
    window (tape x n) a j d = packet B (fun i=>price x n (j*(a+i))) (2^d) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  let i:=bit/33
  let r:=bit%33
  have rb : r < 33 := Nat.mod_lt _ (by decide)
  have eq : bit=33*i+r := by simpa [i,r,Nat.add_comm] using (Nat.mod_add_div bit 33).symm
  let span:=33*2^d
  let sub:=(tape x n >>> (33*j*a)) &&& mask (j*span)
  change (((if j=1 then sub else weave j d 33 sub) &&& mask span).testBit bit)=_
  rw [eq,Nat.testBit_and,show (mask span).testBit (33*i+r)=decide (33*i+r < span) by
      simp [mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one],
    packet_bit 33 _ i r _ rb (fun k _ => (price_lt x n (j*(a+k))).trans (by decide))]
  by_cases hi : i < 2^d
  · have bitbound : 33*i+r < span := by dsimp [span];omega
    simp only [bitbound,decide_true,Bool.and_true,if_pos hi]
    change ((if j=1 then sub else weave j d 33 sub).testBit (33*i+r))=_
    have get : (if j=1 then sub else weave j d 33 sub).testBit (33*i+r) =
        sub.testBit (j*33*i+r) := by
      split_ifs with one
      · rw [one,one_mul]
      · exact weave_bit j jp d 33 sub i r hi rb
    rw [get]
    have extra : j*33*i+r < j*span := by
      have p := Nat.mul_le_mul_left (j*33) (Nat.succ_le_of_lt hi)
      have hp := Nat.le_mul_of_pos_left 33 jp
      dsimp [span];rw [←Nat.mul_assoc]
      rw [Nat.mul_succ] at p
      omega
    dsimp only [sub]
    rw [Nat.testBit_and,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true extra]
    simp only [Bool.and_true,Nat.testBit_shiftRight]
    rw [show 33*j*a+(j*33*i+r)=33*(j*(a+i))+r by ring,tape_bit _ _ _ _ rb]
  · simp [hi,show ¬33*i+r < span by dsimp [span];omega]

def part (f : ℕ → ℕ) (b lo k : ℕ) : ℕ := ∑ i∈range k,f ((lo+i)*b)

def band (x a d lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => window x a (lo+k) d + band x a d lo k

theorem band_eq (x n a d lo k : ℕ) (lp : 0 < lo) :
    band (tape x n) a d lo k = packet B (fun i=>part (price x n) (a+i) lo k) (2^d) := by
  induction k with
  | zero =>
    simp only [band,part,range_zero,sum_empty]
    simpa using (packet_scale B (2^d) 0 (fun _=>0)).symm
  | succ k ih =>
    rw [band,window_eq (by omega),ih,←packet_add]
    apply packet_ext
    intro i _
    simp [part,sum_range_succ,add_comm]

theorem part_le (x n b lo k : ℕ) (bp : 0 < b) (lp : 0 < lo) :
    part (price x n) b lo k ≤ ∑ j∈Icc 1 (n/b),price x n (b*j) := by
  let S := (range k).image (fun i=>lo+i)
  let T := Icc 1 (max (lo+k) (n/b))
  have inj : Set.InjOn (fun i=>lo+i) (range k : Finset ℕ) := fun _ _ _ _ eq => Nat.add_left_cancel eq
  have eq : part (price x n) b lo k = ∑ j∈S,price x n (b*j) := by
    rw [Finset.sum_image inj]
    simp [part,Nat.mul_comm]
  have st : S ⊆ T := by
    rintro m hm
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hm
    exact mem_Icc.mpr ⟨by omega, (Nat.add_le_add_left (mem_range.mp hv).le lo).trans (le_max_left _ _)⟩
  have sub : Icc 1 (n/b) ⊆ T := fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (le_max_right _ _)⟩
  have ext : ∑ j∈Icc 1 (n/b),price x n (b*j) = ∑ j∈T,price x n (b*j) := by
    apply sum_subset sub
    intro j hj hn
    have u := (mem_Icc.mp hj).1
    have big : n/b < j := by
      by_contra! low
      exact hn (mem_Icc.mpr ⟨u,low⟩)
    simp [price,show n < b*j by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul bp).mp big]
  rw [eq,ext]
  exact sum_le_sum_of_subset_of_nonneg st (fun _ _ _ => Nat.zero_le _)

end PP77FiniteWord
end

section
namespace PP77FiniteWord
open PP77DensePacket Finset

def paid (word a d lo k D : ℕ) : Bool :=
  let F:=band word a d lo k
  let ones:=repeatMask 33 d
  let guard:=ones <<< 32
  ((guard+indexScale F d d+a*F-D*ones) &&& guard)==guard

theorem constant_packet (c d : ℕ) :
    c*repeatMask 33 d = packet B (fun _=>c) (2^d) := by
  rw [repeat_eq,←packet_scale]
  simp only [mul_one]

theorem paid_sound {x n a d lo k D : ℕ} (lp : 0 < lo) (ap : 0 < a)
    (kl : k ≤ 256) (fit : (a+2^d)*(k*2^13) < 2^32) (dl : D ≤ 2^32)
    (ok : paid (tape x n) a d lo k D=true) :
    ∀ i, i < 2^d → D ≤ (a+i)*(∑ j∈Icc 1 (n/(a+i)),price x n ((a+i)*j)) := by
  let f:=fun i=>part (price x n) (a+i) lo k
  have digitSmall : k*2^13 < B := (Nat.mul_le_mul_right _ kl).trans_lt (by decide)
  have bound (i : ℕ) : f i ≤ k*2^13 := by
    calc
      _ ≤ ∑ _j∈range k,2^13 := sum_le_sum fun j _=>(price_lt _ _ _).le
      _ = k*2^13 := by simp
  have guardEq : (repeatMask 33 d <<< 32) = packet B (fun _=>2^32) (2^d) := by
    rw [Nat.shiftLeft_eq,mul_comm,constant_packet]
  have big (i : ℕ) (hi : i < 2^d) : 2^32+0+(a+i)*f i < 2^33 := by
    have le := Nat.mul_le_mul (Nat.add_le_add_left hi.le a) (bound i)
    omega
  have combine : (repeatMask 33 d <<< 32)+indexScale (band (tape x n) a d lo k) d d +
      a*band (tape x n) a d lo k = packet B (fun i=>2^32+0+(a+i)*f i) (2^d) := by
    rw [band_eq _ _ _ _ _ _ lp,guardEq]
    change _+indexScale (packet B f (2^d)) d d + a*packet B f (2^d) = _
    rw [index_full f d (fun i _ => (bound i).trans_lt digitSmall),←packet_scale,←packet_add,←packet_add]
    apply packet_ext
    intro i _
    ring
  change (_ == _)=true at ok
  have check := (beq_iff_eq.mp ok)
  have norm : ((packet B (fun i=>2^32+0+(a+i)*f i) (2^d)-packet B (fun _=>D) (2^d)) &&&
      packet B (fun _=>2^32) (2^d))=packet B (fun _=>2^32) (2^d) := by
    rw [←combine,←constant_packet,←guardEq]
    exact check
  have g:=guards (w:=33) (s:=32) (H:=0) (by decide) (fun _=>D) (fun i=>(a+i)*f i)
    (fun i _=>by dsimp;omega) big norm
  intro i hi
  exact (show D ≤ (a+i)*f i by simpa using g i hi).trans
    (Nat.mul_le_mul_left _ (part_le x n (a+i) lo k (by omega) lp))

def Covered (x n D l r : ℕ) : Prop :=
  ∀ b, l ≤ b → b < r → PP77Finite.demand D b ≤ ∑ j∈Icc 1 (n/b),price x n (b*j)

theorem demand_le {b D s : ℕ} (bp : 0 < b) (le : D ≤ b*s) : PP77Finite.demand D b ≤ s := by
  unfold PP77Finite.demand
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul bp).mpr
  rw [Nat.succ_mul,Nat.mul_comm s b]
  omega

theorem large_range {x n a d lo k D : ℕ} (lp : 0 < lo) (ap : 0 < a)
    (kl : k ≤ 256) (fit : (a+2^d)*(k*2^13) < 2^32) (dl : D ≤ 2^32)
    (ok : paid (tape x n) a d lo k D=true) : Covered x n D a (a+2^d) := by
  intro b bl bu
  have h:=paid_sound lp ap kl fit dl ok (b-a) (by omega)
  rw [Nat.add_sub_of_le bl] at h
  exact demand_le (by omega) h

def Segment (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n ≤ hi → ∀ (A : Finset ℕ),
    Erdos542.IsLcmFree n A → ∑ a∈A,(1:ℝ)/a ≤ 1

theorem join_segments {a b c : ℕ} (l : Segment a b) (r : Segment (b+1) c) : Segment a c := by
  intro n hn nh
  by_cases h : n ≤ b
  · exact l n hn h
  · exact r n (by omega) nh

end PP77FiniteWord
end

section
/- Construct nonnegative prices at each threshold by simultaneous integer arithmetic. -/
namespace PP77FiniteWord

def ramp : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    let half:=2^d
    let x:=ramp d
    x + ((x+half*repeatMask 33 d) <<< (33*half))

def divLoop (den guard : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,q => q
  | k+1,r,q =>
    let t:=den <<< k
    let ok:=((guard+r-t) &&& guard) >>> 32
    let selected:=(ok*mask 33) &&& t
    divLoop den guard k (r-selected) (q+(ok <<< k))

def demands (a d D : ℕ) : ℕ :=
  let ones:=repeatMask 33 d
  let den:=a*ones+ramp d
  divLoop den (ones <<< 32) ((D/a).log2+2) ((D-1)*ones+den) 0

def spread (j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | d+1,t,x =>
    let prev:=spread j d (2*t) x
    let even:=bars (2*t*j) t 0 d
    (prev &&& even) ||| ((prev &&& (even <<< t)) <<< ((j-1)*t))

def shortfall (word n D a : ℕ) : ℕ :=
  let count:=(foldSmall a ((n/a).log2+1) word) &&& mask 33
  (D+a-1)/a-count

def costOf (word n : ℕ) : ℕ := (foldSmall 1 (n.log2+1) word) &&& mask 33


end PP77FiniteWord
end

section
/- Compactly construct the effective integer weights. All numerical inequalities are checked separately. -/
namespace PP77FiniteWord

def factor (m : ℕ) : ℕ :=
  if m%2=0 then 2 else if m%3=0 then 3 else if m%5=0 then 5 else if m%7=0 then 7 else
  if m%11=0 then 11 else if m%13=0 then 13 else if m%17=0 then 17 else if m%19=0 then 19 else
  if m%23=0 then 23 else if m%29=0 then 29 else if m%31=0 then 31 else 0

def projectTo (P m : ℕ) : ℕ := let f:=factor m; if f ≤ P then m/f else 0

def reservePart (p a : ℕ) : ℕ → ℕ
  | 0 => if factor (p*a)=p then 2048 else 0
  | d+1 =>
    let width:=2^d
    reservePart p a d + (reservePart p (a+width) d <<< (33*width))

def reserve (n hi P : ℕ) : ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31].foldl (fun x p =>
    let a:=n/p+1
    let len:=hi/p+1-a
    if P < p || len=0 then x else
    let d:=(len-1).log2+(if len=1 then 0 else 1)
    x+((reservePart p a d &&& mask (33*len)) <<< (33*a))) 0

structure Selection where
  total : ℕ
  cheapest : ℕ
  index : ℕ

def choose (data a d lo ones guard : ℕ) : ℕ → Selection
  | 0 => let t:=window data a lo d; ⟨t,t,lo*ones⟩
  | k+1 =>
    let s:=choose data a d lo ones guard k
    let j:=lo+k+1
    let t:=window data a j d
    let prefer:=(((guard+s.cheapest-t-ones) &&& guard) >>> 32)*mask 33
    ⟨s.total+t,(t &&& prefer) ||| (s.cheapest ^^^ (s.cheapest &&& prefer)),
      ((j*ones) &&& prefer) ||| (s.index ^^^ (s.index &&& prefer))⟩

def disperse (index delta a d lo ones guard : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let j:=lo+k
    let mismatch:=((index ^^^ (j*ones))+ones*mask 32) &&& guard
    let equal:=(guard ^^^ mismatch) >>> 32
    let piece:=delta &&& (equal*mask 33)
    let spaced:=if j=1 then piece else spread j d 33 piece
    (spaced <<< (33*j*a)) + disperse index delta a d lo ones guard k

def minBucket (n D q data : ℕ) : ℕ :=
  let a:=max 2 (n/(q+1)+1)
  let len:=n/q+1-a
  if len=0 then data else
  let d:=(len-1).log2+(if len=1 then 0 else 1)
  let lo:=q/2+1
  let ones:=repeatMask 33 d
  let guard:=ones <<< 32
  let s:=choose data a d lo ones guard (q-lo)
  let existing:=s.total+band data a d 1 (lo-1)
  let diff:=guard+demands a d D-existing
  let flags:=(diff &&& guard) >>> 32
  let delta:=(diff &&& (flags*mask 32)) &&& mask (33*len)
  if lo=q then data+((if lo=1 then delta else spread lo d 33 delta) <<< (33*lo*a))
  else data+disperse s.index delta a d lo ones guard (q+1-lo)

def createMin (n D : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => minBucket n D (k+1) (createMin n D k x)

def certificate (n hi P : ℕ) : ℕ := createMin n (2048*(n+1)) 36 (reserve n hi P)
end PP77FiniteWord
end

section
/- A high denominator shares a resource with the old divisors of one of its proper divisors. -/
namespace PP77FiniteStretch
open Finset PP77Finite PP77FiniteWord

def used (B : Finset ℕ) (v : ℕ) : Prop := ∃ b∈B,b∣v
instance (B : Finset ℕ) (v : ℕ) : Decidable (used B v) := inferInstanceAs (Decidable (∃ b∈B,b∣v))

theorem old_budget {n D : ℕ} (w deb : ℕ → ℕ) {A : Finset ℕ}
    (ad : Erdos542.IsLcmFree n A) (nontriv : 1∉A)
    (rows : ∀ a∈A, demand D a ≤ (∑ i∈Icc 1 (n/a), w (a*i)) + deb a) :
    ∑ a∈A,(D:ℚ)/a ≤ ((∑ m∈(Icc 1 n).filter (used A),w m) + ∑ a∈A,deb a : ℕ) := by
  classical
  let U := (Icc 1 n).filter (used A)
  have one (a : ℕ) (ha : a∈A) :
      (D:ℚ)/a ≤ (((∑ m∈U.filter (a∣·),w m)+deb a:ℕ):ℚ) := by
    have pos : 0 < a := (mem_Icc.mp (ad.1 ha)).1
    have inj : Set.InjOn (fun j : ℕ=> a*j) (Icc 1 (n/a) : Finset ℕ) :=
      fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left pos eq
    have sub : ((Icc 1 (n/a)).image (fun j=> a*j)) ⊆ U.filter (a∣·) := by
      rintro m hm
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hm
      have limits:=mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pos limits.1,
          (Nat.mul_le_mul_left a limits.2).trans (Nat.mul_div_le n a)⟩,⟨a,ha,dvd_mul_right _ _⟩⟩,dvd_mul_right _ _⟩
    have sumle:=sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _=> Nat.zero_le _)
    rw [sum_image inj] at sumle
    exact (round_up D a pos).trans (by exact_mod_cast (rows a ha).trans (Nat.add_le_add_right sumle _))
  have eq (a : ℕ) : (∑ m∈U.filter (a∣·),w m)=∑ m∈U,if a∣m then w m else 0 := sum_filter _ _ 
  have total : ∑ a∈A,∑ m∈U.filter (a∣·),w m ≤ ∑ m∈U,w m := by
    simp_rw [eq]
    rw [sum_comm]
    apply sum_le_sum
    intro m hm
    have bounds:=mem_Icc.mp (mem_filter.mp hm).1
    have card : (A.filter (·∣m)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨aa,da⟩:=mem_filter.mp ha
      obtain ⟨bb,db⟩:=mem_filter.mp hb
      by_contra ne
      have high:=ad.2 aa bb ne
      have low:=Nat.le_of_dvd bounds.1 (Nat.lcm_dvd da db)
      omega
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    simpa using Nat.mul_le_mul_right (w m) card
  have s:=sum_le_sum one
  simp only [Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib] at s ⊢
  have tc : (∑ a∈A,∑ m∈U.filter (a∣·),(w m:ℚ)) ≤ ∑ m∈U,(w m:ℚ) := by exact_mod_cast total
  exact s.trans (add_le_add tc le_rfl)

theorem tiny_card {n t : ℕ} {B : Finset ℕ} (ad : Erdos542.IsLcmFree n B) (lim : t*t ≤ n) :
    (B.filter (· ≤ t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ii,it⟩:=mem_filter.mp hi
  obtain ⟨jj,jt⟩:=mem_filter.mp hj
  by_contra ne
  have high:=ad.2 ii jj ne
  have prod:=Nat.mul_le_mul it jt
  have pos:=Nat.mul_pos (mem_Icc.mp (ad.1 ii)).1 (mem_Icc.mp (ad.1 jj)).1
  have low:=Nat.le_of_dvd pos (Nat.lcm_dvd (dvd_mul_right i j) (dvd_mul_left j i))
  omega

theorem charge {n hi D u extra unmatched : ℕ} (w deb proj : ℕ → ℕ)
    (nhi : n ≤ hi) (du : D ≤ (n+1)*u)
    (map_ok : ∀ m∈Icc (n+1) hi,proj m≠0 → proj m∈Icc 1 n ∧ proj m∣m ∧ u ≤ w (proj m))
    (distinct : Set.InjOn proj ((Icc (n+1) hi).filter (fun m=> proj m≠0) : Finset ℕ))
    (unmap : ((Icc (n+1) hi).filter (fun m=> proj m=0)).card ≤ unmatched)
    (dp : 0 < D) (rows : ∀ b, 2 ≤ b → b ≤ n → demand D b ≤ (∑ j∈Icc 1 (n/b),w (b*j))+deb b)
    (extra_ok : ∀ B, Erdos542.IsLcmFree n B → 1∉B → ∑ b∈B,deb b ≤ extra)
    (budget : (∑ v∈Icc 1 n,w v)+extra+unmatched*u ≤ D) : Segment n hi := by
  classical
  intro k nk kh A ad
  by_cases unit : 1∈A
  · have e : A={1} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨unit,?_⟩
      intro b hb
      by_contra ne
      have h:=ad.2 unit hb (fun e=> ne e.symm)
      simpa using (not_le_of_gt h) (by simpa using (mem_Icc.mp (ad.1 hb)).2)
    simp [e]
  let B:=A.filter (· ≤ n)
  let C:=A.filter (fun m=> ¬m ≤ n)
  let Y:=C.filter (fun m=> proj m≠0)
  let Z:=C.filter (fun m=> ¬proj m≠0)
  let U:=(Icc 1 n).filter (used B)
  have bfree : Erdos542.IsLcmFree n B :=
    ⟨fun b hb => mem_Icc.mpr ⟨(mem_Icc.mp (ad.1 (mem_filter.mp hb).1)).1,(mem_filter.mp hb).2⟩,
     fun a ha b hb ne=> nk.trans_lt (ad.2 (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne)⟩
  have nou : 1∉B := fun h=> unit (mem_filter.mp h).1
  have old:=old_budget w deb bfree nou (fun b h=> rows b
    (by have h1: b≠1:=fun e=> nou (e ▸ h);have h2: 1 ≤ b:=(mem_Icc.mp (bfree.1 h)).1;omega)
    (mem_Icc.mp (bfree.1 h)).2)
  have csub : C ⊆ Icc (n+1) hi := by
    intro m hm
    obtain ⟨aa,bb⟩:=mem_filter.mp hm
    exact mem_Icc.mpr ⟨by omega,((mem_Icc.mp (ad.1 aa)).2).trans kh⟩
  have ratio (m : ℕ) (hm : m∈C) : (D:ℚ)/m ≤ u := by
    have low: n+1 ≤ m := (mem_Icc.mp (csub hm)).1
    apply (div_le_iff₀ (show (0:ℚ) < m by exact_mod_cast (show 0 < m by omega))).mpr
    exact_mod_cast (show D ≤ u*m by rw [mul_comm];exact du.trans (Nat.mul_le_mul_right u low))
  have oldNew : Disjoint U (Y.image proj) := by
    apply Finset.disjoint_left.mpr
    intro v hv hy
    obtain ⟨m,hm,rfl⟩:=mem_image.mp hy
    obtain ⟨mc,pz⟩:=mem_filter.mp hm
    obtain ⟨b,hb,dv⟩:=(mem_filter.mp hv).2
    obtain ⟨pbd,pm,_⟩:=map_ok m (csub mc) pz
    have db:=dv.trans pm
    have bsmall: b ≤ n := (mem_filter.mp hb).2
    have mlarge:= (mem_Icc.mp (csub mc)).1
    have high:=ad.2 (mem_filter.mp hb).1 (mem_filter.mp mc).1 (by omega : b≠m)
    have eql:=Nat.lcm_eq_right db
    have mk: m ≤ k := (mem_Icc.mp (ad.1 (mem_filter.mp mc).1)).2
    omega
  have ys : Y.image proj ⊆ Icc 1 n := by
    intro v hv
    obtain ⟨m,hm,rfl⟩:=mem_image.mp hv
    exact (map_ok m (csub (mem_filter.mp hm).1) (mem_filter.mp hm).2).1
  have rst : (∑ v∈U,w v)+(∑ m∈Y,w (proj m)) ≤ ∑ v∈Icc 1 n,w v := by
    have inj : Set.InjOn proj (Y : Finset ℕ) := by
      intro a ha b hb eq
      exact distinct (mem_filter.mpr ⟨csub (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
        (mem_filter.mpr ⟨csub (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩) eq
    rw [←sum_image inj,←sum_union oldNew]
    exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) ys) (fun _ _ _=> Nat.zero_le _)
  have zsub : Z ⊆ (Icc (n+1) hi).filter (fun m=> proj m=0) := by
    intro m hm
    obtain ⟨mc,zz⟩:=mem_filter.mp hm
    exact mem_filter.mpr ⟨csub mc,Classical.byContradiction zz⟩
  have ysCost : ∑ m∈Y,(D:ℚ)/m ≤ ((∑ m∈Y,w (proj m):ℕ):ℚ) := by
    rw [Nat.cast_sum]
    exact sum_le_sum fun m hm => (ratio m (mem_filter.mp hm).1).trans (by
      exact_mod_cast (map_ok m (csub (mem_filter.mp hm).1) (mem_filter.mp hm).2).2.2)
  have zsCost : ∑ m∈Z,(D:ℚ)/m ≤ ((unmatched*u:ℕ):ℚ) := by
    have h:=sum_le_sum (s:=Z) (fun m hm=> ratio m (mem_filter.mp hm).1)
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (by exact_mod_cast Nat.mul_le_mul_right u ((card_le_card zsub).trans unmap))
  have e1 : ∑ m∈Y,(D:ℚ)/m + ∑ m∈Z,(D:ℚ)/m=∑ m∈C,(D:ℚ)/m := sum_filter_add_sum_filter_not _ _ _
  have e2 : ∑ m∈B,(D:ℚ)/m + ∑ m∈C,(D:ℚ)/m=∑ m∈A,(D:ℚ)/m := sum_filter_add_sum_filter_not _ _ _
  have added:=add_le_add old (add_le_add ysCost zsCost)
  rw [e1,e2] at added
  have eb:=extra_ok B bfree nou
  have total : (∑ m∈U,w m)+(∑ b∈B,deb b)+((∑ m∈Y,w (proj m))+unmatched*u) ≤ D := by omega
  have q : ∑ m∈A,(D:ℚ)/m ≤ D := added.trans (by exact_mod_cast total)
  have mul : (D:ℚ)*(∑ m∈A,(1:ℚ)/m)=∑ m∈A,(D:ℚ)/m := by rw [mul_sum];exact sum_congr rfl fun _ _=> by ring
  rw [←mul] at q
  have qr : (∑ m∈A,(1:ℚ)/m) ≤ 1 := le_of_mul_le_mul_left (by simpa using q : (D:ℚ)*_ ≤ D*1) (by exact_mod_cast dp)
  have real:=Rat.cast_le (K:=ℝ) |>.mpr qr
  simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using real
end PP77FiniteStretch
end

section
/- Soundness of the numerical bounds for uncovered small denominators and additional thresholds. -/
namespace PP77FiniteStretch
open Finset PP77Finite PP77FiniteWord

def mapCheck (x n P : ℕ) : ℕ → Bool
  | m => let v:=projectTo P m
         if v=0 then true else decide (0 < v ∧ v ≤ n ∧ m%v=0 ∧ m ≤ P*v ∧ 2048 ≤ price x n v)

def mapRange (x n P : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => mapCheck x n P (n+k+1) && mapRange x n P k

def unassigned (n P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if projectTo P (n+k+1)=0 then 1 else 0)+unassigned n P k

theorem map_range {x n P k : ℕ} (ok : mapRange x n P k=true) :
    ∀ m∈Icc (n+1) (n+k),mapCheck x n P m=true := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [mapRange,Bool.and_eq_true] at ok
    intro m hm
    obtain ⟨ml,mu⟩:=mem_Icc.mp hm
    by_cases e : m=n+k+1
    · exact e ▸ ok.1
    · exact ih ok.2 m (mem_Icc.mpr ⟨ml,by omega⟩)

theorem unmapped_eq (n P k : ℕ) :
    ((Icc (n+1) (n+k)).filter (fun m=>projectTo P m=0)).card=unassigned n P k := by
  induction k with
  | zero => simp [unassigned]
  | succ k ih =>
    have e : Icc (n+1) (n+(k+1))=insert (n+k+1) (Icc (n+1) (n+k)) := by
      ext v
      simp only [mem_Icc,mem_insert]
      omega
    rw [e]
    have none : n+k+1∉(Icc (n+1) (n+k)).filter (fun m=>projectTo P m=0) := by simp
    by_cases nz : projectTo P (n+k+1)=0 <;> simp [filter_insert,nz,none,ih,unassigned,add_comm]

theorem map_values {x n hi P : ℕ} (nh : n ≤ hi) (ok : mapRange x n P (hi-n)=true)
    {m : ℕ} (mem : m∈Icc (n+1) hi) (nz : projectTo P m≠0) :
    projectTo P m∈Icc 1 n ∧ projectTo P m∣m ∧ 2048 ≤ price x n (projectTo P m) ∧ m ≤ P*projectTo P m := by
  have mc:=map_range ok m (by simpa only [Nat.add_sub_of_le nh] using mem)
  simp only [mapCheck,nz,if_false,decide_eq_true_eq] at mc
  exact ⟨mem_Icc.mpr ⟨mc.1,mc.2.1⟩,Nat.dvd_of_mod_eq_zero mc.2.2.1,mc.2.2.2.2,mc.2.2.2.1⟩

theorem map_inj {x n hi P : ℕ} (nh : n ≤ hi) (width : P*(hi-n) ≤ n)
    (ok : mapRange x n P (hi-n)=true) :
    Set.InjOn (projectTo P) ((Icc (n+1) hi).filter (fun m=>projectTo P m≠0) : Finset ℕ) := by
  have sep (a b : ℕ) (ha : a∈(Icc (n+1) hi).filter (fun m=>projectTo P m≠0))
      (hb : b∈(Icc (n+1) hi).filter (fun m=>projectTo P m≠0))
      (same : projectTo P a=projectTo P b) : ¬a < b := by
    intro ab
    have aa:=map_values nh ok (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have bb:=map_values nh ok (mem_filter.mp hb).1 (mem_filter.mp hb).2
    have dv : projectTo P a∣b-a := Nat.dvd_sub (same ▸ bb.2.1) aa.2.1
    have small:=Nat.le_of_dvd (show 0 < b-a by omega) dv
    have la:=(mem_Icc.mp (mem_filter.mp ha).1).1
    have ub:=(mem_Icc.mp (mem_filter.mp hb).1).2
    have bound:=Nat.mul_le_mul_left P (show projectTo P a ≤ hi-n by omega)
    have low:=aa.2.2.2
    omega
  intro a ha b hb eq
  exact Nat.le_antisymm (Nat.le_of_not_gt (sep _ _ hb ha eq.symm)) (Nat.le_of_not_gt (sep _ _ ha hb eq))

def maxCheck (word n D limit a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (shortfall word n D (a+k) ≤ limit) && maxCheck word n D limit a k

def debit (word n D a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => shortfall word n D (a+k)+debit word n D a k

theorem max_works {word n D limit a k : ℕ} (ok : maxCheck word n D limit a k=true) :
    ∀ b, a ≤ b → b < a+k → shortfall word n D b ≤ limit := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [maxCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro b bl bh
    by_cases e : b=a+k
    · exact e ▸ ok.1
    · exact ih ok.2 b bl (by omega)

theorem debit_eq (word n D a k : ℕ) :
    ∑ b∈Ico a (a+k),shortfall word n D b=debit word n D a k := by
  induction k with
  | zero => simp [debit]
  | succ k ih =>
    rw [show a+(k+1)=a+k+1 by omega,sum_Ico_succ_top (by omega),ih,debit,add_comm]

theorem shortage {x n D b : ℕ} (bp : 0 < b) (lim : n ≤ 250000) :
    shortfall (tape x n) n D b = demand D b - ∑ j∈Icc 1 (n/b),price x n (b*j) := by
  rw [shortfall,and_mask,small_price bp lim];rfl

theorem debt_budget {x n D t cut cap mid : ℕ} (lim : n ≤ 250000) (ts : t*t ≤ n)
    (tc : t ≤ cut) (lo : 1 ≤ t) (cutn : cut ≤ n)
    (hi : Covered x n D (cut+1) (n+1))
    (checks : maxCheck (tape x n) n D cap 2 (t-1)=true)
    (sumcheck : debit (tape x n) n D (t+1) (cut-t) ≤ mid)
    {B : Finset ℕ} (ad : Erdos542.IsLcmFree n B) (nontriv : 1∉B) :
    ∑ b∈B,shortfall (tape x n) n D b ≤ cap+mid := by
  let f:=shortfall (tape x n) n D
  let L:=B.filter (·≤t)
  let R:=B.filter (fun b=>¬b≤t)
  have zero (b : ℕ) (bl : cut < b) (bh : b ≤ n) : f b=0 := by
    dsimp [f];rw [shortage (by omega) lim,Nat.sub_eq_zero_of_le (hi b bl (by omega))]
  have head : ∑ b∈L,f b ≤ cap := by
    have h : ∑ b∈L,f b ≤ ∑ _b∈L,cap := by
      apply sum_le_sum
      intro b hb
      obtain ⟨inB,bt⟩:=mem_filter.mp hb
      have bp:=(mem_Icc.mp (ad.1 inB)).1
      have ne : b≠1:=fun e=>nontriv (e ▸ inB)
      exact max_works checks b (by omega) (by omega)
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (by simpa [L] using Nat.mul_le_mul_right cap (tiny_card ad ts))
  have tail : ∑ b∈R,f b ≤ mid := by
    have rs : R⊆Ico (t+1) (n+1) := by
      intro b hb
      have h:=mem_filter.mp hb
      exact mem_Ico.mpr ⟨by omega,by have u:=(mem_Icc.mp (ad.1 h.1)).2;omega⟩
    have sub : Ico (t+1) (cut+1) ⊆ Ico (t+1) (n+1) := fun b hb =>
      mem_Ico.mpr ⟨(mem_Ico.mp hb).1,by have u:=(mem_Ico.mp hb).2;omega⟩
    have shrink : ∑ b∈Ico (t+1) (cut+1),f b=∑ b∈Ico (t+1) (n+1),f b := by
      apply sum_subset sub
      intro b hb hbad
      have bnd:=mem_Ico.mp hb
      apply zero _ (by by_contra! h;exact hbad (mem_Ico.mpr ⟨bnd.1,by omega⟩)) (by omega)
    have e : (t+1)+(cut-t)=cut+1 := by omega
    have eq:=debit_eq (tape x n) n D (t+1) (cut-t)
    rw [e] at eq
    exact (sum_le_sum_of_subset_of_nonneg (f:=f) rs (fun _ _ _=>Nat.zero_le _)).trans
      (shrink ▸ (eq ▸ sumcheck))
  rw [←sum_filter_add_sum_filter_not B (·≤t) f]
  exact Nat.add_le_add head tail
end PP77FiniteStretch
end

section
/- A finite collection of packed tests supplies every hypothesis of the interval estimate. -/
namespace PP77FiniteStretch
open Finset PP77FiniteWord PP77Finite

def tile (word n D a d : ℕ) : Bool :=
  decide (0 < a ∧ n/a ≤ 256 ∧ (a+2^d)*((n/a)*2^13) < 2^32 ∧ D ≤ 2^32) && paid word a d 1 (n/a) D

theorem tile_sound {x n D a d : ℕ} (ok : tile (tape x n) n D a d=true) : Covered x n D a (a+2^d) := by
  simp only [tile,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact large_range (by decide) ok.1.1 ok.1.2.1 ok.1.2.2.1 ok.1.2.2.2 ok.2

def highCheck (word n D : ℕ) : ℕ → ℕ → Bool
  | 0,a => if n < a then true else tile word n D a 0
  | d+1,a =>
    if n < a then true else if d+1 ≤ 10 ∧ a+2^(d+1) ≤ n+1 then tile word n D a (d+1)
    else highCheck word n D d a && highCheck word n D d (a+2^d)

theorem high_sound {x n D : ℕ} (d a : ℕ) (ok : highCheck (tape x n) n D d a=true) :
    ∀ b, a ≤ b → b < a+2^d → b ≤ n → demand D b ≤ ∑ j∈Icc 1 (n/b),price x n (b*j) := by
  induction d generalizing a with
  | zero =>
    intro b bl bh bn
    have al : ¬ n < a := by omega
    simp only [highCheck,al,if_false] at ok
    exact tile_sound ok b bl bh
  | succ d ih =>
    intro b bl bh bn
    have al : ¬ n < a := by omega
    simp only [highCheck,al,if_false] at ok
    split_ifs at ok with fits
    · exact tile_sound ok b bl bh
    · simp only [Bool.and_eq_true] at ok
      by_cases left : b < a+2^d
      · exact ih a ok.1 b bl left bn
      · apply ih (a+2^d) ok.2 b (by omega) _ bn
        rw [pow_succ] at bh;omega

def cut (n : ℕ) := max 1 (n/37)
def pivot (n : ℕ) := min n.sqrt (cut n)
def judge (x n hi P cost unknown mx mid : ℕ) : Bool :=
  let W:=tape x n
  let D:=2048*(n+1)
  let a:=cut n+1
  let p:=pivot n
  decide (n ≤ hi ∧ P*(hi-n) ≤ n ∧ n ≤ 250000 ∧ p*p ≤ n ∧ 1 ≤ p ∧ p ≤ cut n ∧ cut n ≤ n ∧
    cost+(mx+mid)+unknown*2048 ≤ D) &&
  (decide (costOf W n ≤ cost) && mapRange x n P (hi-n) &&
    decide (unassigned n P (hi-n) ≤ unknown) &&
    maxCheck W n D mx 2 (p-1) && decide (debit W n D (p+1) (cut n-p) ≤ mid) &&
    highCheck W n D (n.log2+1) a)

theorem verified {x n hi P cost unknown mx mid : ℕ}
    (ok : judge x n hi P cost unknown mx mid=true) : Segment n hi := by
  simp only [judge,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨nh,width,lim,square,one,pc,cn,budget⟩,parts⟩:=ok
  obtain ⟨⟨⟨⟨⟨costOK,mapped⟩,counted⟩,maxOK⟩,midOK⟩,highOK⟩:=parts
  let D:=2048*(n+1)
  have covered : Covered x n D (cut n+1) (n+1) := by
    intro b bl bh
    apply high_sound _ _ highOK b bl _ (by omega)
    have len : n < 2^(n.log2+1) := Nat.lt_log2_self
    omega
  have hcost:=small_price (x:=x) (n:=n) (b:=1) (by decide) lim
  simp only [Nat.div_one,one_mul] at hcost
  rw [costOf,and_mask,hcost] at costOK
  refine charge (n:=n) (hi:=hi) (D:=D) (extra:=mx+mid) (unmatched:=unknown) (u:=2048)
    (price x n) (shortfall (tape x n) n D) (projectTo P) nh (by dsimp [D];omega) ?_
    (map_inj nh width mapped) ?_ (by dsimp [D];omega) ?_ ?_ (by omega)
  · intro m hm nz
    have h:=map_values nh mapped hm nz
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have h:=unmapped_eq n P (hi-n)
    rw [Nat.add_sub_of_le nh] at h
    exact h.le.trans counted
  · intro b bl _
    rw [shortage (by omega) lim]
    omega
  · intro B ad nou
    exact debt_budget lim square pc one cn covered maxOK midOK ad nou
end PP77FiniteStretch
end

section
/- Keep local price lookups within small contiguous words. -/
namespace PP77FiniteStretch
open PP77FiniteWord

inductive Shelf where
  | leaf (word : ℕ)
  | branch (left right : Shelf)

def shelfSize (d : ℕ) := 128*2^d

def makeShelf : ℕ → ℕ → Shelf
  | 0,x => .leaf (x &&& mask (33*128))
  | d+1,x => let w:=33*shelfSize d
             .branch (makeShelf d (x &&& mask w)) (makeShelf d (x >>> w))

def getShelf : Shelf → ℕ → ℕ → ℕ
  | .leaf x,_,i => (x >>> (33*i)) &&& mask 13
  | .branch l r,d,i =>
    let span:=shelfSize (d-1)
    if i < span then getShelf l (d-1) i else getShelf r (d-1) (i-span)

theorem read_bits (x i k : ℕ) : ((x >>> (33*i)) &&& mask 13).testBit k =
    (x.testBit (33*i+k) && decide (k < 13)) := by
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem suffix_read (x d i : ℕ) (hi : i < d) :
    (((x &&& mask (33*d)) >>> (33*i)) &&& mask 13) = ((x >>> (33*i)) &&& mask 13) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [read_bits,read_bits,Nat.testBit_and]
  by_cases kl : k < 13
  · have v : 33*i+k < 33*d := by omega
    simp [kl,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,v]
  · simp [kl]

theorem get_eq (d x i : ℕ) (inside : i < shelfSize d) :
    getShelf (makeShelf d x) d i = (x >>> (33*i)) &&& mask 13 := by
  induction d generalizing x i with
  | zero =>
    change (((x &&& mask (33*128)) >>> (33*i)) &&& mask 13)=_
    exact suffix_read _ _ _ inside
  | succ d ih =>
    have sz : shelfSize (d+1)=shelfSize d+shelfSize d := by simp [shelfSize,pow_succ];ring
    simp only [makeShelf,getShelf,Nat.add_sub_cancel]
    split_ifs with low
    · rw [ih _ i low,suffix_read _ _ i low]
    · rw [ih _ _ (by omega),←Nat.shiftRight_add]
      rw [show 33*shelfSize d+33*(i-shelfSize d)=33*i by omega]

def height (n : ℕ) := (n/128).log2+1

theorem fits_shelf (n : ℕ) : n < shelfSize (height n) := by
  have h:= (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mp (Nat.lt_log2_self (n:=n/128))
  simpa [shelfSize,height,mul_comm] using h

def readPrice (s : Shelf) (n i : ℕ) : ℕ :=
  if i=0 ∨ n < i then 0 else getShelf s (height n) i

theorem reader_eq (x n : ℕ) : readPrice (makeShelf (height n) x) n = price x n := by
  funext i
  unfold readPrice price
  split_ifs with z
  · rfl
  · rw [get_eq _ _ _ (by have h:=fits_shelf n;omega),and_mask]

end PP77FiniteStretch
end

section
namespace PP77FiniteStretch
open PP77FiniteWord PP77Finite Finset

def mapFast (R : ℕ→ℕ) (n P : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let m:=n+k+1
    let v:=projectTo P m
    (if v=0 then true else decide (0 < v ∧ v ≤ n ∧ m%v=0 ∧ m ≤ P*v ∧ 2048 ≤ R v)) && mapFast R n P k

theorem mapFast_eq (x n P k : ℕ) : mapFast (readPrice (makeShelf (height n) x) n) n P k=mapRange x n P k := by
  rw [reader_eq]
  induction k with
  | zero => rfl
  | succ k ih => simp only [mapFast,mapRange,mapCheck,ih]


end PP77FiniteStretch
end

section
/- Extract a packed interval from its smallest enclosing portion of the price array. -/
namespace PP77FiniteStretch
open PP77FiniteWord
inductive Clips where
  | leaf (word : ℕ)
  | branch (word : ℕ) (left right : Clips)

def makeClips : ℕ → ℕ → Clips
  | 0,x => .leaf x
  | d+1,x =>
    let w:=33*shelfSize d
    .branch x (makeClips d (x &&& mask w)) (makeClips d (x >>> w))

def interval (x a count : ℕ) := (x >>> (33*a)) &&& mask (33*count)

def extract : Clips → ℕ → ℕ → ℕ → ℕ
  | .leaf x,_,a,count => interval x a count
  | .branch x l r,d,a,count =>
    let span:=shelfSize (d-1)
    if a+count ≤ span then extract l (d-1) a count
    else if span ≤ a then extract r (d-1) (a-span) count
    else interval x a count

theorem interval_bit (x a count k : ℕ) : (interval x a count).testBit k =
    (x.testBit (33*a+k) && decide (k < 33*count)) := by
  simp only [interval,Nat.testBit_and,Nat.testBit_shiftRight,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem interval_clip (x a span count : ℕ) (ok : a+count ≤ span) :
    interval (x &&& mask (33*span)) a count=interval x a count := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [interval_bit,Nat.testBit_and,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases inside : k < 33*count
  · simp [inside,show 33*a+k < 33*span by omega]
  · simp [inside]

theorem extract_eq (h x a count : ℕ) :
    extract (makeClips h x) h a count=interval x a count := by
  induction h generalizing x a with
  | zero => rfl
  | succ d ih =>
    simp only [makeClips,extract,Nat.add_sub_cancel]
    split_ifs with small right
    · rw [ih,interval_clip _ _ _ _ small]
    · rw [ih,interval,←Nat.shiftRight_add,show 33*shelfSize d+33*(a-shelfSize d)=33*a by omega]
      rfl
    · rfl

def windowC (c : Clips) (height a j d : ℕ) : ℕ :=
  let sub:=extract c height (j*a) (j*2^d)
  (if j=1 then sub else weave j d 33 sub) &&& mask (33*2^d)

theorem windowC_eq (height x a j d : ℕ) : windowC (makeClips height x) height a j d=window x a j d := by
  simp only [windowC,extract_eq,interval,window,←Nat.mul_assoc]
  congr 1
  simp only [mul_comm j 33,Nat.mul_assoc,mul_left_comm]

def bandC (c : Clips) (height a d lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => windowC c height a (lo+k) d + bandC c height a d lo k

theorem bandC_eq (height x a d lo k : ℕ) : bandC (makeClips height x) height a d lo k=band x a d lo k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bandC,windowC_eq,ih,band]
end PP77FiniteStretch
end

section
/- Compute certified upper bounds for a consecutive block of residual reciprocal demands. -/
namespace PP77FiniteStretch
open PP77FiniteWord PP77DensePacket Finset

def clean (x d : ℕ) := x &&& bars 33 15 0 d
def cleanDigit (x i : ℕ) := (x >>> (33*i)) &&& mask 15

theorem clean_eq (x d : ℕ) : clean x d=packet B (cleanDigit x) (2^d) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  let i:=bit/33
  let r:=bit%33
  have rb : r < 33 := Nat.mod_lt _ (by decide)
  have eq : bit=33*i+r := by simpa [i,r,Nat.add_comm] using (Nat.mod_add_div bit 33).symm
  have bounds (j : ℕ) (_ : j < 2^d) : cleanDigit x j < B := by
    rw [cleanDigit,and_mask]
    exact (Nat.mod_lt _ (by decide : 0 < 2^15)).trans (by decide)
  rw [eq,clean,Nat.testBit_and,packet_bit 33 _ i r _ rb bounds]
  by_cases hi : i < 2^d
  · rw [if_pos hi,test_bars (step:=33) (width:=15) (off:=0) (by decide) hi rb,cleanDigit]
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      Nat.zero_le,true_and,zero_add]
  · simp only [if_neg hi,Nat.zero_testBit]
    rw [bars_eq,packet_bit 33 _ i r _ rb (fun _ _ => by decide),if_neg hi]
    simp

def verifyFunds (x a d D : ℕ) : Bool :=
  let ones:=repeatMask 33 d
  let guard:=ones <<< 32
  ((guard+indexScale x d d+a*x-D*ones) &&& guard)==guard

theorem funds_sound (f : ℕ→ℕ) {a d D m : ℕ} (limit : ∀ i, i < 2^d → f i ≤ m)
    (small : m < B) (fit : (a+2^d)*m < 2^32) (dl : D ≤ 2^32)
    (ok : verifyFunds (packet B f (2^d)) a d D=true) :
    ∀ i, i < 2^d → D ≤ (a+i)*f i := by
  have guardEq : (repeatMask 33 d <<< 32)=packet B (fun _=>2^32) (2^d) := by
    rw [Nat.shiftLeft_eq,mul_comm,constant_packet]
  have combine : (repeatMask 33 d <<< 32)+indexScale (packet B f (2^d)) d d+
      a*packet B f (2^d)=packet B (fun i=>2^32+0+(a+i)*f i) (2^d) := by
    rw [guardEq,index_full f d (fun i h=>(limit i h).trans_lt small),←packet_scale,←packet_add,←packet_add]
    apply packet_ext
    intro i _
    ring
  change (_ == _)=true at ok
  have eq:=beq_iff_eq.mp ok
  have norm : ((packet B (fun i=>2^32+0+(a+i)*f i) (2^d)-packet B (fun _=>D) (2^d)) &&&
      packet B (fun _=>2^32) (2^d))=packet B (fun _=>2^32) (2^d) := by
    rw [←combine,←constant_packet,←guardEq]
    exact eq
  have g:=guards (w:=33) (s:=32) (H:=0) (by decide) (fun _=>D)
    (fun j=>(a+j)*f j) (fun _ _=>by dsimp;omega) (fun v hv=>by
      have b:=Nat.mul_le_mul (Nat.add_le_add_left hv.le a) (limit v hv)
      omega) norm
  intro i hi
  simpa using g i hi

def proposedDebt (v a d D : ℕ) : ℕ :=
  let guard:=(repeatMask 33 d) <<< 32
  let diff:=guard+demands a d D-v
  let positive:=(diff &&& guard) >>> 32
  diff &&& (positive*mask 32)

def tileEstimate (word : ℕ) (c : Clips) (height n D a d : ℕ) : ℕ :=
  let k:=n/a
  let v:=bandC c height a d 1 k
  let debt:=proposedDebt v a d D
  let r:=clean debt d
  if 0 < a ∧ (k*2^13+2^15) < B ∧ (a+2^d)*((k*2^13+2^15)) < 2^32 ∧ D ≤ 2^32 ∧ 2^15*2^d < B then
    if verifyFunds (v+r) a d D then (foldSmall 1 d r) &&& mask 33 else debit word n D a (2^d)
  else debit word n D a (2^d)

def estimate (word : ℕ) (c : Clips) (h n D endAt : ℕ) : ℕ → ℕ → ℕ
  | 0,a => if endAt ≤ a then 0 else shortfall word n D a
  | d+1,a =>
    if endAt ≤ a then 0 else
    if d+1 ≤ 6 ∧ a+2^(d+1) ≤ endAt then
      if a < 400 then debit word n D a (2^(d+1)) else tileEstimate word c h n D a (d+1)
    else estimate word c h n D endAt d a + estimate word c h n D endAt d (a+2^d)

end PP77FiniteStretch
end

section
namespace PP77FiniteStretch
open PP77FiniteWord PP77Finite PP77DensePacket Finset

theorem debit_range (word n D a k : ℕ) :
    debit word n D a k = ∑ i∈range k,shortfall word n D (a+i) := by
  induction k with
  | zero => simp [debit]
  | succ k ih => rw [debit,sum_range_succ,ih,add_comm]

theorem debit_append (word n D a k l : ℕ) :
    debit word n D a (k+l)=debit word n D a k+debit word n D (a+k) l := by
  simp only [debit_range,sum_range_add,Nat.add_assoc]

theorem clean_lt (v i : ℕ) : cleanDigit v i < 2^15 := by
  rw [cleanDigit,and_mask];exact Nat.mod_lt _ (by decide)

theorem clean_total (x d : ℕ) (fit : 2^15*2^d < B) :
    (foldSmall 1 d (clean x d) &&& mask 33)=∑ i∈range (2^d),cleanDigit x i := by
  rw [and_mask,clean_eq]
  have h:=fold_correct 1 d (by decide) (cleanDigit x) (2^15) (fun i _=>(clean_lt _ i).le) fit
  simpa only [one_mul] using h

theorem tile_estimate_sound (x n D a d h : ℕ) (lim : n ≤ 250000) :
    debit (tape x n) n D a (2^d) ≤ tileEstimate (tape x n) (makeClips h (tape x n)) h n D a d := by
  let w:=tape x n
  let k:=n/a
  let V:=band w a d 1 k
  let delta:=proposedDebt V a d D
  let z:=cleanDigit delta
  let p:=fun i=>part (price x n) (a+i) 1 k
  have ev : V=packet B p (2^d) := band_eq _ _ _ _ _ _ (by decide)
  have er : clean delta d=packet B z (2^d) := clean_eq _ _
  change debit w n D a (2^d) ≤ _
  simp only [tileEstimate,bandC_eq]
  change _ ≤ if 0 < a ∧ (k*2^13+2^15) < B ∧ (a+2^d)*((k*2^13+2^15)) < 2^32 ∧ D ≤ 2^32 ∧ 2^15*2^d < B then
    if verifyFunds (V+clean delta d) a d D then _ else _ else _
  split_ifs with bounds good
  · rw [clean_total delta d bounds.2.2.2.2,debit_range]
    have total : V+clean delta d=packet B (fun i=>p i+z i) (2^d) := by rw [ev,er,packet_add]
    rw [total] at good
    have bnd (i : ℕ) (_ : i < 2^d) : p i+z i ≤ (k*2^13+2^15) := by
      have b : p i ≤ k*2^13 :=
        calc
          _ ≤ ∑ _j∈range k,2^13 := sum_le_sum fun j _=>(price_lt _ _ _).le
          _ = _ := by simp
      have c:=clean_lt delta i
      change p i+cleanDigit delta i ≤ _
      omega
    have fs:=funds_sound _ bnd bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 good
    apply sum_le_sum
    intro i hi
    have pos : 0 < a+i := by have g:=bounds.1;omega
    have demandBound:=demand_le pos (fs i (mem_range.mp hi))
    have le:=part_le x n (a+i) 1 k pos (by decide)
    change p i ≤ _ at le
    rw [shortage pos lim]
    change _ ≤ z i
    omega
  · exact le_rfl
  · exact le_rfl

theorem estimate_sound (x n D endAt h d a : ℕ) (lim : n ≤ 250000) :
    debit (tape x n) n D a (min (2^d) (endAt-a)) ≤
      estimate (tape x n) (makeClips h (tape x n)) h n D endAt d a := by
  let W:=tape x n
  let c:=makeClips h W
  change debit W n D a _ ≤ estimate W c h n D endAt d a
  induction d generalizing a with
  | zero =>
    rw [estimate,pow_zero]
    split_ifs with done
    · simp [Nat.sub_eq_zero_of_le done,debit]
    · simp [show min 1 (endAt-a)=1 by omega,debit]
  | succ d ih =>
    rw [estimate]
    split_ifs with done full small
    · simp [Nat.sub_eq_zero_of_le done,debit]
    · have eq : min (2^(d+1)) (endAt-a)=2^(d+1) := min_eq_left (by have v:=full.2;omega)
      rw [eq]
    · have eq : min (2^(d+1)) (endAt-a)=2^(d+1) := min_eq_left (by have v:=full.2;omega)
      rw [eq]
      exact tile_estimate_sound x n D a (d+1) h lim
    · have length : min (2^(d+1)) (endAt-a)=min (2^d) (endAt-a)+min (2^d) (endAt-(a+2^d)) := by
        rw [pow_succ];omega
      by_cases fills : 2^d ≤ endAt-a
      · rw [length,min_eq_left fills,debit_append]
        have first:=ih a
        rw [min_eq_left fills] at first
        exact Nat.add_le_add first (ih (a+2^d))
      · have empty : min (2^d) (endAt-(a+2^d))=0 := by omega
        rw [length,empty,add_zero]
        exact (ih a).trans (Nat.le_add_right _ _)
end PP77FiniteStretch
end

section
namespace PP77FiniteStretch
open PP77FiniteWord

def tileC (c : Clips) (h n D a d : ℕ) : Bool :=
  decide (0 < a ∧ n/a ≤ 256 ∧ (a+2^d)*((n/a)*2^13) < 2^32 ∧ D ≤ 2^32) &&
    verifyFunds (bandC c h a d 1 (n/a)) a d D

theorem tileC_eq (x h n D a d : ℕ) : tileC (makeClips h x) h n D a d=tile x n D a d := by
  simp only [tileC,tile,bandC_eq,verifyFunds,paid]

def highC (c : Clips) (h n D : ℕ) : ℕ → ℕ → Bool
  | 0,a => if n < a then true else tileC c h n D a 0
  | d+1,a =>
    if n < a then true else if d+1 ≤ 10 ∧ a+2^(d+1) ≤ n+1 then tileC c h n D a (d+1)
    else highC c h n D d a && highC c h n D d (a+2^d)

theorem highC_eq (x h n D d a : ℕ) : highC (makeClips h x) h n D d a=highCheck x n D d a := by
  induction d generalizing a with
  | zero => simp only [highC,highCheck,tileC_eq]
  | succ d ih => simp only [highC,highCheck,tileC_eq,ih]

def vectorJudge (x n hi P cost unknown mx mid : ℕ) : Bool :=
  let w:=tape x n
  let D:=2048*(n+1)
  let p:=pivot n
  let endAt:=cut n+1
  let h:=height n
  let cache:=makeClips h w
  let R:=readPrice (makeShelf h x) n
  decide (n ≤ hi ∧ P*(hi-n) ≤ n ∧ n ≤ 250000 ∧ p*p ≤ n ∧ 1 ≤ p ∧ p ≤ cut n ∧ cut n ≤ n ∧
    cost+(mx+mid)+unknown*2048 ≤ D) &&
  (decide (costOf w n ≤ cost) && mapFast R n P (hi-n) &&
    decide (unassigned n P (hi-n) ≤ unknown) &&
    maxCheck w n D mx 2 (p-1) &&
    decide (estimate w cache h n D endAt (endAt.log2+1) (p+1) ≤ mid) &&
    highC cache h n D (n.log2+1) endAt)

theorem vector_verified {x n hi P cost unknown mx mid : ℕ}
    (ok : vectorJudge x n hi P cost unknown mx mid=true) : Segment n hi := by
  simp only [vectorJudge,Bool.and_eq_true,decide_eq_true_eq,mapFast_eq,highC_eq] at ok
  obtain ⟨base,⟨⟨⟨⟨⟨costOK,mapped⟩,counted⟩,maxOK⟩,midOK⟩,highOK⟩⟩:=ok
  let endAt:=cut n+1
  have p:=base.2.2.2.2.2.1
  have lim:=base.2.2.1
  have h:=estimate_sound x n (2048*(n+1)) endAt (height n) (endAt.log2+1) (pivot n+1) lim
  have cap : endAt < 2^(endAt.log2+1) := Nat.lt_log2_self
  have eq : min (2^(endAt.log2+1)) (endAt-(pivot n+1))=cut n-pivot n := by dsimp [endAt] at *;omega
  rw [eq] at h
  apply verified (x:=x) (P:=P) (cost:=cost) (unknown:=unknown) (mx:=mx) (mid:=mid)
  simp only [judge,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨base,⟨⟨⟨⟨⟨costOK,mapped⟩,counted⟩,maxOK⟩,h.trans midOK⟩,highOK⟩⟩
end PP77FiniteStretch
end

section
/- Independent checks for the largest intervals keep each numerical proof small. -/
namespace PP77FiniteStretch
open PP77FiniteWord

def headline (x n hi P cost unknown mx mid : ℕ) : Bool :=
  let D:=2048*(n+1)
  let w:=tape x n
  let p:=pivot n
  let R:=readPrice (makeShelf (height n) x) n
  decide (n ≤ hi ∧ P*(hi-n) ≤ n ∧ n ≤ 250000 ∧ p*p ≤ n ∧ 1 ≤ p ∧ p ≤ cut n ∧ cut n ≤ n ∧
    cost+(mx+mid)+unknown*2048 ≤ D) &&
    (decide (costOf w n ≤ cost) && mapFast R n P (hi-n) &&
    decide (unassigned n P (hi-n) ≤ unknown) && maxCheck w n D mx 2 (p-1))

def debtBlock (x n a len bound : ℕ) : Bool :=
  let w:=tape x n
  let D:=2048*(n+1)
  let h:=height n
  decide (estimate w (makeClips h w) h n D (a+len) (len.log2+1) a ≤ bound)

theorem block_debit {x n a len bound : ℕ} (lim : n ≤ 250000) (ok : debtBlock x n a len bound=true) :
    debit (tape x n) n (2048*(n+1)) a len ≤ bound := by
  have ex:=estimate_sound x n (2048*(n+1)) (a+len) (height n) (len.log2+1) a lim
  have sz : len < 2^(len.log2+1) := Nat.lt_log2_self
  have val:=of_decide_eq_true ok
  rw [show a+len-a=len by omega,min_eq_right sz.le] at ex
  exact ex.trans val

theorem debit_join {word n D a k l low high : ℕ}
    (left : debit word n D a k ≤ low) (right : debit word n D (a+k) l ≤ high) :
    debit word n D a (k+l) ≤ low+high := by
  rw [debit_append]
  exact Nat.add_le_add left right

def fullHigh (x n : ℕ) : Bool :=
  highC (makeClips (height n) (tape x n)) (height n) n (2048*(n+1)) (n.log2+1) (cut n+1)

theorem assemble_interval {x n hi P cost unknown mx mid : ℕ}
    (base : headline x n hi P cost unknown mx mid=true)
    (debt : debit (tape x n) n (2048*(n+1)) (pivot n+1) (cut n-pivot n) ≤ mid)
    (high : fullHigh x n=true) : Segment n hi := by
  simp only [headline,Bool.and_eq_true,decide_eq_true_eq,mapFast_eq] at base
  simp only [fullHigh,highC_eq] at high
  apply verified (x:=x) (P:=P) (cost:=cost) (unknown:=unknown) (mx:=mx) (mid:=mid)
  simp only [judge,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨base.1,⟨⟨base.2,debt⟩,high⟩⟩
end PP77FiniteStretch

end

namespace PP77FiniteStretch
open PP77FiniteWord
def projectionSummary (x n hi P cost unknown : ℕ) : Bool :=
  decide (costOf (tape x n) n ≤ cost) &&
  mapFast (readPrice (makeShelf (height n) x) n) n P (hi-n) &&
  decide (unassigned n P (hi-n) ≤ unknown)

theorem make_headline {x n hi P cost unknown mx mid : ℕ}
    (h : n ≤ hi ∧ P*(hi-n) ≤ n ∧ n ≤ 250000 ∧ pivot n*pivot n ≤ n ∧
      1 ≤ pivot n ∧ pivot n ≤ cut n ∧ cut n ≤ n ∧
      cost+(mx+mid)+unknown*2048 ≤ 2048*(n+1))
    (p : projectionSummary x n hi P cost unknown=true)
    (s : maxCheck (tape x n) n (2048*(n+1)) mx 2 (pivot n-1)=true) :
    headline x n hi P cost unknown mx mid=true := by
  simp only [headline,Bool.and_eq_true,decide_eq_true_eq,projectionSummary] at *
  exact ⟨h, p, s⟩
end PP77FiniteStretch

namespace PP77FiniteStretch
open PP77FiniteWord

theorem checkedHeadline {x n hi P cost unknown mx mid D k : ℕ}
    (dEq : 2048*(n+1)=D) (kEq : pivot n-1=k)
    (base : n ≤ hi ∧ P*(hi-n) ≤ n ∧ n ≤ 250000 ∧ pivot n*pivot n ≤ n ∧
      1 ≤ pivot n ∧ pivot n ≤ cut n ∧ cut n ≤ n ∧
      cost+(mx+mid)+unknown*2048 ≤ 2048*(n+1))
    (proj : projectionSummary x n hi P cost unknown=true)
    (small : maxCheck (tape x n) n D mx 2 k=true) :
    headline x n hi P cost unknown mx mid=true := by
  apply @make_headline x n hi P cost unknown mx mid base proj
  rw [dEq,kEq]
  exact small

structure Block (word n D a len bound : ℕ) : Prop where
  ok : debit word n D a len ≤ bound

theorem buildBlock {x n a len bound : ℕ} (lim : n≤250000) (paid : debtBlock x n a len bound=true) :
    Block (tape x n) n (2048*(n+1)) a len bound :=
  ⟨@block_debit x n a len bound lim paid⟩

theorem appendBlock {w n D a k l v t : ℕ} (left : Block w n D a k v) (right : Block w n D (a+k) l t) :
    Block w n D a (k+l) (v+t) :=
  ⟨@debit_join w n D a k l v t left.ok right.ok⟩

theorem finishBlocks {x n hi P cost unknown mx mid : ℕ}
    (base : headline x n hi P cost unknown mx mid=true)
    (debt : Block (tape x n) n (2048*(n+1)) (pivot n+1) (cut n-pivot n) mid)
    (high : fullHigh x n=true) : Segment n hi :=
  @assemble_interval x n hi P cost unknown mx mid base debt.ok high

end PP77FiniteStretch

namespace PP77FiniteResult

open PP77FiniteWord PP77FiniteStretch

structure Checked (p : Prop) : Type where
  result : p

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg12 : Segment 12 13 := verified (x:=certificate 12 13 7) (P:=7) (cost:=23974) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg14 : Segment 14 16 := verified (x:=certificate 14 16 7) (P:=7) (cost:=29770) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg17 : Segment 17 18 := verified (x:=certificate 17 18 7) (P:=7) (cost:=35845) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg19 : Segment 19 21 := verified (x:=certificate 19 21 7) (P:=7) (cost:=40277) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg22 : Segment 22 25 := verified (x:=certificate 22 25 7) (P:=7) (cost:=44872) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg26 : Segment 26 29 := verified (x:=certificate 26 29 7) (P:=7) (cost:=52129) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg30 : Segment 30 34 := verified (x:=certificate 30 34 7) (P:=7) (cost:=60815) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg35 : Segment 35 40 := verified (x:=certificate 35 40 7) (P:=7) (cost:=71189) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg41 : Segment 41 42 := verified (x:=certificate 41 42 7) (P:=7) (cost:=84130) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg43 : Segment 43 46 := verified (x:=certificate 43 46 7) (P:=7) (cost:=89179) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg47 : Segment 47 52 := verified (x:=certificate 47 52 7) (P:=7) (cost:=98155) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg53 : Segment 53 58 := verified (x:=certificate 53 58 7) (P:=7) (cost:=109445) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg59 : Segment 59 66 := verified (x:=certificate 59 66 7) (P:=7) (cost:=120347) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg67 : Segment 67 74 := verified (x:=certificate 67 74 7) (P:=7) (cost:=135158) (unknown:=2) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg75 : Segment 75 80 := verified (x:=certificate 75 80 7) (P:=7) (cost:=153235) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg81 : Segment 81 88 := verified (x:=certificate 81 88 7) (P:=7) (cost:=163997) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg89 : Segment 89 96 := verified (x:=certificate 89 96 7) (P:=7) (cost:=182581) (unknown:=0) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg97 : Segment 97 106 := verified (x:=certificate 97 106 7) (P:=7) (cost:=195565) (unknown:=2) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg107 : Segment 107 116 := verified (x:=certificate 107 116 7) (P:=7) (cost:=216692) (unknown:=2) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg117 : Segment 117 126 := verified (x:=certificate 117 126 7) (P:=7) (cost:=238817) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg127 : Segment 127 138 := verified (x:=certificate 127 138 7) (P:=7) (cost:=257452) (unknown:=2) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg139 : Segment 139 149 := verified (x:=certificate 139 149 13) (P:=13) (cost:=283115) (unknown:=1) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg150 : Segment 150 164 := verified (x:=certificate 150 164 7) (P:=7) (cost:=302053) (unknown:=3) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg165 : Segment 165 180 := verified (x:=certificate 165 180 7) (P:=7) (cost:=330721) (unknown:=4) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg181 : Segment 181 192 := verified (x:=certificate 181 192 7) (P:=7) (cost:=368367) (unknown:=2) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg193 : Segment 193 210 := verified (x:=certificate 193 210 7) (P:=7) (cost:=389535) (unknown:=3) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg211 : Segment 211 227 := verified (x:=certificate 211 227 13) (P:=13) (cost:=426596) (unknown:=2) (mx:=1858) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg228 : Segment 228 246 := verified (x:=certificate 228 246 7) (P:=7) (cost:=459766) (unknown:=4) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg247 : Segment 247 270 := verified (x:=certificate 247 270 7) (P:=7) (cost:=497600) (unknown:=5) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg271 : Segment 271 292 := verified (x:=certificate 271 292 7) (P:=7) (cost:=548756) (unknown:=4) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg293 : Segment 293 315 := verified (x:=certificate 293 315 13) (P:=13) (cost:=595410) (unknown:=3) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg316 : Segment 316 340 := verified (x:=certificate 316 340 7) (P:=7) (cost:=637898) (unknown:=5) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg341 : Segment 341 374 := verified (x:=certificate 341 374 7) (P:=7) (cost:=684984) (unknown:=7) (mx:=176) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg375 : Segment 375 400 := verified (x:=certificate 375 400 13) (P:=13) (cost:=757953) (unknown:=5) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg401 : Segment 401 431 := verified (x:=certificate 401 431 13) (P:=13) (cost:=811263) (unknown:=4) (mx:=2934) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg432 : Segment 432 462 := verified (x:=certificate 432 462 7) (P:=7) (cost:=869199) (unknown:=8) (mx:=1137) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg463 : Segment 463 498 := verified (x:=certificate 463 498 7) (P:=7) (cost:=935227) (unknown:=7) (mx:=262) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg499 : Segment 499 546 := verified (x:=certificate 499 546 7) (P:=7) (cost:=1005197) (unknown:=9) (mx:=145) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg547 : Segment 547 589 := verified (x:=certificate 547 589 13) (P:=13) (cost:=1101230) (unknown:=8) (mx:=2581) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg590 : Segment 590 640 := verified (x:=certificate 590 640 7) (P:=7) (cost:=1189113) (unknown:=10) (mx:=0) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg641 : Segment 641 690 := verified (x:=certificate 641 690 13) (P:=13) (cost:=1291403) (unknown:=9) (mx:=4529) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg691 : Segment 691 738 := verified (x:=certificate 691 738 13) (P:=13) (cost:=1396781) (unknown:=9) (mx:=1205) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg739 : Segment 739 796 := verified (x:=certificate 739 796 7) (P:=7) (cost:=1489814) (unknown:=11) (mx:=1985) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg797 : Segment 797 852 := verified (x:=certificate 797 852 13) (P:=13) (cost:=1609704) (unknown:=11) (mx:=1783) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg853 : Segment 853 918 := verified (x:=certificate 853 918 13) (P:=13) (cost:=1718888) (unknown:=12) (mx:=1443) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg919 : Segment 919 989 := verified (x:=certificate 919 989 13) (P:=13) (cost:=1853301) (unknown:=12) (mx:=1657) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg990 : Segment 990 1062 := verified (x:=certificate 990 1062 7) (P:=7) (cost:=1995719) (unknown:=16) (mx:=925) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1063 : Segment 1063 1128 := verified (x:=certificate 1063 1128 13) (P:=13) (cost:=2147407) (unknown:=12) (mx:=6577) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1129 : Segment 1129 1211 := verified (x:=certificate 1129 1211 13) (P:=13) (cost:=2281722) (unknown:=13) (mx:=5119) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1212 : Segment 1212 1300 := verified (x:=certificate 1212 1300 13) (P:=13) (cost:=2441414) (unknown:=19) (mx:=3108) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1301 : Segment 1301 1397 := verified (x:=certificate 1301 1397 13) (P:=13) (cost:=2630565) (unknown:=16) (mx:=1474) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1398 : Segment 1398 1506 := verified (x:=certificate 1398 1506 7) (P:=7) (cost:=2809647) (unknown:=25) (mx:=2886) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1507 : Segment 1507 1607 := verified (x:=certificate 1507 1607 7) (P:=7) (cost:=3039274) (unknown:=22) (mx:=3865) (mid:=0) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1608 : Segment 1608 1719 := verified (x:=certificate 1608 1719 13) (P:=13) (cost:=3242574) (unknown:=22) (mx:=2664) (mid:=4432) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1720 : Segment 1720 1846 := verified (x:=certificate 1720 1846 13) (P:=13) (cost:=3466765) (unknown:=23) (mx:=6506) (mid:=3794) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1847 : Segment 1847 1989 := verified (x:=certificate 1847 1989 13) (P:=13) (cost:=3717765) (unknown:=27) (mx:=4594) (mid:=5182) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg1990 : Segment 1990 2136 := verified (x:=certificate 1990 2136 13) (P:=13) (cost:=4008385) (unknown:=28) (mx:=3721) (mid:=7291) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg2137 : Segment 2137 2285 := verified (x:=certificate 2137 2285 13) (P:=13) (cost:=4307238) (unknown:=28) (mx:=6051) (mid:=5946) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg2286 : Segment 2286 2457 := verified (x:=certificate 2286 2457 13) (P:=13) (cost:=4600644) (unknown:=33) (mx:=6617) (mid:=5284) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg2458 : Segment 2458 2639 := verified (x:=certificate 2458 2639 13) (P:=13) (cost:=4950856) (unknown:=34) (mx:=6045) (mid:=7856) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg2640 : Segment 2640 2830 := verified (x:=certificate 2640 2830 13) (P:=13) (cost:=5313944) (unknown:=37) (mx:=4709) (mid:=12840) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg2831 : Segment 2831 3021 := verified (x:=certificate 2831 3021 13) (P:=13) (cost:=5704594) (unknown:=37) (mx:=8139) (mid:=9696) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg3022 : Segment 3022 3236 := verified (x:=certificate 3022 3236 13) (P:=13) (cost:=6087473) (unknown:=40) (mx:=4837) (mid:=15577) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg3237 : Segment 3237 3466 := verified (x:=certificate 3237 3466 13) (P:=13) (cost:=6514905) (unknown:=45) (mx:=5714) (mid:=16476) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg3467 : Segment 3467 3712 := verified (x:=certificate 3467 3712 13) (P:=13) (cost:=6981422) (unknown:=45) (mx:=6936) (mid:=21372) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg3713 : Segment 3713 3948 := verified (x:=certificate 3713 3948 13) (P:=13) (cost:=7483475) (unknown:=46) (mx:=7479) (mid:=20840) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg3949 : Segment 3949 4197 := verified (x:=certificate 3949 4197 13) (P:=13) (cost:=7957446) (unknown:=47) (mx:=9100) (mid:=25352) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg4198 : Segment 4198 4461 := verified (x:=certificate 4198 4461 13) (P:=13) (cost:=8457981) (unknown:=52) (mx:=7161) (mid:=26826) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg4462 : Segment 4462 4756 := verified (x:=certificate 4462 4756 13) (P:=13) (cost:=8985987) (unknown:=56) (mx:=7966) (mid:=29930) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg4757 : Segment 4757 5073 := verified (x:=certificate 4757 5073 13) (P:=13) (cost:=9579474) (unknown:=59) (mx:=9681) (mid:=33830) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg5074 : Segment 5074 5396 := verified (x:=certificate 5074 5396 13) (P:=13) (cost:=10222893) (unknown:=62) (mx:=8187) (mid:=33731) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg5397 : Segment 5397 5766 := verified (x:=certificate 5397 5766 13) (P:=13) (cost:=10863905) (unknown:=69) (mx:=7443) (mid:=39469) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg5767 : Segment 5767 6124 := verified (x:=certificate 5767 6124 13) (P:=13) (cost:=11613924) (unknown:=71) (mx:=8112) (mid:=42419) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg6125 : Segment 6125 6526 := verified (x:=certificate 6125 6526 13) (P:=13) (cost:=12332223) (unknown:=75) (mx:=7484) (mid:=52098) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg6527 : Segment 6527 6959 := verified (x:=certificate 6527 6959 13) (P:=13) (cost:=13140069) (unknown:=83) (mx:=8145) (mid:=51006) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg6960 : Segment 6960 7407 := verified (x:=certificate 6960 7407 13) (P:=13) (cost:=14013008) (unknown:=85) (mx:=8801) (mid:=59106) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg7408 : Segment 7408 7880 := verified (x:=certificate 7408 7880 13) (P:=13) (cost:=14910391) (unknown:=93) (mx:=8030) (mid:=62700) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg7881 : Segment 7881 8365 := verified (x:=certificate 7881 8365 13) (P:=13) (cost:=15863085) (unknown:=92) (mx:=10957) (mid:=77542) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg8366 : Segment 8366 8879 := verified (x:=certificate 8366 8879 13) (P:=13) (cost:=16843048) (unknown:=99) (mx:=12464) (mid:=75375) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg8880 : Segment 8880 9421 := verified (x:=certificate 8880 9421 13) (P:=13) (cost:=17868933) (unknown:=105) (mx:=9471) (mid:=94543) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg9422 : Segment 9422 10008 := verified (x:=certificate 9422 10008 13) (P:=13) (cost:=18971086) (unknown:=110) (mx:=12120) (mid:=87277) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg10009 : Segment 10009 10585 := vector_verified (x:=certificate 10009 10585 13) (P:=13) (cost:=20143887) (unknown:=112) (mx:=14115) (mid:=107592) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg10586 : Segment 10586 11205 := vector_verified (x:=certificate 10586 11205 13) (P:=13) (cost:=21312406) (unknown:=119) (mx:=12404) (mid:=112256) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg11206 : Segment 11206 11878 := vector_verified (x:=certificate 11206 11878 13) (P:=13) (cost:=22561479) (unknown:=127) (mx:=11677) (mid:=117398) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg11879 : Segment 11879 12610 := vector_verified (x:=certificate 11879 12610 13) (P:=13) (cost:=23896101) (unknown:=141) (mx:=14263) (mid:=125179) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg12611 : Segment 12611 13338 := vector_verified (x:=certificate 12611 13338 13) (P:=13) (cost:=25385333) (unknown:=140) (mx:=13772) (mid:=143165) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg13339 : Segment 13339 14119 := vector_verified (x:=certificate 13339 14119 13) (P:=13) (cost:=26846144) (unknown:=147) (mx:=19574) (mid:=149345) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg14120 : Segment 14120 14946 := vector_verified (x:=certificate 14120 14946 13) (P:=13) (cost:=28415436) (unknown:=160) (mx:=16006) (mid:=157313) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg14947 : Segment 14947 15798 := vector_verified (x:=certificate 14947 15798 13) (P:=13) (cost:=30081067) (unknown:=164) (mx:=17208) (mid:=167261) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg15799 : Segment 15799 16684 := vector_verified (x:=certificate 15799 16684 13) (P:=13) (cost:=31797881) (unknown:=166) (mx:=18019) (mid:=194894) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg16685 : Segment 16685 17619 := vector_verified (x:=certificate 16685 17619 13) (P:=13) (cost:=33581433) (unknown:=181) (mx:=16124) (mid:=203989) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg17620 : Segment 17620 18606 := vector_verified (x:=certificate 17620 18606 13) (P:=13) (cost:=35467376) (unknown:=188) (mx:=17732) (mid:=215723) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg18607 : Segment 18607 19633 := vector_verified (x:=certificate 18607 19633 13) (P:=13) (cost:=37444838) (unknown:=197) (mx:=19557) (mid:=237188) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg19634 : Segment 19634 20733 := vector_verified (x:=certificate 19634 20733 13) (P:=13) (cost:=39501829) (unknown:=211) (mx:=21302) (mid:=255319) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg20734 : Segment 20734 21859 := vector_verified (x:=certificate 20734 21859 13) (P:=13) (cost:=41724882) (unknown:=216) (mx:=24339) (mid:=259867) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg21860 : Segment 21860 23025 := vector_verified (x:=certificate 21860 23025 13) (P:=13) (cost:=43990496) (unknown:=221) (mx:=27217) (mid:=286050) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg23026 : Segment 23026 24254 := vector_verified (x:=certificate 23026 24254 13) (P:=13) (cost:=46336124) (unknown:=239) (mx:=24548) (mid:=295752) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg24255 : Segment 24255 25527 := vector_verified (x:=certificate 24255 25527 13) (P:=13) (cost:=48812898) (unknown:=243) (mx:=23069) (mid:=330046) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg25528 : Segment 25528 26867 := vector_verified (x:=certificate 25528 26867 13) (P:=13) (cost:=51365515) (unknown:=259) (mx:=22179) (mid:=349476) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg26868 : Segment 26868 28277 := vector_verified (x:=certificate 26868 28277 13) (P:=13) (cost:=54075180) (unknown:=268) (mx:=32167) (mid:=358094) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg28278 : Segment 28278 29786 := vector_verified (x:=certificate 28278 29786 13) (P:=13) (cost:=56892702) (unknown:=289) (mx:=27527) (mid:=392608) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg29787 : Segment 29787 31350 := vector_verified (x:=certificate 29787 31350 13) (P:=13) (cost:=59932842) (unknown:=301) (mx:=32187) (mid:=411325) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg31351 : Segment 31351 32968 := vector_verified (x:=certificate 31351 32968 13) (P:=13) (cost:=63086529) (unknown:=310) (mx:=29798) (mid:=453810) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg32969 : Segment 32969 34699 := vector_verified (x:=certificate 32969 34699 13) (P:=13) (cost:=66342315) (unknown:=332) (mx:=28130) (mid:=462517) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg34700 : Segment 34700 36488 := vector_verified (x:=certificate 34700 36488 13) (P:=13) (cost:=69815477) (unknown:=342) (mx:=34795) (mid:=502616) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg36489 : Segment 36489 38370 := vector_verified (x:=certificate 36489 38370 13) (P:=13) (cost:=73427837) (unknown:=361) (mx:=33465) (mid:=510728) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg38371 : Segment 38371 40349 := vector_verified (x:=certificate 38371 40349 13) (P:=13) (cost:=77189751) (unknown:=380) (mx:=35644) (mid:=568461) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg40350 : Segment 40350 42431 := vector_verified (x:=certificate 40350 42431 13) (P:=13) (cost:=81191463) (unknown:=396) (mx:=37319) (mid:=573460) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg42432 : Segment 42432 44581 := vector_verified (x:=certificate 42432 44581 13) (P:=13) (cost:=85380316) (unknown:=414) (mx:=36420) (mid:=630439) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg44582 : Segment 44582 46796 := vector_verified (x:=certificate 44582 46796 13) (P:=13) (cost:=89705615) (unknown:=424) (mx:=43081) (mid:=680883) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg46797 : Segment 46797 49167 := vector_verified (x:=certificate 46797 49167 13) (P:=13) (cost:=94153251) (unknown:=454) (mx:=48115) (mid:=705029) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg49168 : Segment 49168 51660 := vector_verified (x:=certificate 49168 51660 13) (P:=13) (cost:=98923096) (unknown:=479) (mx:=42488) (mid:=750431) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg51661 : Segment 51661 54184 := vector_verified (x:=certificate 51661 54184 13) (P:=13) (cost:=103936347) (unknown:=485) (mx:=57611) (mid:=807440) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg54185 : Segment 54185 56930 := vector_verified (x:=certificate 54185 56930 13) (P:=13) (cost:=109018979) (unknown:=527) (mx:=50409) (mid:=820324) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg56931 : Segment 56931 59713 := vector_verified (x:=certificate 56931 59713 13) (P:=13) (cost:=114545689) (unknown:=534) (mx:=53609) (mid:=893337) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg59714 : Segment 59714 62566 := vector_verified (x:=certificate 59714 62566 13) (P:=13) (cost:=120143023) (unknown:=546) (mx:=56144) (mid:=960932) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg62567 : Segment 62567 65556 := vector_verified (x:=certificate 62567 65556 13) (P:=13) (cost:=125880747) (unknown:=571) (mx:=56964) (mid:=1003137) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg65557 : Segment 65557 68688 := vector_verified (x:=certificate 65557 68688 13) (P:=13) (cost:=131899693) (unknown:=601) (mx:=59911) (mid:=1058251) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg68689 : Segment 68689 71971 := vector_verified (x:=certificate 68689 71971 13) (P:=13) (cost:=138194084) (unknown:=629) (mx:=70344) (mid:=1107257) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg71972 : Segment 71972 75343 := vector_verified (x:=certificate 71972 75343 13) (P:=13) (cost:=144789451) (unknown:=647) (mx:=70020) (mid:=1188287) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg75344 : Segment 75344 78944 := vector_verified (x:=certificate 75344 78944 13) (P:=13) (cost:=151582657) (unknown:=691) (mx:=71784) (mid:=1223585) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg78945 : Segment 78945 82643 := vector_verified (x:=certificate 78945 82643 13) (P:=13) (cost:=158817135) (unknown:=710) (mx:=77665) (mid:=1316328) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg82644 : Segment 82644 86516 := vector_verified (x:=certificate 82644 86516 13) (P:=13) (cost:=166265432) (unknown:=742) (mx:=74977) (mid:=1383046) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg86517 : Segment 86517 90488 := vector_verified (x:=certificate 86517 90488 13) (P:=13) (cost:=174052564) (unknown:=762) (mx:=86345) (mid:=1463504) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg90489 : Segment 90489 94728 := vector_verified (x:=certificate 90489 94728 13) (P:=13) (cost:=182054847) (unknown:=813) (mx:=88381) (mid:=1504099) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg94729 : Segment 94729 99077 := vector_verified (x:=certificate 94729 99077 13) (P:=13) (cost:=190574597) (unknown:=832) (mx:=87354) (mid:=1607407) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg99078 : Segment 99078 103626 := vector_verified (x:=certificate 99078 103626 13) (P:=13) (cost:=199314023) (unknown:=871) (mx:=94914) (mid:=1708149) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem seg103627 : Segment 103627 108265 := vector_verified (x:=certificate 103627 108265 13) (P:=13) (cost:=208479207) (unknown:=892) (mx:=100638) (mid:=1778950) (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join108266 (x : ℕ) (base : headline x 108266 113134 13 217798500 932 100281 1903233=true)
    (e0 : Block (tape x 108266) 108266 221730816 330 1344 1311340)
    (e1 : Block (tape x 108266) 108266 221730816 1674 1253 591893)
    (high : fullHigh x 108266=true) : Segment 108266 113134 := by
  apply @finishBlocks x 108266 113134 13 217798500 932 100281 1903233 base _ high
  simp only [show pivot 108266+1=330 by decide +kernel,show cut 108266-pivot 108266=2597 by decide +kernel,show 2048*(108266+1)=221730816 by decide]
  exact (@appendBlock (tape x 108266) 108266 221730816 330 1344 1253 1311340 591893 e0 e1)

def prices108266 : ℕ := certificate 108266 113134 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost108266 : Checked (costOf (tape prices108266 108266) 108266 ≤ 217798500) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map108266 : Checked (mapFast (readPrice (makeShelf (height 108266) prices108266) 108266) 108266 13 (113134-108266)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count108266 : Checked (unassigned 108266 13 (113134-108266) ≤ 932) := ⟨by decide +kernel⟩

theorem projection108266 : projectionSummary prices108266 108266 113134 13 217798500 932=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost108266.result,map108266.result⟩,count108266.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small108266 : Checked (maxCheck (tape prices108266 108266) 108266 221730816 100281 2 328=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary108266 : headline prices108266 108266 113134 13 217798500 932 100281 1903233=true := @checkedHeadline prices108266 108266 113134 13 217798500 932 100281 1903233 221730816 328 (by decide) (by decide +kernel) (by decide +kernel) projection108266 small108266.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill108266_0 : Checked (debtBlock prices108266 108266 330 1344 1311340=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit108266_0 : Block (tape prices108266 108266) 108266 221730816 330 1344 1311340 := @buildBlock prices108266 108266 330 1344 1311340 (by decide) bill108266_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill108266_1 : Checked (debtBlock prices108266 108266 1674 1253 591893=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit108266_1 : Block (tape prices108266 108266) 108266 221730816 1674 1253 591893 := @buildBlock prices108266 108266 1674 1253 591893 (by decide) bill108266_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper108266 : Checked (fullHigh prices108266 108266=true) := ⟨by decide +kernel⟩

theorem seg108266 : Segment 108266 113134 := join108266 prices108266 summary108266 deficit108266_0 deficit108266_1 upper108266.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join113135 (x : ℕ) (base : headline x 113135 118088 13 227594316 951 110523 1993943=true)
    (e0 : Block (tape x 113135) 113135 231702528 337 1344 1310074)
    (e1 : Block (tape x 113135) 113135 231702528 1681 1377 683869)
    (high : fullHigh x 113135=true) : Segment 113135 118088 := by
  apply @finishBlocks x 113135 118088 13 227594316 951 110523 1993943 base _ high
  simp only [show pivot 113135+1=337 by decide +kernel,show cut 113135-pivot 113135=2721 by decide +kernel,show 2048*(113135+1)=231702528 by decide]
  exact (@appendBlock (tape x 113135) 113135 231702528 337 1344 1377 1310074 683869 e0 e1)

def prices113135 : ℕ := certificate 113135 118088 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost113135 : Checked (costOf (tape prices113135 113135) 113135 ≤ 227594316) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map113135 : Checked (mapFast (readPrice (makeShelf (height 113135) prices113135) 113135) 113135 13 (118088-113135)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count113135 : Checked (unassigned 113135 13 (118088-113135) ≤ 951) := ⟨by decide +kernel⟩

theorem projection113135 : projectionSummary prices113135 113135 118088 13 227594316 951=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost113135.result,map113135.result⟩,count113135.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small113135 : Checked (maxCheck (tape prices113135 113135) 113135 231702528 110523 2 335=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary113135 : headline prices113135 113135 118088 13 227594316 951 110523 1993943=true := @checkedHeadline prices113135 113135 118088 13 227594316 951 110523 1993943 231702528 335 (by decide) (by decide +kernel) (by decide +kernel) projection113135 small113135.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill113135_0 : Checked (debtBlock prices113135 113135 337 1344 1310074=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit113135_0 : Block (tape prices113135 113135) 113135 231702528 337 1344 1310074 := @buildBlock prices113135 113135 337 1344 1310074 (by decide) bill113135_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill113135_1 : Checked (debtBlock prices113135 113135 1681 1377 683869=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit113135_1 : Block (tape prices113135 113135) 113135 231702528 1681 1377 683869 := @buildBlock prices113135 113135 1681 1377 683869 (by decide) bill113135_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper113135 : Checked (fullHigh prices113135 113135=true) := ⟨by decide +kernel⟩

theorem seg113135 : Segment 113135 118088 := join113135 prices113135 summary113135 deficit113135_0 deficit113135_1 upper113135.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join118089 (x : ℕ) (base : headline x 118089 123287 13 237556707 997 116037 2103877=true)
    (e0 : Block (tape x 118089) 118089 241848320 344 1440 1420270)
    (e1 : Block (tape x 118089) 118089 241848320 1784 1408 683607)
    (high : fullHigh x 118089=true) : Segment 118089 123287 := by
  apply @finishBlocks x 118089 123287 13 237556707 997 116037 2103877 base _ high
  simp only [show pivot 118089+1=344 by decide +kernel,show cut 118089-pivot 118089=2848 by decide +kernel,show 2048*(118089+1)=241848320 by decide]
  exact (@appendBlock (tape x 118089) 118089 241848320 344 1440 1408 1420270 683607 e0 e1)

def prices118089 : ℕ := certificate 118089 123287 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost118089 : Checked (costOf (tape prices118089 118089) 118089 ≤ 237556707) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map118089 : Checked (mapFast (readPrice (makeShelf (height 118089) prices118089) 118089) 118089 13 (123287-118089)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count118089 : Checked (unassigned 118089 13 (123287-118089) ≤ 997) := ⟨by decide +kernel⟩

theorem projection118089 : projectionSummary prices118089 118089 123287 13 237556707 997=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost118089.result,map118089.result⟩,count118089.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small118089 : Checked (maxCheck (tape prices118089 118089) 118089 241848320 116037 2 342=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary118089 : headline prices118089 118089 123287 13 237556707 997 116037 2103877=true := @checkedHeadline prices118089 118089 123287 13 237556707 997 116037 2103877 241848320 342 (by decide) (by decide +kernel) (by decide +kernel) projection118089 small118089.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill118089_0 : Checked (debtBlock prices118089 118089 344 1440 1420270=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit118089_0 : Block (tape prices118089 118089) 118089 241848320 344 1440 1420270 := @buildBlock prices118089 118089 344 1440 1420270 (by decide) bill118089_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill118089_1 : Checked (debtBlock prices118089 118089 1784 1408 683607=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit118089_1 : Block (tape prices118089 118089) 118089 241848320 1784 1408 683607 := @buildBlock prices118089 118089 1784 1408 683607 (by decide) bill118089_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper118089 : Checked (fullHigh prices118089 118089=true) := ⟨by decide +kernel⟩

theorem seg118089 : Segment 118089 123287 := join118089 prices118089 summary118089 deficit118089_0 deficit118089_1 upper118089.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join123288 (x : ℕ) (base : headline x 123288 128716 13 248013566 1041 122764 2211465=true)
    (e0 : Block (tape x 123288) 123288 252495872 352 1536 1512278)
    (e1 : Block (tape x 123288) 123288 252495872 1888 1445 699187)
    (high : fullHigh x 123288=true) : Segment 123288 128716 := by
  apply @finishBlocks x 123288 128716 13 248013566 1041 122764 2211465 base _ high
  simp only [show pivot 123288+1=352 by decide +kernel,show cut 123288-pivot 123288=2981 by decide +kernel,show 2048*(123288+1)=252495872 by decide]
  exact (@appendBlock (tape x 123288) 123288 252495872 352 1536 1445 1512278 699187 e0 e1)

def prices123288 : ℕ := certificate 123288 128716 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost123288 : Checked (costOf (tape prices123288 123288) 123288 ≤ 248013566) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map123288 : Checked (mapFast (readPrice (makeShelf (height 123288) prices123288) 123288) 123288 13 (128716-123288)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count123288 : Checked (unassigned 123288 13 (128716-123288) ≤ 1041) := ⟨by decide +kernel⟩

theorem projection123288 : projectionSummary prices123288 123288 128716 13 248013566 1041=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost123288.result,map123288.result⟩,count123288.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small123288 : Checked (maxCheck (tape prices123288 123288) 123288 252495872 122764 2 350=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary123288 : headline prices123288 123288 128716 13 248013566 1041 122764 2211465=true := @checkedHeadline prices123288 123288 128716 13 248013566 1041 122764 2211465 252495872 350 (by decide) (by decide +kernel) (by decide +kernel) projection123288 small123288.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill123288_0 : Checked (debtBlock prices123288 123288 352 1536 1512278=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit123288_0 : Block (tape prices123288 123288) 123288 252495872 352 1536 1512278 := @buildBlock prices123288 123288 352 1536 1512278 (by decide) bill123288_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill123288_1 : Checked (debtBlock prices123288 123288 1888 1445 699187=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit123288_1 : Block (tape prices123288 123288) 123288 252495872 1888 1445 699187 := @buildBlock prices123288 123288 1888 1445 699187 (by decide) bill123288_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper123288 : Checked (fullHigh prices123288 123288=true) := ⟨by decide +kernel⟩

theorem seg123288 : Segment 123288 128716 := join123288 prices123288 summary123288 deficit123288_0 deficit123288_1 upper123288.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join128717 (x : ℕ) (base : headline x 128717 134384 13 258945160 1086 129116 2314769=true)
    (e0 : Block (tape x 128717) 128717 263614464 359 1536 1522617)
    (e1 : Block (tape x 128717) 128717 263614464 1895 1584 792152)
    (high : fullHigh x 128717=true) : Segment 128717 134384 := by
  apply @finishBlocks x 128717 134384 13 258945160 1086 129116 2314769 base _ high
  simp only [show pivot 128717+1=359 by decide +kernel,show cut 128717-pivot 128717=3120 by decide +kernel,show 2048*(128717+1)=263614464 by decide]
  exact (@appendBlock (tape x 128717) 128717 263614464 359 1536 1584 1522617 792152 e0 e1)

def prices128717 : ℕ := certificate 128717 134384 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost128717 : Checked (costOf (tape prices128717 128717) 128717 ≤ 258945160) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map128717 : Checked (mapFast (readPrice (makeShelf (height 128717) prices128717) 128717) 128717 13 (134384-128717)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count128717 : Checked (unassigned 128717 13 (134384-128717) ≤ 1086) := ⟨by decide +kernel⟩

theorem projection128717 : projectionSummary prices128717 128717 134384 13 258945160 1086=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost128717.result,map128717.result⟩,count128717.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small128717 : Checked (maxCheck (tape prices128717 128717) 128717 263614464 129116 2 357=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary128717 : headline prices128717 128717 134384 13 258945160 1086 129116 2314769=true := @checkedHeadline prices128717 128717 134384 13 258945160 1086 129116 2314769 263614464 357 (by decide) (by decide +kernel) (by decide +kernel) projection128717 small128717.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill128717_0 : Checked (debtBlock prices128717 128717 359 1536 1522617=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit128717_0 : Block (tape prices128717 128717) 128717 263614464 359 1536 1522617 := @buildBlock prices128717 128717 359 1536 1522617 (by decide) bill128717_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill128717_1 : Checked (debtBlock prices128717 128717 1895 1584 792152=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit128717_1 : Block (tape prices128717 128717) 128717 263614464 1895 1584 792152 := @buildBlock prices128717 128717 1895 1584 792152 (by decide) bill128717_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper128717 : Checked (fullHigh prices128717 128717=true) := ⟨by decide +kernel⟩

theorem seg128717 : Segment 128717 134384 := join128717 prices128717 summary128717 deficit128717_0 deficit128717_1 upper128717.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join134385 (x : ℕ) (base : headline x 134385 140137 13 270323369 1105 126192 2438242=true)
    (e0 : Block (tape x 134385) 134385 275222528 367 1632 1622028)
    (e1 : Block (tape x 134385) 134385 275222528 1999 1634 816214)
    (high : fullHigh x 134385=true) : Segment 134385 140137 := by
  apply @finishBlocks x 134385 140137 13 270323369 1105 126192 2438242 base _ high
  simp only [show pivot 134385+1=367 by decide +kernel,show cut 134385-pivot 134385=3266 by decide +kernel,show 2048*(134385+1)=275222528 by decide]
  exact (@appendBlock (tape x 134385) 134385 275222528 367 1632 1634 1622028 816214 e0 e1)

def prices134385 : ℕ := certificate 134385 140137 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost134385 : Checked (costOf (tape prices134385 134385) 134385 ≤ 270323369) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map134385 : Checked (mapFast (readPrice (makeShelf (height 134385) prices134385) 134385) 134385 13 (140137-134385)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count134385 : Checked (unassigned 134385 13 (140137-134385) ≤ 1105) := ⟨by decide +kernel⟩

theorem projection134385 : projectionSummary prices134385 134385 140137 13 270323369 1105=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost134385.result,map134385.result⟩,count134385.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small134385 : Checked (maxCheck (tape prices134385 134385) 134385 275222528 126192 2 365=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary134385 : headline prices134385 134385 140137 13 270323369 1105 126192 2438242=true := @checkedHeadline prices134385 134385 140137 13 270323369 1105 126192 2438242 275222528 365 (by decide) (by decide +kernel) (by decide +kernel) projection134385 small134385.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill134385_0 : Checked (debtBlock prices134385 134385 367 1632 1622028=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit134385_0 : Block (tape prices134385 134385) 134385 275222528 367 1632 1622028 := @buildBlock prices134385 134385 367 1632 1622028 (by decide) bill134385_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill134385_1 : Checked (debtBlock prices134385 134385 1999 1634 816214=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit134385_1 : Block (tape prices134385 134385) 134385 275222528 1999 1634 816214 := @buildBlock prices134385 134385 1999 1634 816214 (by decide) bill134385_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper134385 : Checked (fullHigh prices134385 134385=true) := ⟨by decide +kernel⟩

theorem seg134385 : Segment 134385 140137 := join134385 prices134385 summary134385 deficit134385_0 deficit134385_1 upper134385.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join140138 (x : ℕ) (base : headline x 140138 146136 13 281895446 1149 135608 2557592=true)
    (e0 : Block (tape x 140138) 140138 287004672 375 1728 1718707)
    (e1 : Block (tape x 140138) 140138 287004672 2103 1685 838885)
    (high : fullHigh x 140138=true) : Segment 140138 146136 := by
  apply @finishBlocks x 140138 146136 13 281895446 1149 135608 2557592 base _ high
  simp only [show pivot 140138+1=375 by decide +kernel,show cut 140138-pivot 140138=3413 by decide +kernel,show 2048*(140138+1)=287004672 by decide]
  exact (@appendBlock (tape x 140138) 140138 287004672 375 1728 1685 1718707 838885 e0 e1)

def prices140138 : ℕ := certificate 140138 146136 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost140138 : Checked (costOf (tape prices140138 140138) 140138 ≤ 281895446) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map140138 : Checked (mapFast (readPrice (makeShelf (height 140138) prices140138) 140138) 140138 13 (146136-140138)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count140138 : Checked (unassigned 140138 13 (146136-140138) ≤ 1149) := ⟨by decide +kernel⟩

theorem projection140138 : projectionSummary prices140138 140138 146136 13 281895446 1149=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost140138.result,map140138.result⟩,count140138.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small140138 : Checked (maxCheck (tape prices140138 140138) 140138 287004672 135608 2 373=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary140138 : headline prices140138 140138 146136 13 281895446 1149 135608 2557592=true := @checkedHeadline prices140138 140138 146136 13 281895446 1149 135608 2557592 287004672 373 (by decide) (by decide +kernel) (by decide +kernel) projection140138 small140138.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill140138_0 : Checked (debtBlock prices140138 140138 375 1728 1718707=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit140138_0 : Block (tape prices140138 140138) 140138 287004672 375 1728 1718707 := @buildBlock prices140138 140138 375 1728 1718707 (by decide) bill140138_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill140138_1 : Checked (debtBlock prices140138 140138 2103 1685 838885=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit140138_1 : Block (tape prices140138 140138) 140138 287004672 2103 1685 838885 := @buildBlock prices140138 140138 2103 1685 838885 (by decide) bill140138_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper140138 : Checked (fullHigh prices140138 140138=true) := ⟨by decide +kernel⟩

theorem seg140138 : Segment 140138 146136 := join140138 prices140138 summary140138 deficit140138_0 deficit140138_1 upper140138.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join146137 (x : ℕ) (base : headline x 146137 152394 13 293946728 1200 137365 2709814=true)
    (e0 : Block (tape x 146137) 146137 299290624 383 1824 1846817)
    (e1 : Block (tape x 146137) 146137 299290624 2207 1743 862997)
    (high : fullHigh x 146137=true) : Segment 146137 152394 := by
  apply @finishBlocks x 146137 152394 13 293946728 1200 137365 2709814 base _ high
  simp only [show pivot 146137+1=383 by decide +kernel,show cut 146137-pivot 146137=3567 by decide +kernel,show 2048*(146137+1)=299290624 by decide]
  exact (@appendBlock (tape x 146137) 146137 299290624 383 1824 1743 1846817 862997 e0 e1)

def prices146137 : ℕ := certificate 146137 152394 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost146137 : Checked (costOf (tape prices146137 146137) 146137 ≤ 293946728) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map146137 : Checked (mapFast (readPrice (makeShelf (height 146137) prices146137) 146137) 146137 13 (152394-146137)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count146137 : Checked (unassigned 146137 13 (152394-146137) ≤ 1200) := ⟨by decide +kernel⟩

theorem projection146137 : projectionSummary prices146137 146137 152394 13 293946728 1200=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost146137.result,map146137.result⟩,count146137.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small146137 : Checked (maxCheck (tape prices146137 146137) 146137 299290624 137365 2 381=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary146137 : headline prices146137 146137 152394 13 293946728 1200 137365 2709814=true := @checkedHeadline prices146137 146137 152394 13 293946728 1200 137365 2709814 299290624 381 (by decide) (by decide +kernel) (by decide +kernel) projection146137 small146137.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill146137_0 : Checked (debtBlock prices146137 146137 383 1824 1846817=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit146137_0 : Block (tape prices146137 146137) 146137 299290624 383 1824 1846817 := @buildBlock prices146137 146137 383 1824 1846817 (by decide) bill146137_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill146137_1 : Checked (debtBlock prices146137 146137 2207 1743 862997=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit146137_1 : Block (tape prices146137 146137) 146137 299290624 2207 1743 862997 := @buildBlock prices146137 146137 2207 1743 862997 (by decide) bill146137_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper146137 : Checked (fullHigh prices146137 146137=true) := ⟨by decide +kernel⟩

theorem seg146137 : Segment 146137 152394 := join146137 prices146137 summary146137 deficit146137_0 deficit146137_1 upper146137.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join152395 (x : ℕ) (base : headline x 152395 158770 13 306561289 1222 151147 2851945=true)
    (e0 : Block (tape x 152395) 152395 312107008 391 1824 1875188)
    (e1 : Block (tape x 152395) 152395 312107008 2215 1904 976757)
    (high : fullHigh x 152395=true) : Segment 152395 158770 := by
  apply @finishBlocks x 152395 158770 13 306561289 1222 151147 2851945 base _ high
  simp only [show pivot 152395+1=391 by decide +kernel,show cut 152395-pivot 152395=3728 by decide +kernel,show 2048*(152395+1)=312107008 by decide]
  exact (@appendBlock (tape x 152395) 152395 312107008 391 1824 1904 1875188 976757 e0 e1)

def prices152395 : ℕ := certificate 152395 158770 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost152395 : Checked (costOf (tape prices152395 152395) 152395 ≤ 306561289) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map152395 : Checked (mapFast (readPrice (makeShelf (height 152395) prices152395) 152395) 152395 13 (158770-152395)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count152395 : Checked (unassigned 152395 13 (158770-152395) ≤ 1222) := ⟨by decide +kernel⟩

theorem projection152395 : projectionSummary prices152395 152395 158770 13 306561289 1222=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost152395.result,map152395.result⟩,count152395.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small152395 : Checked (maxCheck (tape prices152395 152395) 152395 312107008 151147 2 389=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary152395 : headline prices152395 152395 158770 13 306561289 1222 151147 2851945=true := @checkedHeadline prices152395 152395 158770 13 306561289 1222 151147 2851945 312107008 389 (by decide) (by decide +kernel) (by decide +kernel) projection152395 small152395.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill152395_0 : Checked (debtBlock prices152395 152395 391 1824 1875188=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit152395_0 : Block (tape prices152395 152395) 152395 312107008 391 1824 1875188 := @buildBlock prices152395 152395 391 1824 1875188 (by decide) bill152395_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill152395_1 : Checked (debtBlock prices152395 152395 2215 1904 976757=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit152395_1 : Block (tape prices152395 152395) 152395 312107008 2215 1904 976757 := @buildBlock prices152395 152395 2215 1904 976757 (by decide) bill152395_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper152395 : Checked (fullHigh prices152395 152395=true) := ⟨by decide +kernel⟩

theorem seg152395 : Segment 152395 158770 := join152395 prices152395 summary152395 deficit152395_0 deficit152395_1 upper152395.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join158771 (x : ℕ) (base : headline x 158771 165413 13 319374619 1275 156971 2949765=true)
    (e0 : Block (tape x 158771) 158771 325165056 399 1920 1956999)
    (e1 : Block (tape x 158771) 158771 325165056 2319 1973 992766)
    (high : fullHigh x 158771=true) : Segment 158771 165413 := by
  apply @finishBlocks x 158771 165413 13 319374619 1275 156971 2949765 base _ high
  simp only [show pivot 158771+1=399 by decide +kernel,show cut 158771-pivot 158771=3893 by decide +kernel,show 2048*(158771+1)=325165056 by decide]
  exact (@appendBlock (tape x 158771) 158771 325165056 399 1920 1973 1956999 992766 e0 e1)

def prices158771 : ℕ := certificate 158771 165413 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost158771 : Checked (costOf (tape prices158771 158771) 158771 ≤ 319374619) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map158771 : Checked (mapFast (readPrice (makeShelf (height 158771) prices158771) 158771) 158771 13 (165413-158771)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count158771 : Checked (unassigned 158771 13 (165413-158771) ≤ 1275) := ⟨by decide +kernel⟩

theorem projection158771 : projectionSummary prices158771 158771 165413 13 319374619 1275=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost158771.result,map158771.result⟩,count158771.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small158771 : Checked (maxCheck (tape prices158771 158771) 158771 325165056 156971 2 397=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary158771 : headline prices158771 158771 165413 13 319374619 1275 156971 2949765=true := @checkedHeadline prices158771 158771 165413 13 319374619 1275 156971 2949765 325165056 397 (by decide) (by decide +kernel) (by decide +kernel) projection158771 small158771.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill158771_0 : Checked (debtBlock prices158771 158771 399 1920 1956999=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit158771_0 : Block (tape prices158771 158771) 158771 325165056 399 1920 1956999 := @buildBlock prices158771 158771 399 1920 1956999 (by decide) bill158771_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill158771_1 : Checked (debtBlock prices158771 158771 2319 1973 992766=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit158771_1 : Block (tape prices158771 158771) 158771 325165056 2319 1973 992766 := @buildBlock prices158771 158771 2319 1973 992766 (by decide) bill158771_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper158771 : Checked (fullHigh prices158771 158771=true) := ⟨by decide +kernel⟩

theorem seg158771 : Segment 158771 165413 := join158771 prices158771 summary158771 deficit158771_0 deficit158771_1 upper158771.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join165414 (x : ℕ) (base : headline x 165414 172334 13 332732772 1327 161421 3107570=true)
    (e0 : Block (tape x 165414) 165414 338769920 407 2016 2087376)
    (e1 : Block (tape x 165414) 165414 338769920 2423 2048 1020194)
    (high : fullHigh x 165414=true) : Segment 165414 172334 := by
  apply @finishBlocks x 165414 172334 13 332732772 1327 161421 3107570 base _ high
  simp only [show pivot 165414+1=407 by decide +kernel,show cut 165414-pivot 165414=4064 by decide +kernel,show 2048*(165414+1)=338769920 by decide]
  exact (@appendBlock (tape x 165414) 165414 338769920 407 2016 2048 2087376 1020194 e0 e1)

def prices165414 : ℕ := certificate 165414 172334 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost165414 : Checked (costOf (tape prices165414 165414) 165414 ≤ 332732772) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map165414 : Checked (mapFast (readPrice (makeShelf (height 165414) prices165414) 165414) 165414 13 (172334-165414)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count165414 : Checked (unassigned 165414 13 (172334-165414) ≤ 1327) := ⟨by decide +kernel⟩

theorem projection165414 : projectionSummary prices165414 165414 172334 13 332732772 1327=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost165414.result,map165414.result⟩,count165414.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small165414 : Checked (maxCheck (tape prices165414 165414) 165414 338769920 161421 2 405=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary165414 : headline prices165414 165414 172334 13 332732772 1327 161421 3107570=true := @checkedHeadline prices165414 165414 172334 13 332732772 1327 161421 3107570 338769920 405 (by decide) (by decide +kernel) (by decide +kernel) projection165414 small165414.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill165414_0 : Checked (debtBlock prices165414 165414 407 2016 2087376=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit165414_0 : Block (tape prices165414 165414) 165414 338769920 407 2016 2087376 := @buildBlock prices165414 165414 407 2016 2087376 (by decide) bill165414_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill165414_1 : Checked (debtBlock prices165414 165414 2423 2048 1020194=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit165414_1 : Block (tape prices165414 165414) 165414 338769920 2423 2048 1020194 := @buildBlock prices165414 165414 2423 2048 1020194 (by decide) bill165414_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper165414 : Checked (fullHigh prices165414 165414=true) := ⟨by decide +kernel⟩

theorem seg165414 : Segment 165414 172334 := join165414 prices165414 summary165414 deficit165414_0 deficit165414_1 upper165414.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join172335 (x : ℕ) (base : headline x 172335 179544 13 346660655 1384 174879 3222830=true)
    (e0 : Block (tape x 172335) 172335 352944128 416 2112 2129659)
    (e1 : Block (tape x 172335) 172335 352944128 2528 2130 1093171)
    (high : fullHigh x 172335=true) : Segment 172335 179544 := by
  apply @finishBlocks x 172335 179544 13 346660655 1384 174879 3222830 base _ high
  simp only [show pivot 172335+1=416 by decide +kernel,show cut 172335-pivot 172335=4242 by decide +kernel,show 2048*(172335+1)=352944128 by decide]
  exact (@appendBlock (tape x 172335) 172335 352944128 416 2112 2130 2129659 1093171 e0 e1)

def prices172335 : ℕ := certificate 172335 179544 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost172335 : Checked (costOf (tape prices172335 172335) 172335 ≤ 346660655) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map172335 : Checked (mapFast (readPrice (makeShelf (height 172335) prices172335) 172335) 172335 13 (179544-172335)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count172335 : Checked (unassigned 172335 13 (179544-172335) ≤ 1384) := ⟨by decide +kernel⟩

theorem projection172335 : projectionSummary prices172335 172335 179544 13 346660655 1384=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost172335.result,map172335.result⟩,count172335.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small172335 : Checked (maxCheck (tape prices172335 172335) 172335 352944128 174879 2 414=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary172335 : headline prices172335 172335 179544 13 346660655 1384 174879 3222830=true := @checkedHeadline prices172335 172335 179544 13 346660655 1384 174879 3222830 352944128 414 (by decide) (by decide +kernel) (by decide +kernel) projection172335 small172335.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill172335_0 : Checked (debtBlock prices172335 172335 416 2112 2129659=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit172335_0 : Block (tape prices172335 172335) 172335 352944128 416 2112 2129659 := @buildBlock prices172335 172335 416 2112 2129659 (by decide) bill172335_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill172335_1 : Checked (debtBlock prices172335 172335 2528 2130 1093171=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit172335_1 : Block (tape prices172335 172335) 172335 352944128 2528 2130 1093171 := @buildBlock prices172335 172335 2528 2130 1093171 (by decide) bill172335_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper172335 : Checked (fullHigh prices172335 172335=true) := ⟨by decide +kernel⟩

theorem seg172335 : Segment 172335 179544 := join172335 prices172335 summary172335 deficit172335_0 deficit172335_1 upper172335.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join179545 (x : ℕ) (base : headline x 179545 186881 13 361151131 1408 180588 3419851=true)
    (e0 : Block (tape x 179545) 179545 367710208 424 1056 1422406)
    (e1 : Block (tape x 179545) 179545 367710208 1480 1152 858609)
    (e2 : Block (tape x 179545) 179545 367710208 2632 1152 685324)
    (e3 : Block (tape x 179545) 179545 367710208 3784 1069 453512)
    (high : fullHigh x 179545=true) : Segment 179545 186881 := by
  apply @finishBlocks x 179545 186881 13 361151131 1408 180588 3419851 base _ high
  simp only [show pivot 179545+1=424 by decide +kernel,show cut 179545-pivot 179545=4429 by decide +kernel,show 2048*(179545+1)=367710208 by decide]
  exact (@appendBlock (tape x 179545) 179545 367710208 424 2208 2221 2281015 1138836 (@appendBlock (tape x 179545) 179545 367710208 424 1056 1152 1422406 858609 e0 e1) (@appendBlock (tape x 179545) 179545 367710208 2632 1152 1069 685324 453512 e2 e3))

def prices179545 : ℕ := certificate 179545 186881 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost179545 : Checked (costOf (tape prices179545 179545) 179545 ≤ 361151131) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map179545 : Checked (mapFast (readPrice (makeShelf (height 179545) prices179545) 179545) 179545 13 (186881-179545)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count179545 : Checked (unassigned 179545 13 (186881-179545) ≤ 1408) := ⟨by decide +kernel⟩

theorem projection179545 : projectionSummary prices179545 179545 186881 13 361151131 1408=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost179545.result,map179545.result⟩,count179545.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small179545 : Checked (maxCheck (tape prices179545 179545) 179545 367710208 180588 2 422=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary179545 : headline prices179545 179545 186881 13 361151131 1408 180588 3419851=true := @checkedHeadline prices179545 179545 186881 13 361151131 1408 180588 3419851 367710208 422 (by decide) (by decide +kernel) (by decide +kernel) projection179545 small179545.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill179545_0 : Checked (debtBlock prices179545 179545 424 1056 1422406=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit179545_0 : Block (tape prices179545 179545) 179545 367710208 424 1056 1422406 := @buildBlock prices179545 179545 424 1056 1422406 (by decide) bill179545_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill179545_1 : Checked (debtBlock prices179545 179545 1480 1152 858609=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit179545_1 : Block (tape prices179545 179545) 179545 367710208 1480 1152 858609 := @buildBlock prices179545 179545 1480 1152 858609 (by decide) bill179545_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill179545_2 : Checked (debtBlock prices179545 179545 2632 1152 685324=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit179545_2 : Block (tape prices179545 179545) 179545 367710208 2632 1152 685324 := @buildBlock prices179545 179545 2632 1152 685324 (by decide) bill179545_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill179545_3 : Checked (debtBlock prices179545 179545 3784 1069 453512=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit179545_3 : Block (tape prices179545 179545) 179545 367710208 3784 1069 453512 := @buildBlock prices179545 179545 3784 1069 453512 (by decide) bill179545_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper179545 : Checked (fullHigh prices179545 179545=true) := ⟨by decide +kernel⟩

theorem seg179545 : Segment 179545 186881 := join179545 prices179545 summary179545 deficit179545_0 deficit179545_1 deficit179545_2 deficit179545_3 upper179545.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join186882 (x : ℕ) (base : headline x 186882 194518 13 375912797 1461 173698 3624810=true)
    (e0 : Block (tape x 186882) 186882 382736384 433 1152 1602712)
    (e1 : Block (tape x 186882) 186882 382736384 1585 1152 843353)
    (e2 : Block (tape x 186882) 186882 382736384 2737 1152 705224)
    (e3 : Block (tape x 186882) 186882 382736384 3889 1162 473521)
    (high : fullHigh x 186882=true) : Segment 186882 194518 := by
  apply @finishBlocks x 186882 194518 13 375912797 1461 173698 3624810 base _ high
  simp only [show pivot 186882+1=433 by decide +kernel,show cut 186882-pivot 186882=4618 by decide +kernel,show 2048*(186882+1)=382736384 by decide]
  exact (@appendBlock (tape x 186882) 186882 382736384 433 2304 2314 2446065 1178745 (@appendBlock (tape x 186882) 186882 382736384 433 1152 1152 1602712 843353 e0 e1) (@appendBlock (tape x 186882) 186882 382736384 2737 1152 1162 705224 473521 e2 e3))

def prices186882 : ℕ := certificate 186882 194518 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost186882 : Checked (costOf (tape prices186882 186882) 186882 ≤ 375912797) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map186882 : Checked (mapFast (readPrice (makeShelf (height 186882) prices186882) 186882) 186882 13 (194518-186882)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count186882 : Checked (unassigned 186882 13 (194518-186882) ≤ 1461) := ⟨by decide +kernel⟩

theorem projection186882 : projectionSummary prices186882 186882 194518 13 375912797 1461=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost186882.result,map186882.result⟩,count186882.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small186882 : Checked (maxCheck (tape prices186882 186882) 186882 382736384 173698 2 431=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary186882 : headline prices186882 186882 194518 13 375912797 1461 173698 3624810=true := @checkedHeadline prices186882 186882 194518 13 375912797 1461 173698 3624810 382736384 431 (by decide) (by decide +kernel) (by decide +kernel) projection186882 small186882.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill186882_0 : Checked (debtBlock prices186882 186882 433 1152 1602712=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit186882_0 : Block (tape prices186882 186882) 186882 382736384 433 1152 1602712 := @buildBlock prices186882 186882 433 1152 1602712 (by decide) bill186882_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill186882_1 : Checked (debtBlock prices186882 186882 1585 1152 843353=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit186882_1 : Block (tape prices186882 186882) 186882 382736384 1585 1152 843353 := @buildBlock prices186882 186882 1585 1152 843353 (by decide) bill186882_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill186882_2 : Checked (debtBlock prices186882 186882 2737 1152 705224=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit186882_2 : Block (tape prices186882 186882) 186882 382736384 2737 1152 705224 := @buildBlock prices186882 186882 2737 1152 705224 (by decide) bill186882_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill186882_3 : Checked (debtBlock prices186882 186882 3889 1162 473521=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit186882_3 : Block (tape prices186882 186882) 186882 382736384 3889 1162 473521 := @buildBlock prices186882 186882 3889 1162 473521 (by decide) bill186882_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper186882 : Checked (fullHigh prices186882 186882=true) := ⟨by decide +kernel⟩

theorem seg186882 : Segment 186882 194518 := join186882 prices186882 summary186882 deficit186882_0 deficit186882_1 deficit186882_2 deficit186882_3 upper186882.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join194519 (x : ℕ) (base : headline x 194519 202468 13 391263792 1527 201066 3757352=true)
    (e0 : Block (tape x 194519) 194519 398376960 442 1152 1595814)
    (e1 : Block (tape x 194519) 194519 398376960 1594 1248 934193)
    (e2 : Block (tape x 194519) 194519 398376960 2842 1248 750596)
    (e3 : Block (tape x 194519) 194519 398376960 4090 1168 476749)
    (high : fullHigh x 194519=true) : Segment 194519 202468 := by
  apply @finishBlocks x 194519 202468 13 391263792 1527 201066 3757352 base _ high
  simp only [show pivot 194519+1=442 by decide +kernel,show cut 194519-pivot 194519=4816 by decide +kernel,show 2048*(194519+1)=398376960 by decide]
  exact (@appendBlock (tape x 194519) 194519 398376960 442 2400 2416 2530007 1227345 (@appendBlock (tape x 194519) 194519 398376960 442 1152 1248 1595814 934193 e0 e1) (@appendBlock (tape x 194519) 194519 398376960 2842 1248 1168 750596 476749 e2 e3))

def prices194519 : ℕ := certificate 194519 202468 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost194519 : Checked (costOf (tape prices194519 194519) 194519 ≤ 391263792) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map194519 : Checked (mapFast (readPrice (makeShelf (height 194519) prices194519) 194519) 194519 13 (202468-194519)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count194519 : Checked (unassigned 194519 13 (202468-194519) ≤ 1527) := ⟨by decide +kernel⟩

theorem projection194519 : projectionSummary prices194519 194519 202468 13 391263792 1527=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost194519.result,map194519.result⟩,count194519.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small194519 : Checked (maxCheck (tape prices194519 194519) 194519 398376960 201066 2 440=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary194519 : headline prices194519 194519 202468 13 391263792 1527 201066 3757352=true := @checkedHeadline prices194519 194519 202468 13 391263792 1527 201066 3757352 398376960 440 (by decide) (by decide +kernel) (by decide +kernel) projection194519 small194519.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill194519_0 : Checked (debtBlock prices194519 194519 442 1152 1595814=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit194519_0 : Block (tape prices194519 194519) 194519 398376960 442 1152 1595814 := @buildBlock prices194519 194519 442 1152 1595814 (by decide) bill194519_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill194519_1 : Checked (debtBlock prices194519 194519 1594 1248 934193=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit194519_1 : Block (tape prices194519 194519) 194519 398376960 1594 1248 934193 := @buildBlock prices194519 194519 1594 1248 934193 (by decide) bill194519_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill194519_2 : Checked (debtBlock prices194519 194519 2842 1248 750596=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit194519_2 : Block (tape prices194519 194519) 194519 398376960 2842 1248 750596 := @buildBlock prices194519 194519 2842 1248 750596 (by decide) bill194519_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill194519_3 : Checked (debtBlock prices194519 194519 4090 1168 476749=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit194519_3 : Block (tape prices194519 194519) 194519 398376960 4090 1168 476749 := @buildBlock prices194519 194519 4090 1168 476749 (by decide) bill194519_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper194519 : Checked (fullHigh prices194519 194519=true) := ⟨by decide +kernel⟩

theorem seg194519 : Segment 194519 202468 := join194519 prices194519 summary194519 deficit194519_0 deficit194519_1 deficit194519_2 deficit194519_3 upper194519.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join202469 (x : ℕ) (base : headline x 202469 210742 13 407281854 1586 193216 3880336=true)
    (e0 : Block (tape x 202469) 202469 414658560 450 1248 1707972)
    (e1 : Block (tape x 202469) 202469 414658560 1698 1248 893752)
    (e2 : Block (tape x 202469) 202469 414658560 2946 1248 759993)
    (e3 : Block (tape x 202469) 202469 414658560 4194 1279 518619)
    (high : fullHigh x 202469=true) : Segment 202469 210742 := by
  apply @finishBlocks x 202469 210742 13 407281854 1586 193216 3880336 base _ high
  simp only [show pivot 202469+1=450 by decide +kernel,show cut 202469-pivot 202469=5023 by decide +kernel,show 2048*(202469+1)=414658560 by decide]
  exact (@appendBlock (tape x 202469) 202469 414658560 450 2496 2527 2601724 1278612 (@appendBlock (tape x 202469) 202469 414658560 450 1248 1248 1707972 893752 e0 e1) (@appendBlock (tape x 202469) 202469 414658560 2946 1248 1279 759993 518619 e2 e3))

def prices202469 : ℕ := certificate 202469 210742 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost202469 : Checked (costOf (tape prices202469 202469) 202469 ≤ 407281854) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map202469 : Checked (mapFast (readPrice (makeShelf (height 202469) prices202469) 202469) 202469 13 (210742-202469)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count202469 : Checked (unassigned 202469 13 (210742-202469) ≤ 1586) := ⟨by decide +kernel⟩

theorem projection202469 : projectionSummary prices202469 202469 210742 13 407281854 1586=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost202469.result,map202469.result⟩,count202469.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small202469 : Checked (maxCheck (tape prices202469 202469) 202469 414658560 193216 2 448=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary202469 : headline prices202469 202469 210742 13 407281854 1586 193216 3880336=true := @checkedHeadline prices202469 202469 210742 13 407281854 1586 193216 3880336 414658560 448 (by decide) (by decide +kernel) (by decide +kernel) projection202469 small202469.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill202469_0 : Checked (debtBlock prices202469 202469 450 1248 1707972=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit202469_0 : Block (tape prices202469 202469) 202469 414658560 450 1248 1707972 := @buildBlock prices202469 202469 450 1248 1707972 (by decide) bill202469_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill202469_1 : Checked (debtBlock prices202469 202469 1698 1248 893752=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit202469_1 : Block (tape prices202469 202469) 202469 414658560 1698 1248 893752 := @buildBlock prices202469 202469 1698 1248 893752 (by decide) bill202469_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill202469_2 : Checked (debtBlock prices202469 202469 2946 1248 759993=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit202469_2 : Block (tape prices202469 202469) 202469 414658560 2946 1248 759993 := @buildBlock prices202469 202469 2946 1248 759993 (by decide) bill202469_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill202469_3 : Checked (debtBlock prices202469 202469 4194 1279 518619=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit202469_3 : Block (tape prices202469 202469) 202469 414658560 4194 1279 518619 := @buildBlock prices202469 202469 4194 1279 518619 (by decide) bill202469_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper202469 : Checked (fullHigh prices202469 202469=true) := ⟨by decide +kernel⟩

theorem seg202469 : Segment 202469 210742 := join202469 prices202469 summary202469 deficit202469_0 deficit202469_1 deficit202469_2 deficit202469_3 upper202469.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join210743 (x : ℕ) (base : headline x 210743 219082 13 423885120 1601 208052 4130558=true)
    (e0 : Block (tape x 210743) 210743 431603712 460 1248 1762663)
    (e1 : Block (tape x 210743) 210743 431603712 1708 1344 1015980)
    (e2 : Block (tape x 210743) 210743 431603712 3052 1344 825967)
    (e3 : Block (tape x 210743) 210743 431603712 4396 1300 525948)
    (high : fullHigh x 210743=true) : Segment 210743 219082 := by
  apply @finishBlocks x 210743 219082 13 423885120 1601 208052 4130558 base _ high
  simp only [show pivot 210743+1=460 by decide +kernel,show cut 210743-pivot 210743=5236 by decide +kernel,show 2048*(210743+1)=431603712 by decide]
  exact (@appendBlock (tape x 210743) 210743 431603712 460 2592 2644 2778643 1351915 (@appendBlock (tape x 210743) 210743 431603712 460 1248 1344 1762663 1015980 e0 e1) (@appendBlock (tape x 210743) 210743 431603712 3052 1344 1300 825967 525948 e2 e3))

def prices210743 : ℕ := certificate 210743 219082 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost210743 : Checked (costOf (tape prices210743 210743) 210743 ≤ 423885120) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map210743 : Checked (mapFast (readPrice (makeShelf (height 210743) prices210743) 210743) 210743 13 (219082-210743)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count210743 : Checked (unassigned 210743 13 (219082-210743) ≤ 1601) := ⟨by decide +kernel⟩

theorem projection210743 : projectionSummary prices210743 210743 219082 13 423885120 1601=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost210743.result,map210743.result⟩,count210743.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small210743 : Checked (maxCheck (tape prices210743 210743) 210743 431603712 208052 2 458=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary210743 : headline prices210743 210743 219082 13 423885120 1601 208052 4130558=true := @checkedHeadline prices210743 210743 219082 13 423885120 1601 208052 4130558 431603712 458 (by decide) (by decide +kernel) (by decide +kernel) projection210743 small210743.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill210743_0 : Checked (debtBlock prices210743 210743 460 1248 1762663=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit210743_0 : Block (tape prices210743 210743) 210743 431603712 460 1248 1762663 := @buildBlock prices210743 210743 460 1248 1762663 (by decide) bill210743_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill210743_1 : Checked (debtBlock prices210743 210743 1708 1344 1015980=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit210743_1 : Block (tape prices210743 210743) 210743 431603712 1708 1344 1015980 := @buildBlock prices210743 210743 1708 1344 1015980 (by decide) bill210743_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill210743_2 : Checked (debtBlock prices210743 210743 3052 1344 825967=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit210743_2 : Block (tape prices210743 210743) 210743 431603712 3052 1344 825967 := @buildBlock prices210743 210743 3052 1344 825967 (by decide) bill210743_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill210743_3 : Checked (debtBlock prices210743 210743 4396 1300 525948=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit210743_3 : Block (tape prices210743 210743) 210743 431603712 4396 1300 525948 := @buildBlock prices210743 210743 4396 1300 525948 (by decide) bill210743_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper210743 : Checked (fullHigh prices210743 210743=true) := ⟨by decide +kernel⟩

theorem seg210743 : Segment 210743 219082 := join210743 prices210743 summary210743 deficit210743_0 deficit210743_1 deficit210743_2 deficit210743_3 upper210743.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join219083 (x : ℕ) (base : headline x 219083 227952 13 440670558 1699 217591 4266734=true)
    (e0 : Block (tape x 219083) 219083 448684032 469 1344 1875100)
    (e1 : Block (tape x 219083) 219083 448684032 1813 1344 973706)
    (e2 : Block (tape x 219083) 219083 448684032 3157 1344 844018)
    (e3 : Block (tape x 219083) 219083 448684032 4501 1421 573910)
    (high : fullHigh x 219083=true) : Segment 219083 227952 := by
  apply @finishBlocks x 219083 227952 13 440670558 1699 217591 4266734 base _ high
  simp only [show pivot 219083+1=469 by decide +kernel,show cut 219083-pivot 219083=5453 by decide +kernel,show 2048*(219083+1)=448684032 by decide]
  exact (@appendBlock (tape x 219083) 219083 448684032 469 2688 2765 2848806 1417928 (@appendBlock (tape x 219083) 219083 448684032 469 1344 1344 1875100 973706 e0 e1) (@appendBlock (tape x 219083) 219083 448684032 3157 1344 1421 844018 573910 e2 e3))

def prices219083 : ℕ := certificate 219083 227952 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost219083 : Checked (costOf (tape prices219083 219083) 219083 ≤ 440670558) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map219083 : Checked (mapFast (readPrice (makeShelf (height 219083) prices219083) 219083) 219083 13 (227952-219083)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count219083 : Checked (unassigned 219083 13 (227952-219083) ≤ 1699) := ⟨by decide +kernel⟩

theorem projection219083 : projectionSummary prices219083 219083 227952 13 440670558 1699=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost219083.result,map219083.result⟩,count219083.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small219083 : Checked (maxCheck (tape prices219083 219083) 219083 448684032 217591 2 467=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary219083 : headline prices219083 219083 227952 13 440670558 1699 217591 4266734=true := @checkedHeadline prices219083 219083 227952 13 440670558 1699 217591 4266734 448684032 467 (by decide) (by decide +kernel) (by decide +kernel) projection219083 small219083.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill219083_0 : Checked (debtBlock prices219083 219083 469 1344 1875100=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit219083_0 : Block (tape prices219083 219083) 219083 448684032 469 1344 1875100 := @buildBlock prices219083 219083 469 1344 1875100 (by decide) bill219083_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill219083_1 : Checked (debtBlock prices219083 219083 1813 1344 973706=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit219083_1 : Block (tape prices219083 219083) 219083 448684032 1813 1344 973706 := @buildBlock prices219083 219083 1813 1344 973706 (by decide) bill219083_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill219083_2 : Checked (debtBlock prices219083 219083 3157 1344 844018=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit219083_2 : Block (tape prices219083 219083) 219083 448684032 3157 1344 844018 := @buildBlock prices219083 219083 3157 1344 844018 (by decide) bill219083_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill219083_3 : Checked (debtBlock prices219083 219083 4501 1421 573910=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit219083_3 : Block (tape prices219083 219083) 219083 448684032 4501 1421 573910 := @buildBlock prices219083 219083 4501 1421 573910 (by decide) bill219083_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper219083 : Checked (fullHigh prices219083 219083=true) := ⟨by decide +kernel⟩

theorem seg219083 : Segment 219083 227952 := join219083 prices219083 summary219083 deficit219083_0 deficit219083_1 deficit219083_2 deficit219083_3 upper219083.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join227953 (x : ℕ) (base : headline x 227953 237076 13 458520705 1751 223990 4466600=true)
    (e0 : Block (tape x 227953) 227953 466849792 478 1440 2004544)
    (e1 : Block (tape x 227953) 227953 466849792 1918 1440 1043002)
    (e2 : Block (tape x 227953) 227953 466849792 3358 1440 853298)
    (e3 : Block (tape x 227953) 227953 466849792 4798 1363 565756)
    (high : fullHigh x 227953=true) : Segment 227953 237076 := by
  apply @finishBlocks x 227953 237076 13 458520705 1751 223990 4466600 base _ high
  simp only [show pivot 227953+1=478 by decide +kernel,show cut 227953-pivot 227953=5683 by decide +kernel,show 2048*(227953+1)=466849792 by decide]
  exact (@appendBlock (tape x 227953) 227953 466849792 478 2880 2803 3047546 1419054 (@appendBlock (tape x 227953) 227953 466849792 478 1440 1440 2004544 1043002 e0 e1) (@appendBlock (tape x 227953) 227953 466849792 3358 1440 1363 853298 565756 e2 e3))

def prices227953 : ℕ := certificate 227953 237076 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost227953 : Checked (costOf (tape prices227953 227953) 227953 ≤ 458520705) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map227953 : Checked (mapFast (readPrice (makeShelf (height 227953) prices227953) 227953) 227953 13 (237076-227953)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count227953 : Checked (unassigned 227953 13 (237076-227953) ≤ 1751) := ⟨by decide +kernel⟩

theorem projection227953 : projectionSummary prices227953 227953 237076 13 458520705 1751=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost227953.result,map227953.result⟩,count227953.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small227953 : Checked (maxCheck (tape prices227953 227953) 227953 466849792 223990 2 476=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary227953 : headline prices227953 227953 237076 13 458520705 1751 223990 4466600=true := @checkedHeadline prices227953 227953 237076 13 458520705 1751 223990 4466600 466849792 476 (by decide) (by decide +kernel) (by decide +kernel) projection227953 small227953.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill227953_0 : Checked (debtBlock prices227953 227953 478 1440 2004544=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit227953_0 : Block (tape prices227953 227953) 227953 466849792 478 1440 2004544 := @buildBlock prices227953 227953 478 1440 2004544 (by decide) bill227953_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill227953_1 : Checked (debtBlock prices227953 227953 1918 1440 1043002=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit227953_1 : Block (tape prices227953 227953) 227953 466849792 1918 1440 1043002 := @buildBlock prices227953 227953 1918 1440 1043002 (by decide) bill227953_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill227953_2 : Checked (debtBlock prices227953 227953 3358 1440 853298=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit227953_2 : Block (tape prices227953 227953) 227953 466849792 3358 1440 853298 := @buildBlock prices227953 227953 3358 1440 853298 (by decide) bill227953_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill227953_3 : Checked (debtBlock prices227953 227953 4798 1363 565756=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit227953_3 : Block (tape prices227953 227953) 227953 466849792 4798 1363 565756 := @buildBlock prices227953 227953 4798 1363 565756 (by decide) bill227953_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper227953 : Checked (fullHigh prices227953 227953=true) := ⟨by decide +kernel⟩

theorem seg227953 : Segment 227953 237076 := join227953 prices227953 summary227953 deficit227953_0 deficit227953_1 deficit227953_2 deficit227953_3 upper227953.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join237077 (x : ℕ) (base : headline x 237077 246667 13 476874995 1838 234226 4656281=true)
    (e0 : Block (tape x 237077) 237077 485535744 487 1440 2022701)
    (e1 : Block (tape x 237077) 237077 485535744 1927 1536 1142085)
    (e2 : Block (tape x 237077) 237077 485535744 3463 1440 889351)
    (e3 : Block (tape x 237077) 237077 485535744 4903 1505 602144)
    (high : fullHigh x 237077=true) : Segment 237077 246667 := by
  apply @finishBlocks x 237077 246667 13 476874995 1838 234226 4656281 base _ high
  simp only [show pivot 237077+1=487 by decide +kernel,show cut 237077-pivot 237077=5921 by decide +kernel,show 2048*(237077+1)=485535744 by decide]
  exact (@appendBlock (tape x 237077) 237077 485535744 487 2976 2945 3164786 1491495 (@appendBlock (tape x 237077) 237077 485535744 487 1440 1536 2022701 1142085 e0 e1) (@appendBlock (tape x 237077) 237077 485535744 3463 1440 1505 889351 602144 e2 e3))

def prices237077 : ℕ := certificate 237077 246667 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost237077 : Checked (costOf (tape prices237077 237077) 237077 ≤ 476874995) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map237077 : Checked (mapFast (readPrice (makeShelf (height 237077) prices237077) 237077) 237077 13 (246667-237077)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count237077 : Checked (unassigned 237077 13 (246667-237077) ≤ 1838) := ⟨by decide +kernel⟩

theorem projection237077 : projectionSummary prices237077 237077 246667 13 476874995 1838=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost237077.result,map237077.result⟩,count237077.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small237077 : Checked (maxCheck (tape prices237077 237077) 237077 485535744 234226 2 485=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary237077 : headline prices237077 237077 246667 13 476874995 1838 234226 4656281=true := @checkedHeadline prices237077 237077 246667 13 476874995 1838 234226 4656281 485535744 485 (by decide) (by decide +kernel) (by decide +kernel) projection237077 small237077.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill237077_0 : Checked (debtBlock prices237077 237077 487 1440 2022701=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit237077_0 : Block (tape prices237077 237077) 237077 485535744 487 1440 2022701 := @buildBlock prices237077 237077 487 1440 2022701 (by decide) bill237077_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill237077_1 : Checked (debtBlock prices237077 237077 1927 1536 1142085=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit237077_1 : Block (tape prices237077 237077) 237077 485535744 1927 1536 1142085 := @buildBlock prices237077 237077 1927 1536 1142085 (by decide) bill237077_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill237077_2 : Checked (debtBlock prices237077 237077 3463 1440 889351=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit237077_2 : Block (tape prices237077 237077) 237077 485535744 3463 1440 889351 := @buildBlock prices237077 237077 3463 1440 889351 (by decide) bill237077_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill237077_3 : Checked (debtBlock prices237077 237077 4903 1505 602144=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit237077_3 : Block (tape prices237077 237077) 237077 485535744 4903 1505 602144 := @buildBlock prices237077 237077 4903 1505 602144 (by decide) bill237077_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper237077 : Checked (fullHigh prices237077 237077=true) := ⟨by decide +kernel⟩

theorem seg237077 : Segment 237077 246667 := join237077 prices237077 summary237077 deficit237077_0 deficit237077_1 deficit237077_2 deficit237077_3 upper237077.result


set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem join246668 (x : ℕ) (base : headline x 246668 250000 7 495757713 761 261242 4986723=true)
    (e0 : Block (tape x 246668) 246668 505178112 497 1536 2265769)
    (e1 : Block (tape x 246668) 246668 505178112 2033 1536 1137565)
    (e2 : Block (tape x 246668) 246668 505178112 3569 1536 955424)
    (e3 : Block (tape x 246668) 246668 505178112 5105 1562 627965)
    (high : fullHigh x 246668=true) : Segment 246668 250000 := by
  apply @finishBlocks x 246668 250000 7 495757713 761 261242 4986723 base _ high
  simp only [show pivot 246668+1=497 by decide +kernel,show cut 246668-pivot 246668=6170 by decide +kernel,show 2048*(246668+1)=505178112 by decide]
  exact (@appendBlock (tape x 246668) 246668 505178112 497 3072 3098 3403334 1583389 (@appendBlock (tape x 246668) 246668 505178112 497 1536 1536 2265769 1137565 e0 e1) (@appendBlock (tape x 246668) 246668 505178112 3569 1536 1562 955424 627965 e2 e3))

def prices246668 : ℕ := certificate 246668 250000 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def cost246668 : Checked (costOf (tape prices246668 246668) 246668 ≤ 495757713) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def map246668 : Checked (mapFast (readPrice (makeShelf (height 246668) prices246668) 246668) 246668 7 (250000-246668)=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def count246668 : Checked (unassigned 246668 7 (250000-246668) ≤ 761) := ⟨by decide +kernel⟩

theorem projection246668 : projectionSummary prices246668 246668 250000 7 495757713 761=true := by
  simp only [projectionSummary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨cost246668.result,map246668.result⟩,count246668.result⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def small246668 : Checked (maxCheck (tape prices246668 246668) 246668 505178112 261242 2 495=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem summary246668 : headline prices246668 246668 250000 7 495757713 761 261242 4986723=true := @checkedHeadline prices246668 246668 250000 7 495757713 761 261242 4986723 505178112 495 (by decide) (by decide +kernel) (by decide +kernel) projection246668 small246668.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill246668_0 : Checked (debtBlock prices246668 246668 497 1536 2265769=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit246668_0 : Block (tape prices246668 246668) 246668 505178112 497 1536 2265769 := @buildBlock prices246668 246668 497 1536 2265769 (by decide) bill246668_0.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill246668_1 : Checked (debtBlock prices246668 246668 2033 1536 1137565=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit246668_1 : Block (tape prices246668 246668) 246668 505178112 2033 1536 1137565 := @buildBlock prices246668 246668 2033 1536 1137565 (by decide) bill246668_1.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill246668_2 : Checked (debtBlock prices246668 246668 3569 1536 955424=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit246668_2 : Block (tape prices246668 246668) 246668 505178112 3569 1536 955424 := @buildBlock prices246668 246668 3569 1536 955424 (by decide) bill246668_2.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def bill246668_3 : Checked (debtBlock prices246668 246668 5105 1562 627965=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem deficit246668_3 : Block (tape prices246668 246668) 246668 505178112 5105 1562 627965 := @buildBlock prices246668 246668 5105 1562 627965 (by decide) bill246668_3.result

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def upper246668 : Checked (fullHigh prices246668 246668=true) := ⟨by decide +kernel⟩

theorem seg246668 : Segment 246668 250000 := join246668 prices246668 summary246668 deficit246668_0 deficit246668_1 deficit246668_2 deficit246668_3 upper246668.result


theorem complete : Segment 12 250000 := (join_segments (join_segments (join_segments (join_segments (join_segments (join_segments (join_segments seg12 seg14) (join_segments seg17 seg19)) (join_segments (join_segments seg22 seg26) (join_segments seg30 (join_segments seg35 seg41)))) (join_segments (join_segments (join_segments seg43 seg47) (join_segments seg53 seg59)) (join_segments (join_segments seg67 seg75) (join_segments seg81 (join_segments seg89 seg97))))) (join_segments (join_segments (join_segments (join_segments seg107 seg117) (join_segments seg127 seg139)) (join_segments (join_segments seg150 seg165) (join_segments seg181 (join_segments seg193 seg211)))) (join_segments (join_segments (join_segments seg228 seg247) (join_segments seg271 (join_segments seg293 seg316))) (join_segments (join_segments seg341 seg375) (join_segments seg401 (join_segments seg432 seg463)))))) (join_segments (join_segments (join_segments (join_segments (join_segments seg499 seg547) (join_segments seg590 seg641)) (join_segments (join_segments seg691 seg739) (join_segments seg797 (join_segments seg853 seg919)))) (join_segments (join_segments (join_segments seg990 seg1063) (join_segments seg1129 seg1212)) (join_segments (join_segments seg1301 seg1398) (join_segments seg1507 (join_segments seg1608 seg1720))))) (join_segments (join_segments (join_segments (join_segments seg1847 seg1990) (join_segments seg2137 seg2286)) (join_segments (join_segments seg2458 seg2640) (join_segments seg2831 (join_segments seg3022 seg3237)))) (join_segments (join_segments (join_segments seg3467 seg3713) (join_segments seg3949 (join_segments seg4198 seg4462))) (join_segments (join_segments seg4757 seg5074) (join_segments seg5397 (join_segments seg5767 seg6125))))))) (join_segments (join_segments (join_segments (join_segments (join_segments (join_segments seg6527 seg6960) (join_segments seg7408 seg7881)) (join_segments (join_segments seg8366 seg8880) (join_segments seg9422 (join_segments seg10009 seg10586)))) (join_segments (join_segments (join_segments seg11206 seg11879) (join_segments seg12611 seg13339)) (join_segments (join_segments seg14120 seg14947) (join_segments seg15799 (join_segments seg16685 seg17620))))) (join_segments (join_segments (join_segments (join_segments seg18607 seg19634) (join_segments seg20734 seg21860)) (join_segments (join_segments seg23026 seg24255) (join_segments seg25528 (join_segments seg26868 seg28278)))) (join_segments (join_segments (join_segments seg29787 seg31351) (join_segments seg32969 (join_segments seg34700 seg36489))) (join_segments (join_segments seg38371 seg40350) (join_segments seg42432 (join_segments seg44582 seg46797)))))) (join_segments (join_segments (join_segments (join_segments (join_segments seg49168 seg51661) (join_segments seg54185 seg56931)) (join_segments (join_segments seg59714 seg62567) (join_segments seg65557 (join_segments seg68689 seg71972)))) (join_segments (join_segments (join_segments seg75344 seg78945) (join_segments seg82644 (join_segments seg86517 seg90489))) (join_segments (join_segments seg94729 seg99078) (join_segments seg103627 (join_segments seg108266 seg113135))))) (join_segments (join_segments (join_segments (join_segments seg118089 seg123288) (join_segments seg128717 seg134385)) (join_segments (join_segments seg140138 seg146137) (join_segments seg152395 (join_segments seg158771 seg165414)))) (join_segments (join_segments (join_segments seg172335 seg179545) (join_segments seg186882 (join_segments seg194519 seg202469))) (join_segments (join_segments seg210743 seg219083) (join_segments seg227953 (join_segments seg237077 seg246668))))))))

end PP77FiniteResult

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3.H1 := by
  intro n A lo hi free
  exact PP77FiniteResult.complete n lo hi A free
