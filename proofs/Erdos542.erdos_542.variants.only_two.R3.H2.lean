import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Small fixed denominators in the two-exception variant of Erdős 542

Given a distinguished member a between 2 and 28, charge the other members to
disjoint sets of multiples. A table for each a gives a rational weight at each
quotient and residue class. The lcm condition forces exactly the compatibility
restrictions used to check that each member receives at least its reciprocal.

Each table is expressed as signed divisor indicators. Its total cost is a sum
of harmonic numbers. A rational estimate at 250001 and a uniform bound on the
sum of signed floors bound the cost for every larger threshold. Adding 1/a
completes the desired inequality. Project notes 51956 and 489610 give the
background on the small-denominator bounds and the disjoint-multiple method.
-/

section
/-! Periodic divisor weights for the bounded-quotient step of Erdős 542.
The disjoint-multiple argument is due to mrnato255 (project note 51956). -/
namespace PP77DensePacking
open Finset

def mass (coef : ℕ → ℕ → ℕ) (P n m : ℕ) : ℚ :=
  (coef (n/m) (m.gcd P) : ℚ) / m

theorem divisor_class (a j P : ℕ) : (a*j).gcd P = ((a.gcd P)*j).gcd P := by
  apply Nat.dvd_antisymm
  · let d := (a*j).gcd P
    have divP : d∣P := Nat.gcd_dvd_right _ _
    refine Nat.dvd_gcd ?_ divP
    have dj : d∣(a*j).gcd (P*j) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (divP.trans (dvd_mul_right P j))
    simpa [Nat.gcd_mul_right] using dj
  · apply Nat.dvd_gcd
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left a P) (dvd_refl j))
    · exact Nat.gcd_dvd_right _ _

end PP77DensePacking
end

section
/-! Turn a quotient threshold and a divisibility test into a single harmonic sum. -/
namespace PP77DensePacking
open Finset

theorem one_jump {n j d : ℕ} (jpos : 0 < j) (dpos : 0 < d) (w : ℚ) :
    (∑ m∈Icc 1 n, if j ≤ n/m ∧ d∣m then w/m else 0) =
      w/d * harmonic (n/(j*d)) := by
  let V := Icc 1 (n/(j*d))
  let S := (Icc 1 n).filter (fun m=>j ≤ n/m ∧ d∣m)
  have eq : S=V.image (fun k=>d*k) := by
    ext m
    constructor
    · intro hm
      obtain ⟨mn,hmj,dd⟩:=mem_filter.mp hm
      have pos := (mem_Icc.mp mn).1
      obtain ⟨k,rfl⟩:=dd
      refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left pos,?_⟩,rfl⟩
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos jpos dpos)).mpr
      have h := (Nat.le_div_iff_mul_le pos).mp hmj
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
    · rintro hm
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hm
      have kpos := (mem_Icc.mp hk).1
      have top := (Nat.le_div_iff_mul_le (Nat.mul_pos jpos dpos)).mp (mem_Icc.mp hk).2
      have top' : j*(d*k) ≤ n := by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using top
      have mp := Nat.mul_pos dpos kpos
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,(Nat.le_mul_of_pos_left _ jpos).trans top'⟩,
        (Nat.le_div_iff_mul_le mp).mpr top',dvd_mul_right d k⟩
  have inj : Set.InjOn (fun k:ℕ=>d*k) (V : Set ℕ) :=
    fun _ _ _ _ h=>Nat.eq_of_mul_eq_mul_left dpos h
  rw [←sum_filter]
  change (∑ m∈S,w/(m:ℚ))=_
  rw [eq,sum_image inj,harmonic_eq_sum_Icc,mul_sum]
  apply sum_congr rfl
  intro k hk
  push_cast
  ring

end PP77DensePacking
end

section
/-! Uniform control of the numerator partial sums propagates a single checked budget. -/
namespace PP77DensePacking

theorem forward_budget {lo hi : ℕ} {W A : ℕ → ℝ} {H : ℝ} (loPos : 0 < lo)
    (step : ∀ k, lo ≤ k → k < hi → W (k+1)-W k = (A (k+1)-A k)/(k+1:ℝ))
    (cap : ∀ k, lo ≤ k → k ≤ hi → A k ≤ H)
    (anchor : W lo + (H-A lo)/(lo:ℝ) ≤ 1) :
    ∀ k, lo ≤ k → k ≤ hi → W k ≤ 1 := by
  have lifted (k : ℕ) (lower : lo ≤ k) (upper : k ≤ hi) : W k + (H-A k)/(k:ℝ) ≤ 1 := by
    induction k,lower using Nat.le_induction with
    | base => exact anchor
    | succ k hk ih =>
      have kp : (0:ℝ) < k := by exact_mod_cast loPos.trans_le hk
      have sp : (0:ℝ) < k+1 := by positivity
      have up : k ≤ hi := by omega
      have gain := step k hk (by omega)
      have capk := cap k hk up
      have frac : (H-A k)/(k+1:ℝ) ≤ (H-A k)/(k:ℝ) :=
        div_le_div_of_nonneg_left (by linarith) kp (by linarith)
      have eq : W (k+1) + (H-A (k+1))/(k+1:ℝ) = W k + (H-A k)/(k+1:ℝ) := by
        rw [sub_eq_iff_eq_add.mp gain]
        field_simp
        ring
      push_cast
      rw [eq]
      linarith only [frac,ih up]
  intro k lower upper
  apply (le_add_of_nonneg_right ?_).trans (lifted k lower upper)
  exact div_nonneg (sub_nonneg.mpr (cap k lower upper)) (by positivity)

end PP77DensePacking
end

section
/-! An upper bound for signed floor sums transports an individual harmonic budget to an entire range. -/
namespace PP77DensePacking
open Finset

theorem harmonic_step_one (k t : ℕ) (tp : 0 < t) (v : ℝ) :
    v/(t:ℝ)*((harmonic ((k+1)/t):ℝ)-(harmonic (k/t):ℝ)) =
      (v*(↑((k+1)/t):ℝ)-v*(↑(k/t):ℝ))/((k:ℝ)+1) := by
  by_cases dv : t ∣ k+1
  · have e := Nat.succ_div_of_dvd dv
    have mul : (((k/t:ℕ):ℝ)+1)*(t:ℝ)=(k:ℝ)+1 := by
      exact_mod_cast (e ▸ Nat.div_mul_cancel dv : (k/t+1)*t=k+1)
    rw [e,harmonic_succ]
    push_cast
    rw [←mul]
    have tr : (0:ℝ) < t := by exact_mod_cast tp
    field_simp
    ring
  · rw [Nat.succ_div_of_not_dvd dv]
    simp

end PP77DensePacking
end

section
/-! Two rational bounds for a harmonic interval, obtained by pairing its endpoints. -/
namespace PP77DensePacking
open Finset

theorem reciprocal_pair {l x y u : ℚ} (lp : 0 < l) (xl : l ≤ x) (xu : x ≤ u)
    (xy : x+y=l+u) : 4/(l+u) ≤ 1/x+1/y ∧ 1/x+1/y ≤ 1/l+1/u := by
  have xp : 0 < x := lp.trans_le xl
  have up : 0 < u := xp.trans_le xu
  have yp : 0 < y := by linarith
  have sp : 0 < l+u := by positivity
  have eq : 1/x+1/y=(l+u)/(x*y) := by field_simp; linarith
  rw [eq]
  constructor
  · apply (div_le_div_iff₀ sp (mul_pos xp yp)).mpr
    rw [←xy]
    nlinarith [sq_nonneg (x-y)]
  · have e : 1/l+1/u=(l+u)/(l*u) := by field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_left sp.le (mul_pos lp up)
    nlinarith [mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr xu), congrArg (x * ·) xy]

theorem harmonic_block {a b : ℕ} (lt : a < b) :
    2*(b-a:ℕ)/((a:ℚ)+1+b) ≤ harmonic b-harmonic a ∧
    harmonic b-harmonic a ≤ (b-a:ℕ)*((1:ℚ)/(a+1)+1/b)/2 := by
  let k := b-a
  let f (i : ℕ) : ℚ := 1/(a+i+1:ℕ)
  have ak : a+k=b := by dsimp [k]; omega
  have split : harmonic b-harmonic a = ∑ i∈range k, f i := by
    rw [←ak,harmonic,harmonic,sum_range_add]
    simp [f,one_div]
  have reflected :=  sum_range_reflect f k
  have bounds (i : ℕ) (hi : i∈range k) :
      4/((a:ℚ)+1+b) ≤ f i+f (k-1-i) ∧ f i+f (k-1-i) ≤ 1/((a:ℚ)+1)+1/b := by
    have lower := mem_range.mp hi
    have eq : (a+i+1)+(a+(k-1-i)+1)=(a+1)+b := by omega
    dsimp [f]
    apply reciprocal_pair
    · positivity
    · exact_mod_cast (by omega : a+1 ≤ a+i+1)
    · exact_mod_cast (by omega : a+i+1 ≤ b)
    · exact_mod_cast eq
  have lo := sum_le_sum (fun i hi => (bounds i hi).1)
  have hi := sum_le_sum (fun i hi => (bounds i hi).2)
  simp only [sum_add_distrib,reflected,sum_const,card_range,nsmul_eq_mul] at lo hi
  rw [split]
  change 2*(k:ℚ)/_ ≤ _ ∧ _ ≤ (k:ℚ)*_/2
  have fact : (k:ℚ)*(4/((a:ℚ)+1+b)) = 2*(2*k/((a:ℚ)+1+b)) := by ring
  rw [fact] at lo
  constructor <;> linarith

end PP77DensePacking
end

section
namespace PP77DensePacket
abbrev Entry := ℕ × ℕ
def value (x : ℕ) (es : List Entry) : ℕ := (es.map (fun e => e.2*(x/e.1))).sum
def valid (es : List Entry) : Prop := ∀ e∈es, 0 < e.1 ∧ e.1 < 2^23
end PP77DensePacket
end

section
namespace PP77DenseDiff
open Finset PP77DensePacking
abbrev Signed := ℕ × ℤ
def sumBy (f : ℕ → ℚ) (xs : List Signed) : ℚ := (xs.map (fun x => (x.2:ℚ)*f x.1)).sum
abbrev Raw := ℕ × Signed
def tick (e : Raw) : Signed := (e.1*e.2.1,(e.1:ℤ)*e.2.2)
def item (e : Raw) (q g : ℕ) : ℤ := if e.1 ≤ q ∧ e.2.1 ∣ g then e.2.2 else 0
def subtotal (es : List Raw) (q g : ℕ) : ℤ := (es.map (fun e => item e q g)).sum
theorem subtotal_gcd {P : ℕ} (es : List Raw) (q m : ℕ) (dv : ∀ e∈es, e.2.1∣P) :
    subtotal es q (m.gcd P)=subtotal es q m := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp [item,Nat.dvd_gcd_iff,dv e he]
theorem sum_indicators (n : ℕ) (es : List Raw) (pos : ∀ e∈es, 0 < e.1 ∧ 0 < e.2.1) :
    (∑ m∈Icc 1 n,(subtotal es (n/m) m:ℚ)/m) =
      sumBy (fun t=>harmonic (n/t)/t) (es.map tick) := by
  induction es with
  | nil => simp [subtotal,sumBy]
  | cons e es ih =>
    have ep := pos e List.mem_cons_self
    have a := one_jump (n:=n) ep.1 ep.2 (e.2.2:ℚ)
    have one : (∑ m∈Icc 1 n,(item e (n/m) m:ℚ)/m) =
        ((tick e).2:ℚ)*(harmonic (n/(tick e).1)/(tick e).1) := by
      calc
        _ = ∑ m∈Icc 1 n, if e.1 ≤ n/m ∧ e.2.1∣m then (e.2.2:ℚ)/m else 0 := by
          apply sum_congr rfl
          intro m hm
          unfold item
          split_ifs <;> simp
        _ = _ := a.trans (by
          dsimp [tick]
          push_cast
          have jp : (e.1:ℚ) ≠ 0 := by exact_mod_cast ep.1.ne'
          field_simp
          <;> ring)
    have tail := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    simp only [subtotal,List.map_cons,List.sum_cons,Int.cast_add,add_div,sum_add_distrib] at tail ⊢
    rw [one,tail]
    rfl
end PP77DenseDiff
end

section
/-! Certified fixed-point lower and upper evaluations of harmonic numbers on an increasing grid. -/
namespace PP77DenseMesh
open PP77DensePacking
abbrev scale : ℕ := 100000000000000

def up (a b : ℕ) : ℕ := (a+b-1)/b

theorem round_up (a b : ℕ) (bp : 0 < b) : (a:ℚ)/b ≤ (up a b:ℚ) := by
  apply (div_le_iff₀ (show (0:ℚ)<b by exact_mod_cast bp)).mpr
  have h := Nat.lt_mul_div_succ (a+b-1) bp
  rw [Nat.mul_succ,Nat.mul_comm b ((a+b-1)/b)] at h
  exact_mod_cast (show a ≤ up a b*b by unfold up;omega)

theorem round_down (a b : ℕ) (bp : 0 < b) : ((a/b:ℕ):ℚ) ≤ (a:ℚ)/b := by
  apply (le_div_iff₀ (show (0:ℚ)<b by exact_mod_cast bp)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

structure MeshPoint where
  atN : ℕ
  low : ℕ
  high : ℕ

def bracket (p : MeshPoint) : Prop :=
  (p.low:ℚ) ≤ scale * harmonic p.atN ∧ scale * harmonic p.atN ≤ (p.high:ℚ)

def origin : MeshPoint := ⟨0,0,0⟩
theorem origin_ok : bracket origin := by simp [bracket,origin]

def shift (p : MeshPoint) (b : ℕ) : MeshPoint :=
  let a := p.atN
  let delta := b-a
  ⟨b, p.low + scale*(2*delta)/(a+1+b), p.high + up (scale*delta*(a+1+b)) (2*(a+1)*b)⟩

theorem shift_ok {p : MeshPoint} (ok : bracket p) {b : ℕ} (lt : p.atN < b) : bracket (shift p b) := by
  let a := p.atN
  have e := harmonic_block lt
  have sc : (0:ℚ) ≤ scale := by norm_num
  have ra : (0:ℚ) < (a:ℚ)+1 := by positivity
  have bz : 0 < b := by omega
  have rb : (0:ℚ) < b := by exact_mod_cast bz
  have dl := round_down (scale*(2*(b-a))) (a+1+b) (by omega)
  have du := round_up (scale*(b-a)*(a+1+b)) (2*(a+1)*b) (by positivity)
  have ml := mul_le_mul_of_nonneg_left e.1 sc
  have mu := mul_le_mul_of_nonneg_left e.2 sc
  have eq : (scale:ℚ)*(b-a:ℕ)*((a:ℚ)+1+b)/(2*(a+1)*b) =
      scale*((b-a:ℕ)*((1:ℚ)/(a+1)+1/b)/2) := by field_simp; ring
  have e2 : (scale:ℚ)*(2*(b-a:ℕ))/((a:ℚ)+1+b) = scale*(2*(b-a:ℕ)/((a:ℚ)+1+b)) := by ring
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one, Nat.cast_ofNat] at dl du
  norm_num only [scale,Nat.cast_ofNat] at eq e2
  rw [eq] at du
  rw [e2] at dl
  change (p.low:ℚ) ≤ (scale:ℚ)*harmonic a ∧ (scale:ℚ)*harmonic a ≤ p.high at ok
  change _ ≤ (scale:ℚ)*harmonic b ∧ (scale:ℚ)*harmonic b ≤ _
  change scale*((2*(b-a:ℕ))/((a:ℚ)+1+b)) ≤ _ at ml
  change _ ≤ scale*((b-a:ℕ)*((1:ℚ)/(a+1)+1/b)/2) at mu
  simp only [shift,Nat.cast_add]
  dsimp [a] at *
  norm_num only [scale,Nat.cast_ofNat] at *
  constructor <;> linarith only [dl,du,ml,mu,ok.1,ok.2]

def forward : ℕ → MeshPoint → ℕ → MeshPoint
  | 0,p,b => if p.atN < b then shift p b else p
  | fuel+1,p,b =>
    if p.atN < b then
      let c := min b (p.atN+max 1 (p.atN/600))
      forward fuel (shift p c) b
    else p

theorem forward_ok (fuel : ℕ) (p : MeshPoint) (b : ℕ) (ok : bracket p) (h : p.atN ≤ b) :
    bracket (forward fuel p b) ∧ (forward fuel p b).atN=b := by
  induction fuel generalizing p with
  | zero =>
    rw [forward]
    split_ifs with lt
    · exact ⟨shift_ok ok lt,rfl⟩
    · exact ⟨ok,by omega⟩
  | succ fuel ih =>
    rw [forward]
    split_ifs with lt
    · apply ih
      · exact shift_ok ok (by omega)
      · change min _ _ ≤ b
        exact min_le_left _ _
    · exact ⟨ok,by omega⟩

end PP77DenseMesh
end

section
/-! Certified one-sided approximations of the signed harmonic sum at a specified anchor. -/
namespace PP77DenseMesh
open PP77DensePacket

structure Account where
  point : MeshPoint
  low : ℕ
  high : ℕ

def reach (p : MeshPoint) (b : ℕ) : MeshPoint :=
  forward 2800 (if p.atN ≤ b then p else origin) b

theorem reach_ok (p : MeshPoint) (b : ℕ) (h : bracket p) :
    bracket (reach p b) ∧ (reach p b).atN=b := by
  unfold reach
  split_ifs with lo
  · exact forward_ok _ _ _ h lo
  · exact forward_ok _ _ _ origin_ok (Nat.zero_le _)

def charge (n : ℕ) (e : Entry) (a : Account) : Account :=
  let p := reach a.point (n/e.1)
  ⟨p,a.low+e.2*p.low/e.1,a.high+up (e.2*p.high) e.1⟩

def bill (n : ℕ) (es : List Entry) := es.foldr (charge n) ⟨origin,0,0⟩

def total (n : ℕ) (es : List Entry) : ℚ :=
  (es.map (fun e => (e.2:ℚ)/e.1*harmonic (n/e.1))).sum

theorem single_bound {p : MeshPoint} (h : bracket p) (c t : ℕ) (tp : 0 < t) :
    ((c*p.low/t:ℕ):ℚ) ≤ scale*(c/t*harmonic p.atN : ℚ) ∧
      scale*(c/t*harmonic p.atN : ℚ) ≤ (up (c*p.high) t:ℚ) := by
  have t0 : (0:ℚ) ≤ t := by positivity
  have c0 : (0:ℚ) ≤ c := by positivity
  have l := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 c0) t0
  have u := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 c0) t0
  have l' := round_down (c*p.low) t tp
  have u' := round_up (c*p.high) t tp
  push_cast only [Nat.cast_mul] at l' u'
  have eq : (c:ℚ)*(scale*harmonic p.atN)/t = scale*(c/t*harmonic p.atN : ℚ) := by ring
  rw [←eq]
  exact ⟨l'.trans l,u.trans u'⟩

theorem bill_bound (n : ℕ) (es : List Entry) (ok : valid es) :
    bracket (bill n es).point ∧ ((bill n es).low:ℚ) ≤ scale*total n es ∧
      scale*total n es ≤ ((bill n es).high:ℚ) := by
  induction es with
  | nil => simpa [bill,total] using origin_ok
  | cons e es ih =>
    have h := ih (fun f hf => ok f (List.mem_cons_of_mem _ hf))
    obtain ⟨pp,atp⟩ := reach_ok (bill n es).point (n/e.1) h.1
    have atom := single_bound pp e.2 e.1 (ok e List.mem_cons_self).1
    rw [atp] at atom
    change bracket (reach (bill n es).point (n/e.1)) ∧ _ ∧ _
    refine ⟨pp,?_⟩
    change (( (bill n es).low+e.2*(reach (bill n es).point (n/e.1)).low/e.1 : ℕ):ℚ) ≤
      scale*((e.2:ℚ)/e.1*harmonic (n/e.1)+total n es) ∧
      scale*((e.2:ℚ)/e.1*harmonic (n/e.1)+total n es) ≤
      (((bill n es).high+up (e.2*(reach (bill n es).point (n/e.1)).high) e.1:ℕ):ℚ)
    rw [mul_add]
    push_cast only [Nat.cast_add]
    exact ⟨by simpa only [add_comm] using add_le_add atom.1 h.2.1,
      by simpa only [add_comm] using add_le_add atom.2 h.2.2⟩

end PP77DenseMesh
end

section
namespace PP77DenseBudget
open PP77DenseMesh PP77DensePacket PP77DensePacking
def rate (es : List Entry) : ℚ := (es.map (fun e => (e.2:ℚ)/e.1)).sum
theorem floor_list (n : ℕ) (es : List Entry) (ok : valid es) :
    (value n es:ℚ) ≤ (n:ℚ)*rate es ∧
      (n:ℚ)*rate es ≤ (value n es:ℚ)+((es.map Prod.snd).sum:ℕ) := by
  induction es with
  | nil => simp [value,rate]
  | cons e es ih =>
    have h := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have tp := (ok e List.mem_cons_self).1
    have tr : (0:ℚ) < e.1 := by exact_mod_cast tp
    have l : ((n/e.1:ℕ):ℚ) ≤ (n:ℚ)/e.1 := round_down _ _ tp
    have u : (n:ℚ)/e.1 ≤ ((n/e.1:ℕ):ℚ)+1 := by
      apply (div_le_iff₀ tr).mpr
      exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ n tp).le : n ≤ (n/e.1+1)*e.1)
    have ml := mul_le_mul_of_nonneg_left l (show (0:ℚ) ≤ e.2 by positivity)
    have mu := mul_le_mul_of_nonneg_left u (show (0:ℚ) ≤ e.2 by positivity)
    change (↑(e.2*(n/e.1)+value n es):ℚ) ≤ n*((e.2:ℚ)/e.1+rate es) ∧
      n*((e.2:ℚ)/e.1+rate es) ≤ (↑(e.2*(n/e.1)+value n es):ℚ)+↑(e.2+(es.map Prod.snd).sum)
    push_cast only [Nat.cast_add,Nat.cast_mul]
    rw [mul_add]
    have eq : (n:ℚ)*(e.2/e.1)=(e.2:ℚ)*(n/e.1) := by ring
    rw [eq]
    constructor <;> linarith only [ml,mu,h.1,h.2]

theorem upper_from_rates (P N : List Entry) (n v : ℕ) (hp : valid P) (hn : valid N)
    (r : rate P=rate N) (size : (N.map Prod.snd).sum=v) :
    (value n P:ℤ)-value n N ≤ v := by
  have p := (floor_list n P hp).1
  have h := (floor_list n N hn).2
  rw [r] at p
  rw [size] at h
  have s := p.trans h
  have q : (value n P:ℚ)-(value n N:ℚ) ≤ v := by linarith only [s]
  exact_mod_cast q
theorem change_list (k : ℕ) (es : List Entry) (h : valid es) :
    (total (k+1) es:ℝ)-(total k es:ℝ) =
      ((value (k+1) es:ℝ)-(value k es:ℝ))/(k+1:ℝ) := by
  induction es with
  | nil => simp [total,value]
  | cons e es ih =>
    have prev := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    have atom := harmonic_step_one k e.1 (h e List.mem_cons_self).1 (e.2:ℝ)
    change (((e.2:ℚ)/e.1*harmonic ((k+1)/e.1)+total (k+1) es:ℚ):ℝ) -
        (((e.2:ℚ)/e.1*harmonic (k/e.1)+total k es:ℚ):ℝ) =
      ((↑(e.2*((k+1)/e.1)+value (k+1) es):ℝ)-(↑(e.2*(k/e.1)+value k es):ℝ))/_
    push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Nat.cast_add,Nat.cast_mul]
    linear_combination prev+atom
end PP77DenseBudget
end

section
/-! A covering certificate in the presence of a distinguished small denominator. -/
namespace PP77Fixed
open Finset PP77DenseDiff PP77DensePacking PP77DenseMesh PP77DensePacket PP77DenseBudget
abbrev D : ℕ := 1000000000
structure Data where
  a : ℕ
  modulus : ℕ
  raw : List Raw

def weights (c : Data) (q g : ℕ) : ℕ := (subtotal c.raw q g).toNat
def feasible (a g q : ℕ) : Bool :=
  (List.range q).all (fun i => decide (¬a∣g*(i+1)))
def coverSum (c : Data) (q g : ℕ) : ℚ :=
  ∑ i∈Icc 1 q, (weights c (q/i) ((g*i).gcd c.modulus):ℚ)/i

def dataCheck (c : Data) : Bool :=
  decide (2 ≤ c.a ∧ c.a ≤ 28 ∧ 0 < c.modulus) &&
  c.raw.all (fun e => decide (0 < e.1 ∧ e.1 ≤ c.a ∧ 0 < e.2.1 ∧ e.2.1 ∣ c.modulus ∧ e.1*e.2.1 < 2^23)) &&
  (List.range (c.a+1)).all (fun q => (List.range (c.modulus+1)).all (fun g =>
    if 0 < g ∧ g ∣ c.modulus then
      decide (0 ≤ subtotal c.raw q g) && (if q≠0 ∧ feasible c.a g q=true then decide ((D:ℚ) ≤ coverSum c q g) else true)
    else true))

structure Sound (c : Data) : Prop where
  sizes : 2 ≤ c.a ∧ c.a ≤ 28 ∧ 0 < c.modulus
  raw_pos : ∀ e∈c.raw, 0 < e.1 ∧ e.1 ≤ c.a ∧ 0 < e.2.1 ∧ e.2.1∣c.modulus ∧ e.1*e.2.1 < 2^23
  nonneg : ∀ q g, g∣c.modulus → 0 ≤ subtotal c.raw q g
  row : ∀ q g, 0 < q → q ≤ c.a → g∣c.modulus → feasible c.a g q=true → (D:ℚ) ≤ coverSum c q g

theorem data_sound {c : Data} (h : dataCheck c = true) : Sound c := by
  simp only [dataCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨size,raw⟩,all⟩ := h
  have positive (e : Raw) (he : e∈c.raw) := of_decide_eq_true (List.all_eq_true.mp raw e he)
  have test (q g : ℕ) (qle : q ≤ c.a) (dg : g∣c.modulus) := by
    have qmem := List.mem_range.mpr (Nat.lt_succ_of_le qle)
    have gmem := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd size.2.2 dg))
    have eq := List.all_eq_true.mp (List.all_eq_true.mp all q qmem) g gmem
    have gp := Nat.pos_of_dvd_of_pos dg size.2.2
    simp only [show (0 < g ∧ g∣c.modulus) by exact ⟨gp,dg⟩,true_and,and_true,if_true,Bool.and_eq_true,decide_eq_true_eq] at eq
    exact eq
  refine ⟨size,positive,?_,?_⟩
  · intro q g dg
    have e : subtotal c.raw q g=subtotal c.raw (min q c.a) g := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have le := (positive x hx).2.1
      simp [item,le_min_iff,le]
    rw [e]
    exact (test _ g (min_le_right _ _) dg).1
  · intro q g qp qle dg compat
    have eh := (test q g qle dg).2
    simpa [Nat.ne_of_gt qp,compat] using eh

def positiveEntries (c : Data) : List Entry :=
  (c.raw.map tick).map (fun x => (x.1,x.2.toNat))
def negativeEntries (c : Data) : List Entry :=
  (c.raw.map tick).map (fun x => (x.1,(-x.2).toNat))
def cost (c : Data) (n : ℕ) : ℚ := total n (positiveEntries c)-total n (negativeEntries c)
def count (c : Data) (n : ℕ) : ℤ :=
  (value n (positiveEntries c):ℤ)-value n (negativeEntries c)

theorem entries_valid {c : Data} (s : Sound c) :
    valid (positiveEntries c) ∧ valid (negativeEntries c) := by
  constructor <;> intro e he
  all_goals
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have h := s.raw_pos v hv
    exact ⟨Nat.mul_pos h.1 h.2.2.1,h.2.2.2.2⟩

theorem split_weight (xs : List Signed) (n : ℕ) :
    sumBy (fun t=>harmonic (n/t)/t) xs =
      total n (xs.map (fun e => (e.1,e.2.toNat))) -
      total n (xs.map (fun e => (e.1,(-e.2).toNat))) := by
  induction xs with
  | nil => simp [sumBy,total]
  | cons e es ih =>
    change (e.2:ℚ)*(harmonic (n/e.1)/e.1)+sumBy (fun t=>harmonic (n/t)/t) es =
      ((e.2.toNat:ℚ)/e.1*harmonic (n/e.1)+total n (es.map (fun x => (x.1,x.2.toNat)))) -
      (((-e.2).toNat:ℚ)/e.1*harmonic (n/e.1)+total n (es.map (fun x => (x.1,(-x.2).toNat))))
    rw [ih]
    have z : (e.2:ℚ)=(e.2.toNat:ℚ)-((-e.2).toNat:ℚ) := by exact_mod_cast (show e.2=(e.2.toNat:ℤ)-((-e.2).toNat:ℤ) by omega)
    rw [z]
    ring

theorem total_cost {c : Data} (s : Sound c) (n : ℕ) :
    (∑ m∈Icc 1 n,mass (weights c) c.modulus n m)=cost c n := by
  have eq (m : ℕ) : mass (weights c) c.modulus n m=(subtotal c.raw (n/m) m:ℚ)/m := by
    have cast := Int.toNat_of_nonneg (s.nonneg (n/m) _ (Nat.gcd_dvd_right m c.modulus))
    unfold mass weights
    rw [←subtotal_gcd (P:=c.modulus) c.raw (n/m) m (fun e he => (s.raw_pos e he).2.2.2.1)]
    have eqc : ((subtotal c.raw (n/m) (m.gcd c.modulus)).toNat:ℚ)=(subtotal c.raw (n/m) (m.gcd c.modulus):ℚ) := by exact_mod_cast cast
    exact congrArg (fun z : ℚ => z/m) eqc
  calc
    _ = ∑ m∈Icc 1 n, (subtotal c.raw (n/m) m:ℚ)/m := sum_congr rfl (fun m _ => eq m)
    _ = _ := (sum_indicators n c.raw (fun e he => ⟨(s.raw_pos e he).1,(s.raw_pos e he).2.2.1⟩)).trans (split_weight _ _)

end PP77Fixed
end

section
/-! Charge each remaining member to its own admissible multiples. -/
namespace PP77Fixed
open PP77DensePacking Finset
theorem member_cover {n P D : ℕ} {A : Finset ℕ} {coef : ℕ → ℕ → ℕ}
    (ad : Erdos542.IsLcmFree n A) (row : ∀ a∈A, (D:ℚ) ≤ ∑ j∈Icc 1 (n/a), (coef ((n/a)/j) (((a.gcd P)*j).gcd P):ℚ)/j) :
    ∑ a∈A,(D:ℚ)/a ≤ ∑ m∈Icc 1 n,mass coef P n m := by
  classical
  have nonneg (m : ℕ) : 0 ≤ mass coef P n m := by unfold mass;positivity
  have bound (a : ℕ) (ha : a∈A) :
      (D:ℚ)/a ≤ ∑ m∈(Icc 1 n).filter (a∣·),mass coef P n m := by
    have limits := mem_Icc.mp (ad.1 ha)
    have pa : 0<a := limits.1
    let q := n/a
    have tmp := div_le_div_of_nonneg_right (row a ha) (show 0≤(a:ℚ) by positivity)
    have core (j : ℕ) (hj : j∈Icc 1 q) :
        mass coef P n (a*j) = ((coef (q/j) (((a.gcd P)*j).gcd P):ℚ)/j)/a := by
      rw [mass,←Nat.div_div_eq_div_mul,divisor_class a j P]
      dsimp [q]
      push_cast
      ring
    have inj : Set.InjOn (fun j:ℕ=>a*j) (Icc 1 q : Finset ℕ) :=
      fun _ _ _ _ e=>Nat.eq_of_mul_eq_mul_left pa e
    have sub : ((Icc 1 q).image (fun j=>a*j)) ⊆ (Icc 1 n).filter (a∣·) := by
      rintro m hm
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hm
      have bounds:=mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pa bounds.1,
          (Nat.mul_le_mul_left a bounds.2).trans (Nat.mul_div_le n a)⟩,dvd_mul_right _ _⟩
    calc
      _ ≤ (∑ j∈Icc 1 q,(coef (q/j) (((a.gcd P)*j).gcd P):ℚ)/j)/a := tmp
      _ = ∑ m∈(Icc 1 q).image (fun j=>a*j),mass coef P n m := by
        rw [sum_image inj,Finset.sum_div]
        exact sum_congr rfl fun j hj=>(core j hj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun m _ _=>nonneg m)
  calc
    _ ≤ ∑ a∈A, ∑ m∈Icc 1 n, if a∣m then mass coef P n m else 0 :=
      sum_le_sum fun a ha=>by simpa only [Finset.sum_filter] using bound a ha
    _ = _ := Finset.sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro m hm
      have card : (A.filter (·∣m)).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨atA,da⟩:=mem_filter.mp ha
        obtain ⟨btA,db⟩:=mem_filter.mp hb
        by_contra ne
        have gt:=ad.2 atA btA ne
        have lim:=Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd da db)
        have := (mem_Icc.mp hm).2
        omega
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (nonneg m) (by exact_mod_cast card)


theorem fixed_member {c : Data} (s : Sound c) {n : ℕ} {A : Finset ℕ}
    (ad : Erdos542.IsLcmFree n A) (mem : c.a∈A) :
    ∑ b∈A.erase c.a,(D:ℚ)/b ≤ cost c n := by
  let B := A.erase c.a
  have sub : B⊆A := erase_subset _ _
  have free : Erdos542.IsLcmFree n B := ⟨fun b hb=>ad.1 (sub hb),
    fun a ha b hb h=>ad.2 (sub ha) (sub hb) h⟩
  have condition (b : ℕ) (hb : b∈B) : (D:ℚ) ≤ coverSum c (n/b) (b.gcd c.modulus) := by
    obtain ⟨ne,inA⟩:=mem_erase.mp hb
    have lim := mem_Icc.mp (ad.1 inA)
    have sep := ad.2 mem inA ne.symm
    have bp : 0 < b := lim.1
    have qp : 0 < n/b := Nat.div_pos lim.2 bp
    have top : n/b < c.a := by
      apply (Nat.div_lt_iff_lt_mul bp).mpr
      exact sep.trans_le (Nat.le_of_dvd (Nat.mul_pos (by have := s.sizes.1;omega) bp)
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
    apply s.row (n/b) (b.gcd c.modulus) qp top.le (Nat.gcd_dvd_right _ _)
    apply List.all_eq_true.mpr
    intro i hi
    apply decide_eq_true
    intro dv
    have li : i+1 ≤ n/b := List.mem_range.mp hi
    have dd : c.a∣b*(i+1) := dv.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (dvd_refl _))
    have pos := Nat.mul_pos bp (Nat.succ_pos i)
    have small := (Nat.mul_le_mul_left b li).trans (Nat.mul_div_le _ _)
    exact (not_le_of_gt sep) ((Nat.le_of_dvd pos (Nat.lcm_dvd dd (dvd_mul_right _ _))).trans small)
  exact (member_cover (P:=c.modulus) (D:=D) (coef:=weights c) free condition).trans_eq (total_cost s n)

end PP77Fixed
end

section
/-! A single anchor and the total possible negative jump mass bound every larger threshold. -/
namespace PP77Fixed
open PP77DensePacket PP77DensePacking PP77DenseMesh PP77DenseBudget

def limit (c : Data) : ℕ := D-up D c.a
def cap (c : Data) : ℕ := ((negativeEntries c).map Prod.snd).sum

/-- Two zero-weight terms split the initial harmonic interval before evaluating the anchor. -/
def padded (es : List Entry) : List Entry := es ++ [(25,0),(250,0)]

theorem padded_bill (es : List Entry) (h : valid es) :
    ((bill 250001 (padded es)).low:ℚ) ≤ scale*total 250001 es ∧
    scale*total 250001 es ≤ ((bill 250001 (padded es)).high:ℚ) := by
  have good : valid (padded es) := by
    intro e he
    rcases List.mem_append.mp he with mem | mem
    · exact h e mem
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> decide
  have pad_eq (n : ℕ) : total n (padded es)=total n es := by
    simp only [padded,total,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Nat.cast_zero,zero_div,zero_mul,add_zero]
  simpa only [pad_eq] using (bill_bound 250001 (padded es) good).2

def costCheck (c : Data) : Bool :=
  let N := negativeEntries c
  let P := positiveEntries c
  let lo := (bill 250001 (padded N)).low
  let hi := (bill 250001 (padded P)).high
  decide (up D c.a ≤ D ∧ rate P=rate N ∧
   (250001:ℤ)*((hi:ℤ)-lo)+(scale:ℤ)*((cap c:ℤ)-count c 250001) ≤ 250001*scale*(limit c:ℤ))

theorem budget_algebra {n H hi lo L : ℕ} {A : ℤ} {P N : ℚ} (np : 0 < n)
    (hu : (scale:ℚ)*P ≤ hi) (hl : (lo:ℚ) ≤ (scale:ℚ)*N)
    (hz : (n:ℤ)*((hi:ℤ)-lo)+(scale:ℤ)*((H:ℤ)-A) ≤ n*scale*(L:ℤ)) :
    P-N+((H:ℚ)-(A:ℚ))/n ≤ L := by
  have hq : (n:ℚ)*((hi:ℚ)-lo)+(scale:ℚ)*((H:ℚ)-A) ≤ n*scale*(L:ℚ) := by exact_mod_cast hz
  have u : (scale:ℚ)*(P-N) ≤ (hi:ℚ)-lo := by rw [mul_sub]; exact sub_le_sub hu hl
  have scaled := mul_le_mul_of_nonneg_left u (show (0:ℚ) ≤ n by positivity)
  have ns : (0:ℚ) < n := by exact_mod_cast np
  have eq : P-N+((H:ℚ)-A)/n=((P-N)*n+(H-A))/n := by field_simp
  rw [eq]
  apply (div_le_iff₀ ns).mpr
  norm_num only [scale,Nat.cast_ofNat] at hq scaled
  linarith only [hq,scaled]

theorem bounded_cost {c : Data} (s : Sound c) (ck : costCheck c=true) {n : ℕ} (lo : 250001 ≤ n) :
    cost c n ≤ limit c ∧ up D c.a ≤ D := by
  have data := of_decide_eq_true ck
  have good := entries_valid s
  have ceiling (k : ℕ) : count c k ≤ cap c :=
    upper_from_rates _ _ k _ good.1 good.2 data.2.1 rfl
  have anchor : cost c 250001+((cap c:ℚ)-(count c 250001:ℚ))/250001 ≤ limit c :=
    budget_algebra (n:=250001) (by decide) (padded_bill _ good.1).2
      (padded_bill _ good.2).1 data.2.2
  have ac : (cost c 250001:ℝ)+((cap c:ℝ)-(count c 250001:ℝ))/250001 ≤ limit c := by exact_mod_cast anchor
  have steps (k : ℕ) : (cost c (k+1):ℝ)-(cost c k:ℝ) =
      ((count c (k+1):ℝ)-(count c k:ℝ))/(k+1:ℝ) := by
    unfold cost count
    push_cast only [Rat.cast_sub,Int.cast_sub,Int.cast_natCast]
    linear_combination change_list k _ good.1 - change_list k _ good.2
  have shifted (k : ℕ) (_ : 250001 ≤ k) (_ : k < n) :
      (((cost c (k+1):ℝ)-limit c)+1)-(((cost c k:ℝ)-limit c)+1) =
        ((count c (k+1):ℝ)-(count c k:ℝ))/(k+1:ℝ) := by linarith only [steps k]
  have base : ((cost c 250001:ℝ)-limit c)+1+((cap c:ℝ)-(count c 250001:ℝ))/250001 ≤ 1 := by linarith only [ac]
  have out := forward_budget (lo:=250001) (hi:=n) (H:=(cap c:ℝ)) (A:=fun k=>(count c k:ℝ))
    (W:=fun k=>(cost c k:ℝ)-limit c+1) (by decide) shifted
    (fun k _ _ => by exact_mod_cast ceiling k) base n lo le_rfl
  have fact : (cost c n:ℝ) ≤ limit c := by linarith only [out]
  exact ⟨by exact_mod_cast fact,data.1⟩

end PP77Fixed
end

section
namespace PP77Fixed
open Finset PP77DenseMesh

theorem case_bound {c : Data} (s : Sound c) (ck : costCheck c=true)
    {n : ℕ} {A : Finset ℕ} (hn : 250000 < n) (ad : Erdos542.IsLcmFree n A) (ha : c.a∈A) :
    (∑ b∈A,(1:ℝ)/b) ≤ 1 := by
  have bound := bounded_cost s ck (n:=n) hn
  have erased := (fixed_member s ad ha).trans bound.1
  have positive : 0 < c.a := by have := s.sizes.1; omega
  have member := round_up D c.a positive
  have total : limit c+up D c.a=D := Nat.sub_add_cancel bound.2
  have budget : (∑ b∈A,(D:ℚ)/b) ≤ D := by
    rw [←sum_erase_add _ (fun b : ℕ => (D:ℚ)/b) ha]
    simpa only [←Nat.cast_add,total] using add_le_add erased member
  have scale : (D:ℚ)*(∑ b∈A,(1:ℚ)/b)=∑ b∈A,(D:ℚ)/b := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [←scale] at budget
  norm_num only [D,Nat.cast_ofNat] at budget
  have rational : (∑ b∈A,(1:ℚ)/b) ≤ 1 := by linarith only [budget]
  have real : ((∑ b∈A,(1:ℚ)/b : ℚ):ℝ) ≤ ((1:ℚ):ℝ) := Rat.cast_le.mpr rational
  simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using real
end PP77Fixed
end

section
namespace PP77Fixed

def c2 : Data := ⟨2,2,[
  (1,1,1000000201), (1,2,-1000000201), (2,1,-1000000201), (2,2,1000000201)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows2 : dataCheck c2=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget2 : costCheck c2=true := by decide +kernel

def c3 : Data := ⟨3,3,[
  (1,1,1000000201), (2,1,-500000100), (1,3,-1000000201), (3,1,-500000101), (2,3,500000100),
  (3,3,500000101)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows3 : dataCheck c3=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget3 : costCheck c3=true := by decide +kernel

def c4 : Data := ⟨4,4,[
  (1,1,1000000201), (2,1,-500000100), (3,1,-333333399), (1,4,-1000000201), (2,2,-500000101),
  (4,1,-166666702), (3,2,333333399), (2,4,1000000201), (4,2,166666702)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows4 : dataCheck c4=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget4 : costCheck c4=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c5 : Data := ⟨5,5,[
  (1,1,1000000201), (2,1,-500000100), (3,1,-333333399), (1,5,-1000000201), (5,1,-166666702),
  (2,5,500000100), (3,5,333333399), (5,5,166666702)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows5 : dataCheck c5=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget5 : costCheck c5=true := by decide +kernel

def c6 : Data := ⟨6,6,[
  (1,1,1000000201), (2,1,-500000100), (3,1,-333333399), (5,1,-166666702), (1,6,-1000000201),
  (2,3,-500000101), (3,2,-166666702), (3,3,333333399), (5,2,166666702), (2,6,1000000201),
  (5,3,166666702), (3,6,166666702), (5,6,-166666702)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows6 : dataCheck c6=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget6 : costCheck c6=true := by decide +kernel

def c7 : Data := ⟨7,14,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (2,2,-333333400),
  (4,1,166666702), (5,1,-166666702), (6,1,133333361), (1,7,-1000000201), (7,1,-133333361),
  (4,2,-111111134), (5,2,111111134), (6,2,-66666679), (1,14,-333333400), (2,7,666666800),
  (7,2,66666679), (3,7,333333401), (2,14,333333400), (4,7,-166666702), (5,7,166666702),
  (6,7,-133333361), (7,7,133333361), (4,14,111111134), (5,14,-111111134), (6,14,66666679),
  (7,14,-66666679)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows7 : dataCheck c7=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget7 : costCheck c7=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c8 : Data := ⟨8,8,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (1,4,-333333400),
  (2,2,-166666700), (4,1,166666702), (5,1,-166666702), (3,2,-111111132), (6,1,188888928),
  (7,1,-142857171), (1,8,-1000000201), (2,4,-166666701), (4,2,-222222270), (8,1,-46031757),
  (5,2,166666702), (3,4,444444533), (6,2,-188888928), (7,2,142857171), (2,8,1000000201),
  (4,4,55555568), (8,2,46031757)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows8 : dataCheck c8=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget8 : costCheck c8=true := by decide +kernel

def c9 : Data := ⟨9,9,[
  (1,1,1000000201), (2,1,-500000100), (3,1,-333333399), (5,1,-166666702), (6,1,133333361),
  (7,1,-133333361), (1,9,-1000000201), (3,3,-166666702), (5,3,166666702), (2,9,500000100),
  (6,3,-133333361), (7,3,133333361), (3,9,500000101)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows9 : dataCheck c9=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget9 : costCheck c9=true := by decide +kernel

def c10 : Data := ⟨10,10,[
  (1,1,1000000201), (1,2,200000040), (2,1,-600000120), (3,1,-333333399), (2,2,-200000040),
  (4,1,100000020), (5,1,-166666702), (3,2,-66666682), (6,1,166666702), (7,1,-142857172),
  (4,2,1), (1,10,-1200000241), (2,5,-400000081), (5,2,66666681), (10,1,-23809530),
  (6,2,-166666702), (7,2,142857172), (3,5,333333399), (2,10,1200000241), (4,5,-100000020),
  (10,2,23809530), (5,5,166666702), (3,10,66666682), (6,5,-166666702), (7,5,142857172),
  (4,10,-1), (5,10,-66666681), (10,5,23809530), (6,10,166666702), (7,10,-142857172),
  (10,10,-23809530)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows10 : dataCheck c10=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget10 : costCheck c10=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c11 : Data := ⟨11,22,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (2,2,-333333400),
  (4,1,166666702), (5,1,-166666702), (6,1,133333361), (7,1,-133333361), (4,2,-111111134),
  (8,1,46031757), (5,2,111111134), (10,1,27777783), (1,11,-1000000201), (11,1,-73809540),
  (6,2,-66666679), (7,2,66666679), (8,2,-46031757), (10,2,-27777783), (1,22,-333333400),
  (2,11,666666800), (11,2,73809540), (3,11,333333401), (2,22,333333400), (4,11,-166666702),
  (5,11,166666702), (6,11,-133333361), (7,11,133333361), (4,22,111111134), (8,11,-46031757),
  (5,22,-111111134), (10,11,-27777783), (11,11,73809540), (6,22,66666679), (7,22,-66666679),
  (8,22,46031757), (10,22,27777783), (11,22,-73809540)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows11 : dataCheck c11=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget11 : costCheck c11=true := by decide +kernel

def c12 : Data := ⟨12,12,[
  (1,1,1000000201), (2,1,-500000100), (3,1,-333333399), (5,1,-166666702), (1,6,333333400),
  (2,3,-166666700), (3,2,-19047623), (6,1,142857173), (7,1,-142857173), (4,2,-92063511),
  (8,1,46031757), (3,3,-2), (5,2,111111134), (10,1,27777783), (11,1,-73809540),
  (1,12,-1333333601), (2,6,-666666801), (3,4,-147619079), (6,2,-142857173), (7,2,142857173),
  (5,3,166666702), (4,4,92063511), (8,2,-46031757), (3,6,352381024), (6,3,-142857173),
  (5,4,55555568), (10,2,-27777783), (7,3,142857173), (11,2,73809540), (2,12,1333333601),
  (4,6,92063511), (8,3,-46031757), (5,6,-111111134), (10,3,-27777783), (11,3,73809540),
  (3,12,147619079), (6,6,142857173), (7,6,-142857173), (4,12,-92063511), (8,6,46031757),
  (5,12,-55555568), (10,6,27777783), (11,6,-73809540)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows12 : dataCheck c12=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget12 : costCheck c12=true := by decide +kernel

def c13 : Data := ⟨13,26,[
  (1,1,1000000201), (1,2,307547232), (2,1,-653773715), (3,1,-333333400), (2,2,-307547232),
  (4,1,153773616), (5,1,-166666702), (3,2,-12893086), (6,1,139779904), (7,1,-139779904),
  (4,2,-89622658), (8,1,41734062), (5,2,102515744), (10,1,32075478), (11,1,-73809540),
  (6,2,-61509447), (12,1,30321824), (1,13,-1000000201), (13,1,-30321824), (7,2,61509447),
  (8,2,-41734062), (10,2,-32075478), (11,2,73809540), (12,2,-30321824), (1,26,-307547232),
  (2,13,653773715), (13,2,30321824), (3,13,333333400), (2,26,307547232), (4,13,-153773616),
  (5,13,166666702), (3,26,12893086), (6,13,-139779904), (7,13,139779904), (4,26,89622658),
  (8,13,-41734062), (5,26,-102515744), (10,13,-32075478), (11,13,73809540), (6,26,61509447),
  (12,13,-30321824), (13,13,30321824), (7,26,-61509447), (8,26,41734062), (10,26,32075478),
  (11,26,-73809540), (12,26,30321824), (13,26,-30321824)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows13 : dataCheck c13=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget13 : costCheck c13=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c14 : Data := ⟨14,14,[
  (1,1,1000000201), (1,2,295238155), (2,1,-647619177), (3,1,-333333400), (2,2,-295238155),
  (4,1,147619078), (5,1,-166666702), (3,2,-19047624), (6,1,142857173), (7,1,-142857173),
  (4,2,-79365095), (8,1,39682549), (5,2,98412719), (10,1,34126991), (11,1,-73809540),
  (6,2,-59047631), (12,1,29090916), (13,1,-29090916), (1,14,-1295238356), (2,7,-352381024),
  (7,2,59047631), (8,2,-39682549), (10,2,-34126991), (3,7,333333400), (11,2,73809540),
  (12,2,-29090916), (13,2,29090916), (2,14,1295238356), (4,7,-147619078), (5,7,166666702),
  (3,14,19047624), (6,7,-142857173), (7,7,142857173), (4,14,79365095), (8,7,-39682549),
  (5,14,-98412719), (10,7,-34126991), (11,7,73809540), (6,14,59047631), (12,7,-29090916),
  (13,7,29090916), (7,14,-59047631), (8,14,39682549), (10,14,34126991), (11,14,-73809540),
  (12,14,29090916), (13,14,-29090916)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows14 : dataCheck c14=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget14 : costCheck c14=true := by decide +kernel

def c15 : Data := ⟨15,15,[
  (1,1,1000000201), (2,1,-500000100), (1,3,57142869), (3,1,-352381022), (5,1,-147619079),
  (2,3,-85714303), (6,1,142857173), (7,1,-142857173), (3,3,-1), (10,1,73809540),
  (11,1,-73809540), (4,3,28571435), (1,15,-1057143070), (3,5,-147619079), (6,3,-142857173),
  (7,3,142857173), (5,5,147619079), (2,15,585714403), (6,5,-142857173), (10,3,-73809540),
  (11,3,73809540), (7,5,142857173), (3,15,500000102), (10,5,-73809540), (11,5,73809540),
  (4,15,-28571435), (6,15,142857173), (7,15,-142857173), (10,15,73809540), (11,15,-73809540)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows15 : dataCheck c15=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget15 : costCheck c15=true := by decide +kernel

def c16 : Data := ⟨16,16,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (1,4,-38095245),
  (2,2,-314285777), (4,1,166666702), (5,1,-166666702), (3,2,-19047623), (6,1,142857173),
  (7,1,-142857173), (1,8,-47419257), (2,4,61804874), (4,2,-111111134), (8,1,46031757),
  (5,2,111111134), (10,1,27777783), (11,1,-73809540), (3,4,-23709629), (6,2,-54811866),
  (12,1,32900441), (13,1,-32900441), (7,2,54811866), (15,1,55555568), (1,16,-1247819099),
  (2,8,-328671396), (4,4,-55555568), (8,2,-46031757), (16,1,-55555568), (5,4,55555568),
  (10,2,-27777783), (11,2,73809540), (3,8,376090653), (6,4,-88045307), (12,2,-32900441),
  (13,2,32900441), (7,4,88045307), (15,2,-55555568), (2,16,1247819099), (16,2,55555568)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows16 : dataCheck c16=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget16 : costCheck c16=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c17 : Data := ⟨17,34,[
  (1,1,1000000201), (1,2,307547232), (2,1,-653773715), (3,1,-333333400), (2,2,-307547232),
  (4,1,153773616), (5,1,-166666702), (3,2,-12893086), (6,1,139779904), (7,1,-139779904),
  (4,2,-89622658), (8,1,41734062), (5,2,102515744), (10,1,32075478), (11,1,-73809540),
  (6,2,-61509447), (12,1,30321824), (13,1,-30321824), (7,2,61509447), (15,1,48089526),
  (8,2,-41734062), (16,1,22405665), (1,17,-1000000201), (17,1,-70495191), (10,2,-32075478),
  (11,2,73809540), (12,2,-30321824), (13,2,30321824), (15,2,-48089526), (16,2,-22405665),
  (1,34,-307547232), (2,17,653773715), (17,2,70495191), (3,17,333333400), (2,34,307547232),
  (4,17,-153773616), (5,17,166666702), (3,34,12893086), (6,17,-139779904), (7,17,139779904),
  (4,34,89622658), (8,17,-41734062), (5,34,-102515744), (10,17,-32075478), (11,17,73809540),
  (6,34,61509447), (12,17,-30321824), (13,17,30321824), (7,34,-61509447), (15,17,-48089526),
  (8,34,41734062), (16,17,-22405665), (17,17,70495191), (10,34,32075478), (11,34,-73809540),
  (12,34,30321824), (13,34,-30321824), (15,34,48089526), (16,34,22405665), (17,34,-70495191)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows17 : dataCheck c17=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget17 : costCheck c17=true := by decide +kernel

def c18 : Data := ⟨18,18,[
  (1,1,1000000201), (1,2,295238155), (2,1,-647619177), (3,1,-333333400), (2,2,-295238155),
  (4,1,147619078), (5,1,-166666702), (1,6,-238095286), (2,3,119047643), (3,2,-19047624),
  (6,1,142857173), (7,1,-142857173), (4,2,1), (5,2,19047623), (10,1,73809540),
  (11,1,-73809540), (2,6,238095286), (4,3,-119047643), (6,2,-59047631), (12,1,29090916),
  (13,1,-29090916), (7,2,59047631), (15,1,49628161), (17,1,-49628161), (1,18,-1057143070),
  (2,9,-471428667), (3,6,-119047643), (6,3,-142857173), (10,2,-73809540), (7,3,142857173),
  (11,2,73809540), (4,6,-28571436), (12,2,-29090916), (13,2,29090916), (3,9,333333400),
  (5,6,147619079), (10,3,-73809540), (15,2,-49628161), (11,3,73809540), (17,2,49628161),
  (2,18,1057143070), (4,9,-28571435), (6,6,59047631), (12,3,-29090916), (13,3,29090916),
  (7,6,-59047631), (5,9,166666702), (15,3,-49628161), (17,3,49628161), (3,18,138095267),
  (10,6,73809540), (11,6,-73809540), (4,18,28571435), (12,6,29090916), (13,6,-29090916),
  (5,18,-166666702), (15,6,49628161), (17,6,-49628161)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows18 : dataCheck c18=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget18 : costCheck c18=true := by decide +kernel

def c19 : Data := ⟨19,38,[
  (1,1,1000000201), (1,2,307547232), (2,1,-653773715), (3,1,-333333400), (2,2,-307547232),
  (4,1,153773616), (5,1,-166666702), (3,2,-12893086), (6,1,139779904), (7,1,-139779904),
  (4,2,-89622658), (8,1,41734062), (5,2,102515744), (10,1,32075478), (11,1,-73809540),
  (6,2,-61509447), (12,1,30321824), (13,1,-30321824), (7,2,61509447), (15,1,48089526),
  (8,2,-41734062), (16,1,22405665), (17,1,-58823541), (18,1,11111113), (1,19,-1000000201),
  (19,1,-22782763), (10,2,-32075478), (11,2,73809540), (12,2,-30321824), (13,2,30321824),
  (15,2,-48089526), (16,2,-22405665), (17,2,58823541), (18,2,-11111113), (1,38,-307547232),
  (2,19,653773715), (19,2,22782763), (3,19,333333400), (2,38,307547232), (4,19,-153773616),
  (5,19,166666702), (3,38,12893086), (6,19,-139779904), (7,19,139779904), (4,38,89622658),
  (8,19,-41734062), (5,38,-102515744), (10,19,-32075478), (11,19,73809540), (6,38,61509447),
  (12,19,-30321824), (13,19,30321824), (7,38,-61509447), (15,19,-48089526), (8,38,41734062),
  (16,19,-22405665), (17,19,58823541), (18,19,-11111113), (19,19,22782763), (10,38,32075478),
  (11,38,-73809540), (12,38,30321824), (13,38,-30321824), (15,38,48089526), (16,38,22405665),
  (17,38,-58823541), (18,38,11111113), (19,38,-22782763)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows19 : dataCheck c19=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget19 : costCheck c19=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c20 : Data := ⟨20,20,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (1,4,-133333360),
  (2,2,-266666720), (4,1,166666702), (5,1,-166666702), (3,2,-19047621), (6,1,142857173),
  (7,1,-142857173), (2,4,133333360), (4,2,-66666682), (5,2,19047623), (10,1,73809540),
  (11,1,-73809540), (3,4,-47619059), (6,2,-42857152), (12,1,32900441), (13,1,-32900441),
  (7,2,54811868), (15,1,55555568), (4,4,1), (8,2,-6535949), (16,1,3267975),
  (17,1,-58823543), (9,2,-5418767), (18,1,13820497), (19,1,-13820497), (1,20,-1200000241),
  (2,10,-400000081), (4,5,-166666702), (5,4,47619058), (10,2,-73809540), (11,2,73809540),
  (6,4,-100000021), (12,2,-32900441), (5,5,166666702), (13,2,32900441), (7,4,88045305),
  (3,10,352381022), (6,5,-142857173), (15,2,-55555568), (8,4,6535949), (16,2,-3267975),
  (17,2,58823543), (7,5,142857173), (9,4,5418767), (18,2,-13820497), (19,2,13820497),
  (2,20,1200000241), (4,10,66666682), (5,10,-19047623), (10,5,-73809540), (11,5,73809540),
  (3,20,47619059), (6,10,42857152), (12,5,-32900441), (13,5,32900441), (7,10,-54811868),
  (15,5,-55555568), (4,20,-1), (8,10,6535949), (16,5,-3267975), (17,5,58823543),
  (9,10,5418767), (18,5,-13820497), (19,5,13820497), (5,20,-47619058), (10,10,73809540),
  (11,10,-73809540), (6,20,100000021), (12,10,32900441), (13,10,-32900441), (7,20,-88045305),
  (15,10,55555568), (8,20,-6535949), (16,10,3267975), (17,10,-58823543), (9,20,-5418767),
  (18,10,13820497), (19,10,-13820497)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows20 : dataCheck c20=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget20 : costCheck c20=true := by decide +kernel

def c21 : Data := ⟨21,21,[
  (1,1,1000000201), (2,1,-500000100), (1,3,200000040), (3,1,-400000080), (5,1,-100000021),
  (2,3,-264435617), (6,1,154811887), (7,1,-142857171), (3,3,-35564444), (9,1,11854814),
  (10,1,50000010), (11,1,-73809540), (4,3,82217800), (12,1,5494508), (13,1,-5494508),
  (5,3,17782221), (15,1,27405934), (17,1,-27405934), (6,3,-40000008), (18,1,15249069),
  (19,1,-15249069), (1,21,-1200000241), (3,7,-100000021), (7,3,28045292), (9,3,-11854814),
  (10,3,-50000010), (11,3,73809540), (5,7,100000021), (12,3,-5494508), (13,3,5494508),
  (2,21,764435717), (6,7,-154811887), (15,3,-27405934), (7,7,142857171), (17,3,27405934),
  (18,3,-15249069), (19,3,15249069), (3,21,535564545), (9,7,-11854814), (10,7,-50000010),
  (11,7,73809540), (4,21,-82217800), (12,7,-5494508), (13,7,5494508), (5,21,-17782221),
  (15,7,-27405934), (17,7,27405934), (6,21,40000008), (18,7,-15249069), (19,7,15249069),
  (7,21,-28045292), (9,21,11854814), (10,21,50000010), (11,21,-73809540), (12,21,5494508),
  (13,21,-5494508), (15,21,27405934), (17,21,-27405934), (18,21,15249069), (19,21,-15249069)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows21 : dataCheck c21=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget21 : costCheck c21=true := by decide +kernel

def c22 : Data := ⟨22,22,[
  (1,1,1000000201), (1,2,307547232), (2,1,-653773715), (3,1,-333333400), (2,2,-307547232),
  (4,1,153773616), (5,1,-166666702), (3,2,-12893086), (6,1,139779904), (7,1,-139779904),
  (4,2,-89622658), (8,1,41734062), (5,2,102515744), (10,1,32075478), (11,1,-73809540),
  (6,2,-61509447), (12,1,30321824), (13,1,-30321824), (7,2,61509447), (15,1,48089526),
  (8,2,-41734062), (16,1,22405665), (17,1,-58823541), (18,1,11111113), (19,1,-22782763),
  (10,2,-32075478), (21,1,32782214), (1,22,-1307547433), (2,11,-346226486), (11,2,73809540),
  (22,1,-32782214), (12,2,-30321824), (13,2,30321824), (15,2,-48089526), (16,2,-22405665),
  (3,11,333333400), (17,2,58823541), (18,2,-11111113), (19,2,22782763), (21,2,-32782214),
  (2,22,1307547433), (4,11,-153773616), (22,2,32782214), (5,11,166666702), (3,22,12893086),
  (6,11,-139779904), (7,11,139779904), (4,22,89622658), (8,11,-41734062), (5,22,-102515744),
  (10,11,-32075478), (11,11,73809540), (6,22,61509447), (12,11,-30321824), (13,11,30321824),
  (7,22,-61509447), (15,11,-48089526), (8,22,41734062), (16,11,-22405665), (17,11,58823541),
  (18,11,-11111113), (19,11,22782763), (10,22,32075478), (21,11,-32782214), (11,22,-73809540),
  (22,11,32782214), (12,22,30321824), (13,22,-30321824), (15,22,48089526), (16,22,22405665),
  (17,22,-58823541), (18,22,11111113), (19,22,-22782763), (21,22,32782214), (22,22,-32782214)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows22 : dataCheck c22=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget22 : costCheck c22=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c23 : Data := ⟨23,138,[
  (1,1,1000000201), (1,2,188861859), (2,1,-594431029), (1,3,29702674), (3,1,-343234291),
  (2,2,-188861859), (4,1,94430929), (5,1,-156765810), (1,6,155903101), (2,3,-42723340),
  (3,2,-62334881), (6,1,142857173), (7,1,-142857173), (4,2,-52586772), (8,1,26293388),
  (3,3,-49314215), (9,1,16438072), (5,2,114921653), (10,1,20922077), (11,1,-63653537),
  (2,6,-151997012), (4,3,20490726), (6,2,-39074402), (12,1,32401339), (13,1,-32401339),
  (7,2,39074402), (14,1,7369631), (5,3,41844155), (15,1,38307218), (8,2,-26293388),
  (16,1,13146694), (17,1,-58823543), (3,6,58428792), (6,3,-52341978), (9,2,-16438072),
  (18,1,30339642), (19,1,-30339642), (10,2,-20922077), (7,3,52341978), (21,1,18340822),
  (11,2,63653537), (1,23,-1000000201), (23,1,-18340822), (4,6,-62334883), (8,3,-10183773),
  (12,2,-32401339), (13,2,32401339), (9,3,-1), (14,2,-7369631), (5,6,2),
  (10,3,-30937987), (15,2,-38307218), (16,2,-13146694), (11,3,41121761), (17,2,58823543),
  (6,6,-31180620), (12,3,-4339349), (18,2,-30339642), (19,2,30339642), (13,3,4339349),
  (7,6,31180620), (14,3,-7369631), (21,2,-18340822), (15,3,-38307218), (1,46,-188861859),
  (2,23,594431029), (23,2,18340822), (8,6,10183773), (16,3,23200723), (17,3,22476126),
  (9,6,1), (18,3,-24223342), (19,3,24223342), (10,6,30937987), (21,3,-18340822),
  (11,6,-41121761), (1,69,-29702674), (3,23,343234291), (23,3,18340822), (12,6,4339349),
  (13,6,-4339349), (14,6,7369631), (15,6,38307218), (2,46,188861859), (4,23,-94430929),
  (16,6,-23200723), (17,6,-22476126), (18,6,24223342), (19,6,-24223342), (5,23,156765810),
  (21,6,18340822), (1,138,-155903101), (2,69,42723340), (3,46,62334881), (6,23,-142857173),
  (23,6,-18340822), (7,23,142857173), (4,46,52586772), (8,23,-26293388), (3,69,49314215),
  (9,23,-16438072), (5,46,-114921653), (10,23,-20922077), (11,23,63653537), (2,138,151997012),
  (4,69,-20490726), (6,46,39074402), (12,23,-32401339), (13,23,32401339), (7,46,-39074402),
  (14,23,-7369631), (5,69,-41844155), (15,23,-38307218), (8,46,26293388), (16,23,-13146694),
  (17,23,58823543), (3,138,-58428792), (6,69,52341978), (9,46,16438072), (18,23,-30339642),
  (19,23,30339642), (10,46,20922077), (7,69,-52341978), (21,23,-18340822), (11,46,-63653537),
  (23,23,18340822), (4,138,62334883), (8,69,10183773), (12,46,32401339), (13,46,-32401339),
  (9,69,1), (14,46,7369631), (5,138,-2), (10,69,30937987), (15,46,38307218),
  (16,46,13146694), (11,69,-41121761), (17,46,-58823543), (6,138,31180620), (12,69,4339349),
  (18,46,30339642), (19,46,-30339642), (13,69,-4339349), (7,138,-31180620), (14,69,7369631),
  (21,46,18340822), (15,69,38307218), (23,46,-18340822), (8,138,-10183773), (16,69,-23200723),
  (17,69,-22476126), (9,138,-1), (18,69,24223342), (19,69,-24223342), (10,138,-30937987),
  (21,69,18340822), (11,138,41121761), (23,69,-18340822), (12,138,-4339349), (13,138,4339349),
  (14,138,-7369631), (15,138,-38307218), (16,138,23200723), (17,138,22476126), (18,138,-24223342),
  (19,138,24223342), (21,138,-18340822), (23,138,18340822)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows23 : dataCheck c23=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget23 : costCheck c23=true := by decide +kernel

def c24 : Data := ⟨24,24,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (1,4,-38095245),
  (2,2,-314285777), (4,1,166666702), (5,1,-166666702), (3,2,-19047623), (6,1,142857173),
  (7,1,-142857173), (1,8,-295238155), (2,4,185714322), (4,2,-111111134), (8,1,46031757),
  (5,2,111111134), (10,1,27777783), (11,1,-73809540), (3,4,-23709627), (6,2,-54811866),
  (12,1,32900441), (13,1,-32900441), (7,2,54811866), (15,1,55555568), (2,8,295238155),
  (4,4,-111211035), (8,2,-24739971), (16,1,3267975), (17,1,-58823543), (9,2,-21291786),
  (18,1,21757007), (19,1,-21757007), (5,4,-12698415), (10,2,-27777783), (21,1,33807970),
  (11,2,73809540), (23,1,-33807970), (1,24,-1000000201), (2,12,-500000101), (3,8,-123909450),
  (4,6,-55555568), (6,4,-88045307), (8,3,-46031757), (12,2,-32900441), (13,2,32900441),
  (7,4,88045307), (5,6,55555568), (10,3,-27777783), (15,2,-55555568), (4,8,55655467),
  (8,4,-21291786), (16,2,-3267975), (11,3,73809540), (17,2,58823543), (3,12,376090651),
  (6,6,-88045307), (9,4,21291786), (12,3,-32900441), (18,2,-21757007), (19,2,21757007),
  (13,3,32900441), (5,8,68253983), (7,6,88045307), (21,2,-33807970), (15,3,-55555568),
  (23,2,33807970), (2,24,1000000201), (4,12,111211035), (8,6,24739971), (16,3,-3267975),
  (17,3,58823543), (9,6,21291786), (18,3,-21757007), (19,3,21757007), (5,12,12698415),
  (10,6,27777783), (21,3,-33807970), (11,6,-73809540), (23,3,33807970), (3,24,123909450),
  (6,12,88045307), (12,6,32900441), (13,6,-32900441), (7,12,-88045307), (15,6,55555568),
  (4,24,-55655467), (8,12,21291786), (16,6,3267975), (17,6,-58823543), (9,12,-21291786),
  (18,6,21757007), (19,6,-21757007), (5,24,-68253983), (21,6,33807970), (23,6,-33807970)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows24 : dataCheck c24=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget24 : costCheck c24=true := by decide +kernel

def c25 : Data := ⟨25,50,[
  (1,1,1000000201), (1,2,307547232), (2,1,-653773715), (3,1,-333333400), (2,2,-307547232),
  (4,1,153773616), (5,1,-166666702), (3,2,-12893086), (6,1,139779904), (7,1,-139779904),
  (4,2,-89622658), (8,1,41734062), (1,10,142502655), (2,5,-71251328), (5,2,102515744),
  (10,1,32075478), (11,1,-73809540), (6,2,-90009978), (12,1,44572090), (13,1,-44572090),
  (7,2,90009978), (3,5,58358242), (15,1,36417878), (8,2,-41734062), (16,1,22405665),
  (17,1,-58823543), (18,1,11111115), (19,1,-11111115), (2,10,-142502655), (4,5,12893086),
  (10,2,-32075478), (21,1,32782214), (11,2,73809540), (23,1,-32782214), (12,2,-44572090),
  (24,1,21165530), (1,25,-1000000201), (25,1,-21165530), (13,2,44572090), (3,10,12893086),
  (6,5,-139779904), (15,2,-36417878), (16,2,-22405665), (17,2,58823543), (7,5,139779904),
  (18,2,-11111115), (19,2,11111115), (4,10,-60393971), (8,5,-41734062), (21,2,-32782214),
  (23,2,32782214), (24,2,-21165530), (1,50,-450049887), (2,25,725025043), (5,10,47500885),
  (10,5,-32075478), (25,2,21165530), (11,5,73809540), (6,10,90009978), (12,5,-44572090),
  (13,5,44572090), (7,10,-90009978), (3,25,274975158), (15,5,-36417878), (8,10,41734062),
  (16,5,-22405665), (17,5,58823543), (18,5,-11111115), (19,5,11111115), (2,50,450049887),
  (4,25,-166666702), (10,10,32075478), (21,5,-32782214), (11,10,-73809540), (23,5,32782214),
  (12,10,44572090), (24,5,-21165530), (5,25,166666702), (25,5,21165530), (13,10,-44572090),
  (15,10,36417878), (16,10,22405665), (17,10,-58823543), (18,10,11111115), (19,10,-11111115),
  (4,50,150016629), (21,10,32782214), (23,10,-32782214), (24,10,21165530), (5,50,-150016629),
  (25,10,-21165530)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows25 : dataCheck c25=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget25 : costCheck c25=true := by decide +kernel

end PP77Fixed
end

section
namespace PP77Fixed

def c26 : Data := ⟨26,26,[
  (1,1,1000000201), (1,2,307547232), (2,1,-653773715), (3,1,-333333400), (2,2,-307547232),
  (4,1,153773616), (5,1,-166666702), (3,2,-12893086), (6,1,139779904), (7,1,-139779904),
  (4,2,-89622658), (8,1,41734062), (5,2,102515744), (10,1,32075478), (11,1,-73809540),
  (6,2,-61509447), (12,1,30321824), (13,1,-30321824), (7,2,61509447), (15,1,48089526),
  (8,2,-41734062), (16,1,22405665), (17,1,-58823541), (18,1,11111113), (19,1,-22782763),
  (10,2,-32075478), (21,1,32782214), (11,2,73809540), (23,1,-32782214), (12,2,-30321824),
  (24,1,14040397), (25,1,-6666668), (1,26,-1307547433), (2,13,-346226486), (13,2,30321824),
  (26,1,-7373729), (15,2,-48089526), (16,2,-22405665), (17,2,58823541), (18,2,-11111113),
  (19,2,22782763), (3,13,333333400), (21,2,-32782214), (23,2,32782214), (24,2,-14040397),
  (25,2,6666668), (2,26,1307547433), (4,13,-153773616), (26,2,7373729), (5,13,166666702),
  (3,26,12893086), (6,13,-139779904), (7,13,139779904), (4,26,89622658), (8,13,-41734062),
  (5,26,-102515744), (10,13,-32075478), (11,13,73809540), (6,26,61509447), (12,13,-30321824),
  (13,13,30321824), (7,26,-61509447), (15,13,-48089526), (8,26,41734062), (16,13,-22405665),
  (17,13,58823541), (18,13,-11111113), (19,13,22782763), (10,26,32075478), (21,13,-32782214),
  (11,26,-73809540), (23,13,32782214), (12,26,30321824), (24,13,-14040397), (25,13,6666668),
  (13,26,-30321824), (26,13,7373729), (15,26,48089526), (16,26,22405665), (17,26,-58823541),
  (18,26,11111113), (19,26,-22782763), (21,26,32782214), (23,26,-32782214), (24,26,14040397),
  (25,26,-6666668), (26,26,-7373729)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows26 : dataCheck c26=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget26 : costCheck c26=true := by decide +kernel

def c27 : Data := ⟨27,54,[
  (1,1,1000000201), (1,2,295238155), (2,1,-647619177), (3,1,-333333400), (2,2,-295238155),
  (4,1,147619078), (5,1,-166666702), (1,6,186243423), (2,3,-93121711), (3,2,-19047624),
  (6,1,142857173), (7,1,-142857173), (4,2,-141446236), (8,1,70723120), (3,3,74074087),
  (9,1,-24691363), (5,2,160493860), (10,1,3086420), (11,1,-49118177), (2,6,-143343352),
  (4,3,-2402412), (6,2,-73347655), (12,1,36240928), (13,1,-36240928), (7,2,73347655),
  (5,3,78498534), (15,1,23461984), (8,2,-70723120), (16,1,35361559), (17,1,-58823543),
  (1,18,-481481578), (2,9,240740788), (3,6,-23852447), (6,3,-103609354), (9,2,24691363),
  (18,1,37277292), (19,1,-37277292), (10,2,3854878), (7,3,46560856), (21,1,14817037),
  (11,2,42176879), (22,1,3470648), (23,1,-18287685), (4,6,141446236), (8,3,-49247091),
  (12,2,-36240928), (24,1,6666670), (25,1,-6666670), (13,2,36240928), (1,27,-1000000201),
  (3,9,-240740788), (9,3,3215334), (5,6,-217542358), (10,3,-3086420), (15,2,-23461984),
  (16,2,-35361559), (11,3,49118177), (17,2,58823543), (2,18,438581507), (4,9,-145216666),
  (6,6,34099836), (12,3,-36240928), (18,2,-37277292), (19,2,37277292), (13,3,36240928),
  (7,6,22948662), (21,2,-14817037), (22,2,-3470648), (5,9,88168168), (15,3,-23461984),
  (23,2,18287685), (8,6,49247091), (16,3,-35361559), (24,2,-6666670), (25,2,6666670),
  (17,3,58823543), (2,27,500000100), (3,18,42900071), (6,9,-39247819), (9,6,-3215334),
  (18,3,-37277292), (19,3,37277292), (10,6,-3854878), (7,9,96296317), (21,3,-14817037),
  (11,6,-42176879), (22,3,-3470648), (23,3,18287685), (8,9,-21476029), (12,6,36240928),
  (24,3,-6666670), (25,3,6666670), (13,6,-36240928), (3,27,500000101), (9,9,21476029),
  (5,18,57048498), (15,6,23461984), (16,6,35361559), (17,6,-58823543), (6,18,39247819),
  (18,6,37277292), (19,6,-37277292), (7,18,-96296317), (21,6,14817037), (22,6,3470648),
  (23,6,-18287685), (8,18,21476029), (24,6,6666670), (25,6,-6666670), (9,18,-21476029)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows27 : dataCheck c27=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget27 : costCheck c27=true := by decide +kernel

def c28 : Data := ⟨28,28,[
  (1,1,1000000201), (1,2,333333400), (2,1,-666666800), (3,1,-333333401), (1,4,-38095245),
  (2,2,-314285777), (4,1,166666702), (5,1,-166666702), (3,2,-19047623), (6,1,142857173),
  (7,1,-142857173), (2,4,38095245), (4,2,-19047623), (5,2,19047623), (10,1,73809540),
  (11,1,-73809540), (6,2,-66666680), (12,1,32900441), (13,1,-32900441), (7,2,66666680),
  (15,1,49628161), (4,4,-79365096), (8,2,21291786), (16,1,9195382), (17,1,-58823543),
  (9,2,-21291786), (18,1,21757007), (19,1,-21757007), (5,4,79365096), (10,2,-73809540),
  (21,1,33807970), (11,2,73809540), (23,1,-33807970), (6,4,7619049), (12,2,-19383892),
  (24,1,6666670), (25,1,-6666670), (13,2,32900441), (1,28,-1295238356), (2,14,-352381024),
  (4,7,-166666702), (7,4,-7619049), (14,2,-13516549), (15,2,-49628161), (8,4,-21291786),
  (16,2,-9195382), (17,2,58823543), (5,7,166666702), (9,4,21291786), (18,2,-21757007),
  (19,2,21757007), (3,14,352381024), (6,7,-142857173), (21,2,-33807970), (23,2,33807970),
  (12,4,-13516549), (24,2,-6666670), (7,7,142857173), (25,2,6666670), (2,28,1295238356),
  (4,14,19047623), (14,4,13516549), (5,14,-19047623), (10,7,-73809540), (11,7,73809540),
  (6,14,66666680), (12,7,-32900441), (13,7,32900441), (7,14,-66666680), (15,7,-49628161),
  (4,28,79365096), (8,14,-21291786), (16,7,-9195382), (17,7,58823543), (9,14,21291786),
  (18,7,-21757007), (19,7,21757007), (5,28,-79365096), (10,14,73809540), (21,7,-33807970),
  (11,14,-73809540), (23,7,33807970), (6,28,-7619049), (12,14,19383892), (24,7,-6666670),
  (25,7,6666670), (13,14,-32900441), (7,28,7619049), (14,14,13516549), (15,14,49628161),
  (8,28,21291786), (16,14,9195382), (17,14,-58823543), (9,28,-21291786), (18,14,21757007),
  (19,14,-21757007), (21,14,33807970), (23,14,-33807970), (12,28,13516549), (24,14,6666670),
  (25,14,-6666670), (14,28,-13516549)]⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rows28 : dataCheck c28=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem budget28 : costCheck c28=true := by decide +kernel

end PP77Fixed
end

section
/-! Resolve each possible distinguished member against its certified covering budget. -/
open PP77Fixed

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3.H2 := by
  intro n A hn free witness
  obtain ⟨a,ha,low,high⟩ := witness
  interval_cases a
  · exact case_bound (c:=c2) (data_sound rows2) budget2 hn free ha
  · exact case_bound (c:=c3) (data_sound rows3) budget3 hn free ha
  · exact case_bound (c:=c4) (data_sound rows4) budget4 hn free ha
  · exact case_bound (c:=c5) (data_sound rows5) budget5 hn free ha
  · exact case_bound (c:=c6) (data_sound rows6) budget6 hn free ha
  · exact case_bound (c:=c7) (data_sound rows7) budget7 hn free ha
  · exact case_bound (c:=c8) (data_sound rows8) budget8 hn free ha
  · exact case_bound (c:=c9) (data_sound rows9) budget9 hn free ha
  · exact case_bound (c:=c10) (data_sound rows10) budget10 hn free ha
  · exact case_bound (c:=c11) (data_sound rows11) budget11 hn free ha
  · exact case_bound (c:=c12) (data_sound rows12) budget12 hn free ha
  · exact case_bound (c:=c13) (data_sound rows13) budget13 hn free ha
  · exact case_bound (c:=c14) (data_sound rows14) budget14 hn free ha
  · exact case_bound (c:=c15) (data_sound rows15) budget15 hn free ha
  · exact case_bound (c:=c16) (data_sound rows16) budget16 hn free ha
  · exact case_bound (c:=c17) (data_sound rows17) budget17 hn free ha
  · exact case_bound (c:=c18) (data_sound rows18) budget18 hn free ha
  · exact case_bound (c:=c19) (data_sound rows19) budget19 hn free ha
  · exact case_bound (c:=c20) (data_sound rows20) budget20 hn free ha
  · exact case_bound (c:=c21) (data_sound rows21) budget21 hn free ha
  · exact case_bound (c:=c22) (data_sound rows22) budget22 hn free ha
  · exact case_bound (c:=c23) (data_sound rows23) budget23 hn free ha
  · exact case_bound (c:=c24) (data_sound rows24) budget24 hn free ha
  · exact case_bound (c:=c25) (data_sound rows25) budget25 hn free ha
  · exact case_bound (c:=c26) (data_sound rows26) budget26 hn free ha
  · exact case_bound (c:=c27) (data_sound rows27) budget27 hn free ha
  · exact case_bound (c:=c28) (data_sound rows28) budget28 hn free ha
end
