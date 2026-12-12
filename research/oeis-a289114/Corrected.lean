import OMAStatements.S_oeis_a289114

/-!
# The sharp one-position ratio in Kimberling's word A289112

The 47 states and their partners are from ceejcake's A289112 length proof,
https://github.com/lefttosolve2/open-math-agents/pull/43902.
This file constructs a substitution on edges. The zero-discrepancy lemmas come from
https://github.com/lefttosolve2/open-math-agents/issues/275025. A new
level-four integer certificate proves the sharp ratio 7/2 and its two maximizers.
-/

namespace Narayana
open OMA.S_oeis_a289114
abbrev T := Fin 25
abbrev E := Fin 54
abbrev S := Fin 47
def rule : T → List T := ![[],
  [0,1,2,3],
  [],
  [0,4,2],
  [5,0,6,0],
  [7,0,8],
  [0,9,2],
  [10,0,11,0],
  [12,2,13],
  [14,2,15],
  [16,0,17],
  [0,20,2],
  [18,0,11,0],
  [20],
  [0,12,2],
  [13],
  [14,0,23],
  [0,24,2],
  [18,0,11],
  [19],
  [18,2,22],
  [12,0,8],
  [2],
  [21,2,22],
  [10,2,22]]
def bit : T → ℕ := ![0,
  0,
  1,
  0,
  0,
  0,
  1,
  0,
  1,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  1,
  0,
  1,
  1,
  1]
def project : E → T := ![0,
  1,
  2,
  3,
  0,
  4,
  2,
  5,
  0,
  6,
  0,
  7,
  0,
  8,
  0,
  9,
  2,
  10,
  0,
  11,
  0,
  12,
  2,
  13,
  14,
  2,
  15,
  16,
  0,
  17,
  0,
  2,
  18,
  19,
  12,
  20,
  0,
  2,
  11,
  0,
  2,
  21,
  13,
  14,
  22,
  0,
  23,
  0,
  24,
  2,
  22,
  10,
  8,
  2]
def src : E → S := ![0,
  1,
  2,
  3,
  4,
  5,
  6,
  7,
  8,
  9,
  10,
  11,
  12,
  13,
  14,
  15,
  16,
  17,
  18,
  19,
  20,
  21,
  22,
  23,
  24,
  25,
  26,
  27,
  28,
  29,
  30,
  30,
  31,
  31,
  32,
  32,
  33,
  33,
  34,
  35,
  35,
  36,
  36,
  37,
  37,
  38,
  39,
  40,
  41,
  42,
  43,
  44,
  45,
  46]
def dst : E → S := ![1,
  2,
  3,
  4,
  5,
  6,
  7,
  8,
  9,
  10,
  11,
  12,
  13,
  14,
  15,
  16,
  17,
  18,
  19,
  20,
  21,
  22,
  23,
  24,
  25,
  26,
  27,
  28,
  29,
  30,
  32,
  31,
  33,
  31,
  35,
  30,
  34,
  37,
  30,
  45,
  36,
  42,
  37,
  38,
  31,
  39,
  40,
  41,
  30,
  43,
  44,
  33,
  46,
  27]
def image : E → List E := ![[],
  [0,1,2,3],
  [],
  [4,5,6],
  [],
  [7,8,9,10],
  [],
  [11,12,13],
  [],
  [14,15,16],
  [],
  [17,18,19,20],
  [],
  [21,22,23],
  [],
  [24,25,26],
  [],
  [27,28,29],
  [],
  [30,35,31],
  [],
  [32,36,38,30],
  [],
  [35],
  [30,34,40],
  [],
  [42],
  [43,45,46],
  [],
  [47,48,31],
  [],
  [],
  [32,36,38],
  [33],
  [32,36,38,30],
  [32,37,44],
  [],
  [],
  [30,35,31],
  [],
  [],
  [34,39,52],
  [35],
  [30,34,40],
  [31],
  [],
  [41,49,50],
  [],
  [51,37,44],
  [],
  [53],
  [27,28,29],
  [34,40,42],
  []]
def partner : S → S := ![0,
  0,
  4,
  4,
  7,
  7,
  11,
  11,
  14,
  14,
  17,
  17,
  21,
  21,
  24,
  24,
  27,
  27,
  30,
  30,
  31,
  31,
  32,
  32,
  30,
  36,
  36,
  37,
  40,
  40,
  31,
  31,
  31,
  30,
  30,
  32,
  32,
  30,
  36,
  36,
  44,
  44,
  46,
  46,
  27,
  32,
  37]
def buffer : S → Option ℕ := ![none,
  some 0,
  none,
  some 1,
  none,
  some 0,
  none,
  some 1,
  none,
  some 0,
  none,
  some 0,
  none,
  some 0,
  none,
  some 0,
  none,
  some 1,
  none,
  some 0,
  none,
  some 0,
  none,
  some 1,
  some 1,
  none,
  some 1,
  some 1,
  none,
  some 0,
  none,
  some 1,
  some 0,
  none,
  some 0,
  none,
  some 1,
  some 1,
  none,
  some 0,
  none,
  some 0,
  none,
  some 1,
  some 1,
  some 0,
  none]

def tick : Option ℕ → ℕ → Option ℕ × List ℕ
  | none, x => (some x, [])
  | some 0, 0 => (none, [0,0,1,0])
  | some 0, 1 => (none, [0,1,1])
  | some 1, 0 => (none, [0,0,1])
  | some x, y => (some y, [x])

def finish (b : Option ℕ) (u : List ℕ) := OMA.S_oeis_a289114.step (b.toList ++ u)

lemma finish_cons (b : Option ℕ) (x : ℕ) (w : List ℕ) :
    finish b (x::w) = (tick b x).2 ++ finish (tick b x).1 w := by
  rcases b with _ | a
  · rfl
  · match a,x with
    | 0,0 | 0,1 | 0,_+2 | 1,0 | 1,_+1 | _+2,_ => rfl

def walk (q : S) : List E → Option S
  | [] => some q
  | x::l => if src x=q then walk (dst x) l else none

lemma walk_append (q : S) (u v : List E) :
    walk q (u++v) = (walk q u).bind (fun r => walk r v) := by
  induction u generalizing q with
  | nil => rfl
  | cons x l ih => by_cases h : src x=q <;> simp [walk,h,ih]

lemma transition : ∀ e : E,
    walk (partner (src e)) (image e) = some (partner (dst e)) ∧
    (image e).map project = rule (project e) ∧
    tick (buffer (src e)) (bit (project e)) =
      (buffer (dst e), ((image e).map project).map bit) := by decide +kernel

lemma coherent {u : List E} {q r : S} (h : walk q u=some r) :
    walk (partner q) (u.flatMap image) = some (partner r) ∧
    ∀ w, finish (buffer q) ((u.map (bit ∘ project))++w) =
      ((u.flatMap image).map (bit ∘ project)) ++ finish (buffer r) w := by
  induction u generalizing q with
  | nil => simp [walk] at h; subst r; simp [walk]
  | cons x u ih =>
    by_cases hx : src x=q
    · subst q
      simp [walk] at h
      obtain ⟨hw,hs⟩ := ih h
      obtain ⟨hh,_,ht⟩ := transition x
      refine ⟨by simpa [List.flatMap_cons,walk_append,hh] using hw,?_⟩
      intro w
      simp only [List.map_cons,List.cons_append,Function.comp_apply,finish_cons,ht,hs,
        List.flatMap_cons,List.map_append,List.map_map,List.append_assoc]
    · simp [walk,hx] at h

def edgesAt : ℕ → List E
  | 0 => [0,1]
  | k+1 => (edgesAt k).flatMap image

lemma represented (k : ℕ) : ∃ r, walk 0 (edgesAt k)=some r ∧
    (edgesAt k).map (bit ∘ project) <+: OMA.S_oeis_a289114.iter k := by
  induction k with
  | zero => exact ⟨2,by decide,⟨[],rfl⟩⟩
  | succ k ih =>
    obtain ⟨r,hw,v,hv⟩ := ih
    obtain ⟨hw',hs⟩ := coherent hw
    refine ⟨partner r,hw',finish (buffer r) v,?_⟩
    change _ = OMA.S_oeis_a289114.step (OMA.S_oeis_a289114.iter k)
    rw [←hv]
    exact (hs v).symm

end Narayana

namespace Narayana
open OMA.S_oeis_a289114

def tile : ℕ → T → List T
  | 0, t => [t]
  | k+1, t => (rule t).flatMap (tile k)

def core (t : T) := t ≠ 1 ∧ t ≠ 19
instance (t : T) : Decidable (core t) := by unfold core; infer_instance

def credit : T → ℤ := fun t => if t.val ∈ [3,4,5,7,10,17,24] then 2 else 0

def z (u : List T) : ℕ := (u.map bit).count 0
lemma z_append (u v : List T) : z (u++v)=z u+z v := by simp [z,List.count_append]

def unitWeight (n l : ℕ) : ℤ := 21478990 * (n:ℤ) - 10000000 * (l:ℤ)

structure Report where
  len : ℕ
  zeros : ℕ
  low : ℤ
  deriving DecidableEq, Repr

lemma Report.ext {a b : Report} (hl : a.len=b.len) (hz : a.zeros=b.zeros)
    (hm : a.low=b.low) : a=b := by
  cases a; cases b; simp_all

def neutral : Report := ⟨0,0,0⟩
def leaf (t : T) : Report :=
  let n := if bit t=0 then 1 else 0
  ⟨1,n,min 0 (unitWeight n 1)⟩

def join (a b : Report) : Report :=
  ⟨a.len+b.len,a.zeros+b.zeros,min a.low (unitWeight a.zeros a.len + b.low)⟩

def info (u : List T) : Report := u.foldr (fun t r => join (leaf t) r) neutral

lemma sizes (u : List T) : (info u).len=u.length ∧ (info u).zeros=z u := by
  induction u with
  | nil => decide
  | cons t u ih =>
    simp [info,List.foldr_cons,join,leaf,z,List.count_cons] at ih ⊢
    split <;> omega

lemma zero_floor (u : List T) : (info u).low ≤ 0 := by
  cases u with
  | nil => decide
  | cons t u => exact (min_le_left _ _).trans (min_le_left _ _)

lemma end_floor (u : List T) : (info u).low ≤ unitWeight (info u).zeros (info u).len := by
  induction u with
  | nil => decide
  | cons t u ih =>
    change min _ _ ≤ _
    apply le_trans (min_le_right _ _)
    change unitWeight (leaf t).zeros (leaf t).len + (info u).low ≤
      unitWeight ((leaf t).zeros+(info u).zeros) ((leaf t).len+(info u).len)
    unfold unitWeight at *
    push_cast
    linarith

lemma info_append (u v : List T) : info (u++v)=join (info u) (info v) := by
  induction u with
  | nil =>
    change info v=join neutral (info v)
    apply Report.ext <;> simp [join,neutral,unitWeight,min_eq_right (zero_floor v)]
  | cons t u ih =>
    change join (leaf t) (info (u++v)) = join (join (leaf t) (info u)) (info v)
    rw [ih]
    apply Report.ext <;> simp [join,unitWeight,Nat.add_assoc] <;> omega

lemma prefix_floor {u v : List T} (h : u <+: v) :
    (info v).low ≤ unitWeight (z u) u.length := by
  obtain ⟨w,rfl⟩ := h
  rw [info_append]
  exact (min_le_left _ _).trans (by simpa [(sizes u).1,(sizes u).2] using end_floor u)

def box : ℕ → T → Report
  | 0, t => leaf t
  | k+1, t => (rule t).foldr (fun s r => join (box k s) r) neutral

lemma box_eq (k : ℕ) (t : T) : box k t = info (tile k t) := by
  induction k generalizing t with
  | zero =>
    apply Report.ext <;> simp [box,tile,info,join,neutral,leaf,unitWeight,min_assoc,min_left_comm]
  | succ k ih =>
    simp only [box,tile]
    induction rule t with
    | nil => rfl
    | cons s u hu =>
      simp only [List.foldr_cons,List.flatMap_cons,info_append]
      rw [hu,ih s]

def x (k : ℕ) (t : T) : ℤ := -(box k t).len - credit t
def y (k : ℕ) (t : T) : ℤ := (box k t).zeros

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma recurrence_table : ∀ t : T, core t →
    x 11 t=x 9 t-y 9 t+x 8 t ∧ x 9 t=x 8 t-y 8 t ∧ y 11 t=y 8 t-x 8 t := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma bounds_table : ∀ j : Fin 3, ∀ t : T, core t →
    -2500000 ≤ 10000000*x (24+j.val) t + 21478990*y (24+j.val) t ∧
    10000000*x (24+j.val) t + 21478991*y (24+j.val) t ≤ 2500000 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma base_table : (box 24 1).low=0 ∧
    100000000 < unitWeight (box 24 1).zeros (box 24 1).len ∧
    ∀ t : T, core t → -50000000 ≤ (box 24 t).low := by decide +kernel

lemma base_lengths : ∀ t : T, (box 24 t).len ≤ 100000 := by decide +kernel

lemma rules : ∀ t : T, core t → (∀ s∈rule t, core s) ∧
    ((rule t).map credit).sum=credit t ∧ (rule t).length≤4 := by decide +kernel

end Narayana

namespace Narayana

noncomputable def poly (r : ℝ) := r^3-r^2-1
lemma root_exists : ∃ r ∈ Set.Icc (1.46557123:ℝ) 1.46557124, poly r=0 := by
  apply intermediate_value_Icc (a:=(1.46557123:ℝ)) (b:=1.46557124) (f:=poly) (by norm_num) (by unfold poly; fun_prop)
  constructor <;> norm_num [poly]

noncomputable def r : ℝ := Classical.choose root_exists
lemma root_spec : r ∈ Set.Icc (1.46557123:ℝ) 1.46557124 ∧ poly r=0 := Classical.choose_spec root_exists
noncomputable def m : ℝ := r^2
lemma digits : 2.1478990 < m ∧ m < 2.1478991 := by
  obtain ⟨⟨a,b⟩,_⟩ := root_spec
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.46557123) a 2
  have u := pow_le_pow_left₀ (by linarith : 0≤r) b 2
  unfold m
  constructor <;> linarith

noncomputable def wt (u : List T) : ℝ := m*(z u:ℝ)-(u.length:ℝ)
lemma wt_append (u v : List T) : wt (u++v)=wt u+wt v := by
  simp [wt,z_append]
  ring
@[simp] lemma wt_nil : wt []=0 := by simp [wt,z]
noncomputable def residual (k : ℕ) (t : T) : ℝ := wt (tile k t)-(credit t:ℝ)

lemma wt_map (u : List T) (f : T → List T) :
    wt (u.flatMap f) = (u.map (fun a => wt (f a))).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [List.flatMap_cons,wt_append,ih]

lemma residual_sum (k : ℕ) (t : T) (h : core t) :
    residual (k+1) t=((rule t).map (residual k)).sum := by
  have q := (rules t h).2.1
  have help (u : List T) :
      (u.map (fun t => wt (tile k t))).sum - ((u.map credit).sum : ℤ) =
        (u.map (residual k)).sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons,List.sum_cons,Int.cast_add]
      unfold residual at *
      linarith
  simpa [residual,tile,wt_map,q] using help (rule t)

lemma residual_num (k : ℕ) (t : T) : residual k t=(x k t:ℝ)+(y k t:ℝ)*r^2 := by
  simp [residual,wt,x,y,box_eq,(sizes _).1,(sizes _).2,m]
  ring

lemma rec_base (t : T) (ht : core t) :
    residual 11 t=(1-r)*residual 9 t+(1+r-r^2)*residual 8 t := by
  have h3 : r^3=r^2+1 := by have h:=root_spec.2; unfold poly at h; linarith
  have h4 : r^4=r^2+r+1 := by rw [pow_succ r 3,h3]; nlinarith only [h3]
  have mulA (X Y : ℝ) : (1-r)*(X+Y*r^2)=X-Y-X*r := by
    linear_combination -Y*h3
  have mulB (X Y : ℝ) : (1+r-r^2)*(X+Y*r^2)=X+(X-Y)*r+(Y-X)*r^2 := by
    linear_combination Y*h3-Y*h4
  obtain ⟨a,b,c⟩ := recurrence_table t ht
  have ar : (x 11 t:ℝ)=x 9 t-y 9 t+x 8 t := by exact_mod_cast a
  have br : (x 9 t:ℝ)=x 8 t-y 8 t := by exact_mod_cast b
  have cr : (y 11 t:ℝ)=y 8 t-x 8 t := by exact_mod_cast c
  simp only [residual_num,mulA,mulB,ar,cr,br]
  ring

lemma sums_linear {f g l : T → ℝ} {a b : ℝ} (u : List T)
    (h : ∀ t∈u, f t=a*g t+b*l t) :
    (u.map f).sum=a*(u.map g).sum+b*(u.map l).sum := by
  induction u with
  | nil => simp
  | cons s u ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [h s (by simp),ih (fun t ht => h t (by simp [ht]))]
    ring

lemma recurrence (j : ℕ) (t : T) (ht : core t) :
    residual (8+j+3) t=(1-r)*residual (8+j+1) t+(1+r-r^2)*residual (8+j) t := by
  induction j generalizing t with
  | zero => exact rec_base t ht
  | succ j ih =>
    rw [show 8+(j+1)+3=(8+j+3)+1 by omega,residual_sum _ t ht,
      show 8+(j+1)+1=(8+j+1)+1 by omega,residual_sum _ t ht,
      show 8+(j+1)=(8+j)+1 by omega,residual_sum _ t ht]
    exact sums_linear _ (fun s hs => ih s ((rules t ht).1 s hs))

lemma initial_bound (j : Fin 3) (t : T) (ht : core t) :
    |residual (24+j.val) t| ≤ 1/4 := by
  let k := 24+j.val
  obtain ⟨lo,hi⟩ := bounds_table j t ht
  have l : (-2500000:ℝ) ≤ 10000000*(x k t:ℝ)+21478990*(y k t:ℝ) := by exact_mod_cast lo
  have u : 10000000*(x k t:ℝ)+21478991*(y k t:ℝ) ≤ 2500000 := by exact_mod_cast hi
  have yn : 0≤(y k t:ℝ) := by unfold y; positivity
  obtain ⟨ml,mu⟩ := digits
  rw [residual_num,abs_le]
  change -(1/4:ℝ) ≤ (x k t:ℝ)+(y k t:ℝ)*m ∧ (x k t:ℝ)+(y k t:ℝ)*m ≤ 1/4
  constructor <;> nlinarith [mul_nonneg yn (sub_nonneg.mpr ml.le),
    mul_nonneg yn (sub_nonneg.mpr mu.le)]

lemma uniform (j : ℕ) (t : T) (ht : core t) : |residual (24+j) t|≤1/4 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hg : j<3
    · exact initial_bound ⟨j,hg⟩ t ht
    · obtain ⟨i,rfl⟩ : ∃ i, j=i+3 := ⟨j-3,by omega⟩
      have R := recurrence (16+i) t ht
      rw [show 8+(16+i)=24+i by omega] at R
      rw [show 24+(i+3)=24+i+3 by omega,R]
      have l := ih (i+1) (by omega)
      rw [←Nat.add_assoc] at l
      have u := ih i (by omega)
      obtain ⟨lo,hi⟩ := root_spec.1
      obtain ⟨ml,mu⟩ := digits
      have aa : |1-r|≤0.47 := by rw [abs_le];constructor <;> linarith
      have bb : |1+r-r^2|≤0.33 := by rw [abs_le];unfold m at ml mu;constructor <;> linarith
      have h := abs_add_le ((1-r)*residual (24+i+1) t) ((1+r-r^2)*residual (24+i) t)
      rw [abs_mul,abs_mul] at h
      have A := mul_le_mul aa l (abs_nonneg _) (by norm_num)
      have B := mul_le_mul bb u (abs_nonneg _) (by norm_num)
      linarith

end Narayana

namespace Narayana

lemma prefix_split {α} {u v p : List α} (h : p <+: u++v) :
    p <+: u ∨ ∃ w, w <+: v ∧ p=u++w := by
  obtain ⟨r,hr⟩ := h
  rcases List.append_eq_append_iff.mp hr with ⟨a,hu,_⟩ | ⟨b,hp,hv⟩
  · exact Or.inl ⟨a,hu.symm⟩
  · exact Or.inr ⟨b,⟨r,hv.symm⟩,hp⟩

lemma full_bound (j : ℕ) (t : T) (hc : core t) :
    -1/4 ≤ wt (tile (24+j) t) ∧ wt (tile (24+j) t) ≤ 3 := by
  have h := abs_le.mp (uniform j t hc)
  have c : credit t=0 ∨ credit t=2 := by unfold credit; split <;> simp
  unfold residual at h
  rcases c with h0|h2 <;> simp [*] at h <;> constructor <;> linarith [h.1,h.2]

lemma core_list (j : ℕ) (f : T → List T) (L U : ℝ) (hL : L≤0) (hU : 0≤U)
    (whole : ∀ t, core t → -1/4 ≤ wt (f t) ∧ wt (f t) ≤ 3)
    (partBound : ∀ t, core t → ∀ u, u <+: f t → L≤wt u ∧ wt u≤U)
    (s : List T) (hs : ∀ t∈s, core t) (p : List T) (hp : p <+: s.flatMap f) :
    L - (s.length:ℝ)/4 ≤ wt p ∧ wt p ≤ U+3*s.length := by
  induction s generalizing p with
  | nil =>
    simp at hp; subst p; simpa using And.intro hL hU
  | cons a s ih =>
    rw [List.flatMap_cons] at hp
    have ha := hs a (by simp)
    have len : (0:ℝ) ≤ s.length := by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases prefix_split hp with h | ⟨u,hu,rfl⟩
    · obtain ⟨l,r⟩ := partBound a ha p h
      constructor <;> linarith
    · obtain ⟨l,r⟩ := ih (fun t ht => hs t (by simp [ht])) u hu
      obtain ⟨ll,rr⟩ := whole a ha
      rw [wt_append]
      constructor <;> linarith

lemma base_lower (t : T) (u : List T) (hu : u <+: tile 24 t) :
    ((box 24 t).low:ℝ) ≤ 10000000*wt u := by
  have q := prefix_floor hu
  rw [←box_eq] at q
  have h : ((box 24 t).low:ℝ) ≤ 21478990*(z u:ℝ) - 10000000*(u.length:ℝ) := by
    unfold unitWeight at q; exact_mod_cast q
  have hn : 0≤(z u:ℝ) := by positivity
  have d := mul_nonneg (sub_nonneg.mpr digits.1.le) hn
  unfold wt
  nlinarith

lemma base_upper (t : T) (u : List T) (hu : u <+: tile 24 t) : wt u ≤ 300000 := by
  have hl := hu.length_le.trans (show (tile 24 t).length≤100000 by
    simpa [box_eq,(sizes _).1] using base_lengths t)
  have hz : z u ≤ u.length := by simpa [z] using List.count_le_length (l:=u.map bit) (a:=0)
  have len : (u.length:ℝ)≤100000 := by exact_mod_cast hl
  have zero : (z u:ℝ)≤u.length := by exact_mod_cast hz
  have hn := Nat.cast_nonneg (α:=ℝ) (z u)
  have h := mul_nonneg (show 0≤3-m by linarith [digits.2]) hn
  unfold wt
  nlinarith

lemma core_bounds (j : ℕ) (t : T) (hc : core t) (p : List T) (hp : p <+: tile (24+j) t) :
    -5-(j:ℝ)≤wt p ∧ wt p≤300000+12*j := by
  induction j generalizing t p with
  | zero =>
    have h := base_lower t p hp
    have q : (-50000000:ℝ) ≤ (box 24 t).low := by exact_mod_cast base_table.2.2 t hc
    obtain upper := base_upper t p hp
    push_cast
    constructor <;> linarith
  | succ j ih =>
    have h := core_list j (tile (24+j)) (-5-j) (300000+12*j) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      (by positivity) (full_bound j) ih (rule t) (rules t hc).1 p hp
    have len : ((rule t).length:ℝ)≤4 := by exact_mod_cast (rules t hc).2.2
    push_cast
    constructor <;> linarith [h.1,h.2]

lemma erased (k : ℕ) : tile (k+1) 0=[] ∧ tile (k+1) 2=[] := by
  constructor <;> rfl

lemma root_append (k : ℕ) : tile (k+1+1) 1 = tile (k+1) 1 ++ tile (k+1) 3 := by
  change ([0,1,2,3]:List T).flatMap (tile (k+1))=_
  simp [(erased k).1,(erased k).2]

lemma root_weight (j : ℕ) : 10+(j:ℝ) ≤ wt (tile (24+j) 1) ∧
    wt (tile (24+j) 1) ≤ 300000+3*j := by
  induction j with
  | zero =>
    have e := base_table.2.1
    have h : (100000000:ℝ) < 21478990*((box 24 1).zeros:ℝ)-10000000*((box 24 1).len:ℝ) := by
      unfold unitWeight at e; exact_mod_cast e
    rw [box_eq,(sizes _).1,(sizes _).2] at h
    have l := mul_nonneg (sub_nonneg.mpr digits.1.le) (Nat.cast_nonneg (α:=ℝ) (z (tile 24 1)))
    have u := base_upper 1 (tile 24 1) (List.prefix_refl _)
    simp only [Nat.add_zero,Nat.cast_zero,mul_zero,add_zero]
    constructor
    · unfold wt; nlinarith
    · exact u
  | succ j ih =>
    have w := abs_le.mp (uniform j 3 (by decide))
    unfold residual at w
    rw [show credit 3=2 by decide] at w
    rw [show 24+(j+1)=(23+j)+1+1 by omega, root_append,wt_append,show 23+j+1=24+j by omega]
    push_cast at *
    constructor <;> linarith [w.1,w.2,ih.1,ih.2]

lemma root_prefix (j : ℕ) (p : List T) (hp : p <+: tile (24+j) 1) :
    (0<z p → 0<wt p) ∧ wt p ≤ 600000+15*j := by
  induction j generalizing p with
  | zero =>
    have q := prefix_floor hp
    rw [←box_eq,base_table.1] at q
    have qr : (0:ℝ)≤21478990*(z p:ℝ)-10000000*(p.length:ℝ) := by unfold unitWeight at q; exact_mod_cast q
    have u := base_upper 1 p hp
    refine ⟨?_,by push_cast; linarith⟩
    intro h
    have hz : 0<(z p:ℝ) := by exact_mod_cast h
    have inc := mul_pos (sub_pos.mpr digits.1) hz
    unfold wt; nlinarith
  | succ j ih =>
    rw [show 24+(j+1)=(23+j)+1+1 by omega,root_append,show 23+j+1=24+j by omega] at hp
    rcases prefix_split hp with h | ⟨u,hu,rfl⟩
    · obtain ⟨a,b⟩ := ih p h
      refine ⟨a,?_⟩; push_cast; linarith
    · obtain ⟨lo,hi⟩ := core_bounds j 3 (by decide) u hu
      obtain ⟨rl,ru⟩ := root_weight j
      rw [wt_append];push_cast
      constructor <;> intros <;> linarith

end Narayana

namespace Narayana
open OMA.S_oeis_a289114

lemma tile_add (k l : ℕ) (s : T) : tile (k+l) s = (tile l s).flatMap (tile k) := by
  induction l generalizing s with
  | zero => simp [tile]
  | succ l ih =>
    change (rule s).flatMap (tile (k+l)) = ((rule s).flatMap (tile l)).flatMap (tile k)
    rw [List.flatMap_assoc]
    exact List.flatMap_congr (fun b _ => ih b)

lemma projected_image (w : List E) :
    (w.flatMap image).map project = (w.map project).flatMap rule := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.flatMap_cons,(transition a).2.1,ih]

lemma stages (k : ℕ) : (edgesAt k).map project = ([0,1]:List T).flatMap (tile k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [edgesAt,projected_image,ih,List.flatMap_assoc]
    have h (a : T) : (tile k a).flatMap rule = tile (k+1) a := by
      rw [show k+1=1+k by omega,tile_add]
      have one (b : T) : tile 1 b=rule b := by simp [tile]
      exact List.flatMap_congr (fun b _ => (one b).symm)
    exact List.flatMap_congr (fun a _ => h a)

abbrev P (i : ℕ) := tile (i+1) 1

lemma attached (i : ℕ) : (P i).map bit <+: iter (i+1) := by
  obtain ⟨_,_,hp⟩ := represented (i+1)
  rw [←List.map_map,stages] at hp
  simpa [P,(erased i).1] using hp

lemma nested_succ (i : ℕ) : P i <+: P (i+1) := ⟨_,(root_append i).symm⟩

lemma nested {i j : ℕ} (h : i≤j) : P i <+: P j := by
  induction j,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (nested_succ j)

def live (t : T) : Bool := !(t.val ∈ [0,2,19,22])
lemma survives : ∀ t : T, live t → ∃ s∈rule t, live s := by decide +kernel
lemma persistent (k : ℕ) (t : T) (h : live t) : ∃ s∈tile k t, live s := by
  induction k generalizing t with
  | zero => exact ⟨t,by simp [tile],h⟩
  | succ k ih =>
    obtain ⟨a,ha,hh⟩ := survives t h
    obtain ⟨s,hs,h'⟩ := ih a hh
    exact ⟨s,List.mem_flatMap.mpr ⟨a,ha,hs⟩,h'⟩

lemma enough (i : ℕ) : i < (P i).length := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨s,hs,_⟩ := persistent (i+1) 3 (by decide)
    have pos := List.length_pos_of_mem hs
    change _ < (tile (i+1+1) 1).length
    rw [root_append,List.length_append]
    change i < (tile (i+1) 1).length at ih
    omega

lemma W_digit (k i : ℕ) (hi : i<(P k).length) : W i=bit ((P k)[i]) := by
  have hn := enough i
  have v := (attached i).getElem (i:=i) (by simpa using hn)
  have elen : i < (iter (i+1)).length := (by simpa using hn : i<((P i).map bit).length).trans_le (attached i).length_le
  rw [W,List.getD_eq_getElem _ _ elen,←v,List.getElem_map]
  rcases le_total i k with h|h
  · rw [(nested h).getElem hn]
  · rw [(nested h).getElem hi]

def Z (n : ℕ) := Nat.count (fun i => W i=0) n

lemma counted (k N : ℕ) (h : N≤(P k).length) : Z N=z ((P k).take N) := by
  induction N with
  | zero => simp [Z,z]
  | succ n ih =>
    have hin : n<(P k).length := by omega
    have e := ih (by omega)
    have pre : (P k).take (n+1) = (P k).take n ++ [(P k)[n]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem hin];rfl
    rw [show Z (n+1)=Z n+(if W n=0 then 1 else 0) from Nat.count_succ _ n,
      e,pre,z_append,W_digit k n hin]
    simp [z,List.count_singleton]


def pop (u : List T) := u.countP live
lemma grow_four : ∀ t : T, live t → 2 ≤ pop (tile 4 t) := by decide +kernel

lemma pop_expand (s : List T) : 2*pop s ≤ pop (s.flatMap (tile 4)) := by
  induction s with
  | nil => decide
  | cons t s ih =>
    simp only [pop,List.countP_cons,List.flatMap_cons,List.countP_append] at *
    by_cases h : live t
    · have q := grow_four t h
      unfold pop at q
      simp [h]; omega
    · simp [h]; omega

lemma exponential (j : ℕ) : 2^j ≤ (tile (24+4*j) 1).length := by
  have qq : ∀ i : ℕ, 2^i ≤ pop (tile (24+4*i) 1) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨s,hs,hh⟩ := persistent 24 1 (by decide)
      exact List.countP_pos_iff.mpr ⟨s,hs,hh⟩
    | succ i ih =>
      rw [show 24+4*(i+1)=4+(24+4*i) by omega,tile_add,pow_succ]
      exact (show 2^i*2≤2*pop (tile (24+4*i) 1) by omega).trans (pop_expand _)
  exact (qq j).trans List.countP_le_length

end Narayana

namespace Narayana
open OMA.S_oeis_a289114

def ones (u : List T) := (u.map bit).count 1
def award (u : List T) : ℤ := 7*(ones u:ℤ)-2*(u.length:ℤ)

lemma ones_append (u v : List T) : ones (u++v)=ones u+ones v := by simp [ones,List.count_append]
lemma award_append (u v : List T) : award (u++v)=award u+award v := by simp [award,ones_append];ring

lemma four_cert : ∀ t : T, (tile 4 t).length≤18 ∧ 0≤award (tile 4 t) ∧
    ∀ i : Fin 19, -5 ≤ award ((tile 4 t).take i.val) := by decide +kernel

lemma initial_cert : ∀ i : Fin 18,
    let u := (tile 4 1).take i.val
    (u.map bit).getLast?=some 1 →
    0≤award u ∧ (award u=0 → ones u=2 ∨ ones u=4) := by decide +kernel

lemma small_prefix {t : T} {u : List T} (h : u <+: tile 4 t) : -5≤award u := by
  have hi : u.length<19 := by have := h.length_le.trans (four_cert t).1;omega
  have b := (four_cert t).2.2 ⟨u.length,hi⟩
  simpa only [←List.prefix_iff_eq_take.mp h] using b

lemma link_floor (s : List T) (p : List T) (hp : p <+: s.flatMap (tile 4)) : -5≤award p := by
  induction s generalizing p with
  | nil => simp at hp;subst p;decide
  | cons a s ih =>
    rw [List.flatMap_cons] at hp
    rcases prefix_split hp with h | ⟨u,hu,rfl⟩
    · exact small_prefix h
    · rw [award_append]
      linarith [(four_cert a).2.1,ih u hu]

def block (j : ℕ) := tile (24+4*j) 1
lemma block_eq (j : ℕ) : block j=P (23+4*j) := by unfold block P;rw [show 23+4*j+1=24+4*j by omega]

lemma cut (j : ℕ) : ∃ v : List T, block j=tile 4 1 ++ v.flatMap (tile 4) := by
  have hstart : ([0,1]:List T) <+: P (19+4*j) :=
    (show ([0,1]:List T) <+: P 0 from ⟨[2,3],rfl⟩).trans (nested (Nat.zero_le _))
  obtain ⟨v,hv⟩ := hstart
  refine ⟨v,?_⟩
  unfold block
  rw [show 24+4*j=4+((19+4*j)+1) by omega,tile_add]
  change (P (19+4*j)).flatMap (tile 4)=_
  rw [←hv]; rfl

lemma cap_prefix (j : ℕ) (u : List T) (hu : u <+: block j) (hh : (u.map bit).getLast?=some 1) :
    0≤award u ∧ (award u=0 → ones u=2 ∨ ones u=4) := by
  obtain ⟨v,hv⟩ := cut j
  rw [hv] at hu
  rcases prefix_split hu with h | ⟨p,hp,rfl⟩
  · have hi : u.length<18 := by have := h.length_le.trans (show (tile 4 1).length≤17 by decide);omega
    have c := initial_cert ⟨u.length,hi⟩
    simpa only [←List.prefix_iff_eq_take.mp h] using c (by simpa only [←List.prefix_iff_eq_take.mp h] using hh)
  · have f : award (tile 4 1)=8 := by decide
    rw [award_append,f]
    have low := link_floor v p hp
    constructor
    · omega
    · intro h;omega

lemma whole_block (j : ℕ) : 0≤award (block j) := by
  obtain ⟨v,hv⟩ := cut j
  rw [hv,award_append,show award (tile 4 1)=8 by decide]
  have lo := link_floor v _ (List.prefix_refl _)
  omega

def O (n : ℕ) := Nat.count (fun i => W i=1) n

lemma count_ones (k N : ℕ) (h : N≤(P k).length) : O N=ones ((P k).take N) := by
  induction N with
  | zero => simp [O,ones]
  | succ n ih =>
    have hin : n<(P k).length := by omega
    have pre : (P k).take (n+1)=(P k).take n ++ [(P k)[n]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem hin];rfl
    rw [show O (n+1)=O n+(if W n=1 then 1 else 0) from Nat.count_succ _ n,
      ih (by omega),pre,ones_append,W_digit k n hin]
    simp [ones,List.count_singleton]

lemma count_block (j : ℕ) : O (block j).length=ones (block j) := by
  rw [block_eq]
  simpa using count_ones (23+4*j) (P (23+4*j)).length (by rfl)

lemma many (n j : ℕ) (h : 4*n≤2^j) : n≤ones (block j) := by
  have len : 4*n ≤ (block j).length := h.trans (exponential j)
  have whole := whole_block j
  unfold award at whole
  omega

lemma infinite_ones : (Set.ofPred (fun i => W i=1)).Infinite := by
  intro hf
  let n := hf.toFinset.card+1
  have h := many n (Nat.log 2 (4*n)+1) (Nat.lt_pow_succ_log_self (by decide : 1<2) (4*n)).le
  have hc := Nat.count_le_card hf (block (Nat.log 2 (4*n)+1)).length
  change O _ ≤ _ at hc
  rw [count_block] at hc
  dsimp [n] at h hc
  omega

lemma counts_sum (u : List T) : z u+ones u=u.length := by
  induction u with
  | nil => decide
  | cons t u ih =>
    have b : ∀ s:T, bit s=0 ∨ bit s=1 := by decide
    rcases b t with h|h <;> simp [z,ones,List.count_cons,h] at ih ⊢ <;> omega

end Narayana

namespace Narayana
open OMA.S_oeis_a289114

noncomputable def slope : ℝ := m/(m-1)
lemma slope_id : slope*(m-1)=m := div_mul_cancel₀ _ (by linarith [digits.1])
lemma slope_digits : 1.87115 < slope ∧ slope < 1.87117 := by
  have mp : 0 < m-1 := by linarith [digits.1]
  unfold slope
  constructor
  · apply (lt_div_iff₀ mp).mpr; linarith [digits.2]
  · apply (div_lt_iff₀ mp).mpr; linarith [digits.1]

lemma one_positions (n j : ℕ) (hn : 1≤n) (hj : 4*n≤2^j) :
    (0 < (a n:ℝ)-slope*n ∧ (a n:ℝ)-slope*n ≤ 600000+60*j) ∧
    (2*a n ≤ 7*n ∧ (2*a n=7*n → n=2 ∨ n=4)) := by
  have nz := many n j hj
  let i := Nat.nth (fun i => W i=1) (n-1)
  have cnt : n-1 < Nat.count (fun i => W i=1) (block j).length := by
    change n-1<O _
    rw [count_block];omega
  have hin : i<(block j).length := Nat.nth_lt_of_lt_count cnt
  have idx : a n=i+1 := rfl
  have win : W i=1 := Nat.nth_mem_of_infinite infinite_ones _
  let u := (block j).take (a n)
  have inside : a n≤(block j).length := by omega
  have olen : u.length=a n := List.length_take_of_le inside
  have cfg : O (a n)=n := by unfold a O;rw [Nat.count_nth_succ_of_infinite infinite_ones];omega
  have rank : ones u=n := by
    dsimp [u];rw [block_eq,←count_ones,cfg]
    simpa [←block_eq] using inside
  have last : (u.map bit).getLast?=some 1 := by
    have eq := W_digit (23+4*j) i (by simpa [←block_eq] using hin)
    have b : bit ((block j)[i])=1 := by rw [←win];simpa [block_eq] using eq.symm
    dsimp [u]
    have pr : (block j).take (i+1)=(block j).take i ++ [(block j)[i]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem hin];rfl
    rw [idx,pr,List.map_append,List.map_singleton,List.getLast?_concat,b]
  have hp : u <+: block j := List.take_prefix _ _
  obtain ⟨cap,tie⟩ := cap_prefix j u hp last
  simp only [award,rank,olen] at cap tie
  have zz : 0<z u := by
    have q : Z (a n)=z u := by
      dsimp [u];rw [block_eq];apply counted;simpa [←block_eq] using inside
    have one : Z 1=1 := by decide +kernel
    have le : Z 1≤Z (a n) := Nat.count_monotone _ (by omega)
    omega
  have h := root_prefix (4*j) u hp
  have pos := h.1 zz
  have up := h.2
  have eqz : (z u:ℝ)+(n:ℝ)=(a n:ℝ) := by exact_mod_cast (show z u+n=a n by simpa [rank,olen] using counts_sum u)
  have calcw : wt u=(m-1)*((a n:ℝ)-slope*n) := by
    unfold wt;rw [olen]
    linear_combination m*eqz+(n:ℝ)*slope_id
  rw [calcw] at pos up
  have mp : 0 < m-1 := by linarith [digits.1]
  have d : 0<(a n:ℝ)-slope*n := pos_of_mul_pos_right pos mp.le
  have more := mul_nonneg (show 0≤(m-1)-1 by linarith [digits.1]) d.le
  push_cast at up
  exact ⟨⟨d,by nlinarith only [up,more]⟩,⟨by omega,fun q => tie (by omega)⟩⟩

lemma cap (n : ℕ) (h : 1≤n) : 2*a n ≤ 7*n ∧ (2*a n=7*n → n=2 ∨ n=4) :=
  (one_positions n _ h (Nat.lt_pow_succ_log_self (by decide : 1<2) (4*n)).le).2

lemma first_equalities : a 2=7 ∧ a 4=14 := by
  have h2 := Nat.nth_count (p:=fun i => W i=1) (show W 6=1 by decide +kernel)
  have h4 := Nat.nth_count (p:=fun i => W i=1) (show W 13=1 by decide +kernel)
  change Nat.nth _ 1=6 at h2
  change Nat.nth _ 3=13 at h4
  simp [a,h2,h4]

lemma extrema (n : ℕ) (hn : 1≤n) :
    slope < (a n:ℝ)/(n:ℝ) ∧ (a n:ℝ)/(n:ℝ) ≤ 7/2 ∧
    ((a n:ℝ)/(n:ℝ)=7/2 ↔ n=2 ∨ n=4) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨⟨lo,_⟩,h,tie⟩ := one_positions n _ hn (Nat.lt_pow_succ_log_self (by decide : 1<2) (4*n)).le
  have hr : 2*(a n:ℝ) ≤ 7*n := by exact_mod_cast h
  refine ⟨(lt_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by linarith),?_⟩
  constructor
  · intro he
    have e := (div_eq_iff (ne_of_gt pos)).mp he
    apply tie
    exact_mod_cast (show 2*(a n:ℝ)=7*n by linarith)
  · rintro (rfl|rfl) <;> norm_num [first_equalities.1,first_equalities.2]

end Narayana

namespace Narayana
open OMA.S_oeis_a289114 Filter Topology

lemma square_pow (j : ℕ) (h : 4≤j) : j^2 ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ 2 j]
    have d := Nat.mul_le_mul_left j h
    nlinarith

lemma frequency : Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 slope) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let Q := 240/ε
  have eq : ε*Q=240 := by dsimp [Q];field_simp
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(600300+30*Q)/ε)
  refine ⟨N+1,?_⟩
  intro n hn
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let s := Nat.sqrt (4*n)
  have sq : (s:ℝ)^2 ≤ 4*n := by exact_mod_cast Nat.sqrt_le' (4*n)
  have enough : 4*n≤2^(s+5) := by
    have q := Nat.lt_succ_sqrt (4*n)
    change 4*n < (s+1)*(s+1) at q
    exact (show 4*n≤(s+5)^2 by nlinarith).trans (square_pow _ (by omega))
  have bound := (one_positions n (s+5) (by omega) enough).1
  push_cast at bound
  have young : 480*(s:ℝ) ≤ 4*ε*n+240*Q := calc
    480*(s:ℝ) = (ε*Q)*(2*s) := by rw [eq]; ring
    _ = ε*(2*Q*s) := by ring
    _ ≤ ε*(4*n+Q*Q) := mul_le_mul_of_nonneg_left (by nlinarith only [sq,sq_nonneg ((s:ℝ)-Q)]) hε.le
    _ = 4*ε*n+(ε*Q)*Q := by ring
    _ = _ := by rw [eq]
  have th := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast (show N≤n by omega) : (N:ℝ)≤n))
  have lo : slope < (a n:ℝ)/(n:ℝ) := (lt_div_iff₀ pos).mpr (by linarith [bound.1])
  have hi : (a n:ℝ)/(n:ℝ) < slope+ε := (div_lt_iff₀ pos).mpr (by nlinarith only [bound.2,young,th])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith


theorem intended :
    r^3=r^2+1 ∧ (1.87 < slope ∧ slope < 1.88) ∧
    Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 slope) ∧
    (∀ n : ℕ, 1≤n →
      (-2 < slope-(a n:ℝ)/(n:ℝ) ∧ slope-(a n:ℝ)/(n:ℝ) < 0) ∧
      ((a n:ℝ)/(n:ℝ) ≤ 7/2 ∧ ((a n:ℝ)/(n:ℝ)=7/2 ↔ n=2 ∨ n=4))) ∧ a 2=7 ∧ a 4=14 := by
  have h:=root_spec.2
  unfold poly at h
  refine ⟨by linarith,⟨by linarith [slope_digits.1],by linarith [slope_digits.2]⟩,frequency,?_,first_equalities⟩
  intro n hn
  obtain ⟨l,u,t⟩ := extrema n hn
  exact ⟨⟨by linarith [slope_digits.1],by linarith⟩,u,t⟩

end Narayana

-- Previous refutation of the literal registered inequality: https://github.com/lefttosolve2/open-math-agents/pull/45849

-- Shorter proof: the statement is closed by one automation call.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289114.main) := by aesop
