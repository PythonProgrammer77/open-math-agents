import OMAStatements.S_oeis_a285352

/-!
# The positions of the zeros in Kimberling's A284932

ComplementGaps.intended identifies the exact limiting ratio in A285352 and
proves both corrected strict bounds at every positive index. The transferred
A285303 argument treats ones in the same word. The original literal refutation
is credited at the end and the corrected result uses the upstream zero positions.
Source: https://oeis.org/A285352
-/

/-! Transfer of the checked one-position theorem for A285303 to the same registered word.
Source: https://github.com/PythonProgrammer77/open-math-agents/commit/afeb1987b237da37a31fe0a68171e8edba9636da
-/
namespace TransferredOnes
abbrev step := OMA.S_oeis_a285352.step
abbrev iter := OMA.S_oeis_a285352.iter
abbrev W := OMA.S_oeis_a285352.W
noncomputable def a (n : ℕ) := Nat.nth (fun i => W i = 1) (n-1) + 1
end TransferredOnes

namespace ZeroGaps
open TransferredOnes

inductive Letter | A | B | C | D deriving DecidableEq, Repr
open Letter

def tile : Letter → List ℕ
  | A => [1]
  | B => [1,0]
  | C => [1,0,0]
  | D => [1,0,0,0]

def sub : Letter → List Letter
  | A => [B]
  | B => [C]
  | C => [D,A]
  | D => [D,B]

def enc (l : List Letter) := l.flatMap tile
def morph (l : List Letter) := l.flatMap sub

lemma step_enc (l : List Letter) : step (enc l) = enc (morph l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h : step (tile t ++ enc l) = enc (sub t) ++ step (enc l) := by
      cases l with
      | nil => cases t <;> rfl
      | cons a l => cases t <;> cases a <;> rfl
    simpa [enc,morph,List.flatMap_append] using h.trans (congrArg (enc (sub t) ++ ·) ih)

def gen : ℕ → Letter → List Letter
  | 0, t => [t]
  | k+1, t => (sub t).flatMap (gen k)

lemma grow (k : ℕ) (t : Letter) : morph (gen k t) = gen (k+1) t := by
  induction k generalizing t with
  | zero => simp [gen,morph]
  | succ k ih =>
    change ((sub t).flatMap (gen k)).flatMap sub = _
    simp only [List.flatMap_assoc]
    exact congrArg (List.flatMap · (sub t)) (funext ih)

def blocks : ℕ → List Letter
  | 0 => []
  | n+1 => blocks n ++ gen n A

lemma grow_blocks (n : ℕ) : A :: morph (blocks n) = blocks (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A :: morph (blocks n ++ gen n A) = blocks (n+1) ++ gen (n+1) A
    rw [show morph (blocks n ++ gen n A) = morph (blocks n) ++ morph (gen n A) from List.flatMap_append, grow, ← ih]
    rfl

lemma iter_eq (n : ℕ) : iter n = [0,0] ++ enc (blocks n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n+1) = step (iter n) from rfl,ih,← grow_blocks]
    change 0 :: 0 :: 1 :: step (enc (blocks n)) = 0 :: 0 :: 1 :: enc (morph (blocks n))
    rw [step_enc]

lemma gen_add (k n : ℕ) (t : Letter) :
    gen (k+n) t = (gen n t).flatMap (gen k) := by
  induction n generalizing t with
  | zero => simp [gen]
  | succ n ih =>
    simp only [Nat.add_succ,gen,List.flatMap_assoc]
    exact congrArg (List.flatMap · (sub t)) (funext ih)

lemma blocks_add (k n : ℕ) :
    blocks (k+n) = blocks k ++ (blocks n).flatMap (gen k) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [Nat.add_succ,blocks,ih,gen_add]; simp [blocks,List.flatMap_append]

end ZeroGaps

namespace ZeroGaps
open Letter Filter Topology

def width (t : Letter) : ℕ := (tile t).length
noncomputable def lambdaPoly (r : ℝ) := r^4-r^3-2*r+1

lemma exists_root : ∃ r ∈ Set.Icc (1.55897:ℝ) 1.55899, lambdaPoly r = 0 := by
  apply intermediate_value_Icc (a:=(1.55897:ℝ)) (b:=1.55899) (f:=lambdaPoly) (by norm_num) (by unfold lambdaPoly; fun_prop)
  constructor <;> norm_num [lambdaPoly]

lemma root_digits {r : ℝ} (h : r ∈ Set.Icc (1.55897:ℝ) 1.55899) :
    2.78 < r^3-1 ∧ r^3-1 < 2.79 := by
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.55897) h.1 3
  have hi := pow_le_pow_left₀ (by linarith [h.1] : 0 ≤ r) h.2 3
  constructor <;> linarith

def transfer (v : Letter → ℝ) : Letter → ℝ
  | A => v B
  | B => v C
  | C => v D + v A
  | D => v D + v B

noncomputable def orbit : ℕ → (Letter → ℝ) → Letter → ℝ
  | 0, v => v
  | k+1,v => transfer (orbit k v)

noncomputable def balance (r : ℝ) (v : Letter → ℝ) :=
  (r-1)*v A + r^2*(r-1)*v B + r*(r-1)*v C + r*v D

lemma balance_step {r : ℝ} (hr : lambdaPoly r = 0) (v : Letter → ℝ) :
    balance r (transfer v) = r*balance r v := by
  unfold lambdaPoly at hr
  unfold balance
  simp only [transfer]
  linear_combination -(v B)*hr

noncomputable def dev (r : ℝ) (t : Letter) := (width t : ℝ) - (r^3-1)

lemma balance_orbit {r : ℝ} (hr : lambdaPoly r = 0) (k : ℕ) :
    balance r (orbit k (dev r)) = 0 := by
  induction k with
  | zero =>
    simp only [orbit,balance,dev,width,tile,List.length_cons,List.length_nil]
    push_cast
    unfold lambdaPoly at hr
    linear_combination -(r^2+r+2)*hr
  | succ k ih => rw [orbit,balance_step hr,ih,mul_zero]

lemma has_nonpos {r : ℝ} (hr : 1 < r) {v : Letter → ℝ} (hz : balance r v = 0) :
    ∃ t, v t ≤ 0 := by
  by_contra! h
  have h0 := h A
  have h1 := h B
  have h2 := h C
  have h3 := h D
  have g : 0 < r-1 := by linarith
  have p : 0 < r := by linarith
  have : 0 < balance r v := by unfold balance; positivity
  linarith

def weight : Letter → ℝ
  | A => 100
  | B => 156
  | C => 243
  | D => 279

noncomputable def six (v : Letter → ℝ) : Letter → ℝ
  | A => 2*v A+v B+v C+3*v D
  | B => v A+5*v B+v C+4*v D
  | C => v A+5*v B+5*v C+5*v D
  | D => 3*v A+5*v B+4*v C+7*v D

lemma orbit_six (k : ℕ) (v : Letter → ℝ) (t : Letter) :
    orbit (k+6) v t = six (orbit k v) t := by
  cases t <;> simp [orbit,transfer,six] <;> ring

lemma six_upper {v : Letter → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, v t ≤ b * weight t) (hneg : ∃ j, v j ≤ 0) (t : Letter) :
    six v t ≤ 14*b*weight t := by
  obtain ⟨j,hj⟩ := hneg
  have h0 := h A
  have h1 := h B
  have h2 := h C
  have h3 := h D
  simp only [weight] at h0 h1 h2 h3
  cases t <;> cases j <;> simp only [six,weight] <;> linarith

lemma six_lower {v : Letter → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, b*weight t ≤ v t) (t : Letter) :
    (57/4:ℝ)*b*weight t ≤ six v t := by
  have h0 := h A
  have h1 := h B
  have h2 := h C
  have h3 := h D
  simp only [weight] at h0 h1 h2 h3
  cases t <;> simp only [six,weight] <;> linarith

lemma six_neg (v : Letter → ℝ) (t : Letter) : six (fun j => -v j) t = -six v t := by
  cases t <;> simp only [six] <;> ring

lemma error_control {r : ℝ} (hr : lambdaPoly r = 0) (h : r ∈ Set.Icc (1.55897:ℝ) 1.55899)
    (n : ℕ) (t : Letter) : |orbit (6*n) (dev r) t| ≤ 14^n * weight t := by
  induction n generalizing t with
  | zero =>
    have hm := root_digits h
    cases t <;> norm_num [orbit,dev,width,tile,weight,abs_le] <;> constructor <;> linarith [hm.1,hm.2]
  | succ n ih =>
    rw [Nat.mul_succ,orbit_six,pow_succ]
    let v := orbit (6*n) (dev r)
    have hz : balance r v = 0 := balance_orbit hr _
    have hn : balance r (fun j => -v j) = 0 := by unfold balance at *; linarith
    have h1 : 1 < r := by linarith [h.1]
    apply abs_le.mpr
    constructor
    · have g := six_upper (v:=fun j => -v j) (b:=14^n) (by positivity)
          (fun j => by have := (abs_le.mp (ih j)).1; dsimp [v]; linarith)
          (has_nonpos h1 hn) t
      rw [six_neg] at g
      change -(14^n*14*weight t) ≤ six v t
      linarith
    · have g := six_upper (by positivity : 0 ≤ (14:ℝ)^n) (fun j => (abs_le.mp (ih j)).2)
          (has_nonpos h1 hz) t
      linarith

lemma count_control (n : ℕ) (t : Letter) :
    (57/4:ℝ)^n * weight t ≤ orbit (6*n) (fun _ => 300) t := by
  induction n generalizing t with
  | zero => cases t <;> norm_num [orbit,weight]
  | succ n ih =>
    rw [Nat.mul_succ,orbit_six,pow_succ]
    have g := six_lower (by positivity : 0 ≤ (57/4:ℝ)^n) ih t
    linarith

end ZeroGaps

namespace ZeroGaps
open Letter TransferredOnes

def span (l : List Letter) := (enc l).length
@[simp] lemma span_nil : span [] = 0 := rfl
@[simp] lemma span_append (u v : List Letter) : span (u++v) = span u+span v := by simp [span,enc,List.flatMap_append]
@[simp] lemma span_cons (t : Letter) (l : List Letter) : span (t::l) = (tile t).length+span l := by simp [span,enc]

lemma size_span (l : List Letter) : l.length ≤ span l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h : 0 < (tile t).length := by cases t <;> decide
    simp only [List.length_cons,span_cons]
    omega

lemma gen_pos (k : ℕ) (t : Letter) : 0 < (gen k t).length := by
  induction k generalizing t with
  | zero => simp [gen]
  | succ k ih => cases t <;> simp [gen,sub] <;> have := ih B <;> have := ih C <;> have := ih D <;> omega

lemma size_blocks (n : ℕ) : n ≤ (blocks n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [blocks,List.length_append]
    have := gen_pos n A
    omega

def pre (n : ℕ) := (blocks n).take n
@[simp] lemma len_pre (n : ℕ) : (pre n).length = n := by simp [pre,Nat.min_eq_left (size_blocks n)]

lemma stable {n N : ℕ} (h : n ≤ N) : (blocks N).take n = pre n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [blocks_add,List.take_append_of_le_length (size_blocks n)]
  rfl

def pos (n : ℕ) := 2 + span (pre n)

lemma pos_mono : StrictMono pos := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : n < (blocks (n+1)).length := by have := size_blocks (n+1); omega
  have u : pre (n+1) = pre n ++ [(blocks (n+1))[n]] := by
    change (blocks (n+1)).take (n+1) = _
    rw [List.take_succ_eq_append_getElem h,stable (Nat.le_succ _)]
  have v := size_span [(blocks (n+1))[n]]
  simp only [List.length_cons,List.length_nil] at v
  unfold pos
  rw [u,span_append]
  omega

lemma get_tile {t : Letter} {i : ℕ} (h : i < (tile t).length) :
    (tile t).getD i 0 = 1 ↔ i = 0 := by
  have h4 : i < 4 := by cases t <;> simp [tile] at h <;> omega
  interval_cases i <;> cases t <;> decide

lemma get_enc (l : List Letter) (i : ℕ) :
    (enc l).getD i 0 = 1 ↔ ∃ j < l.length, i = span (l.take j) := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons t l ih =>
    change ((tile t) ++ enc l).getD i 0 = 1 ↔ _
    by_cases hi : i < (tile t).length
    · rw [List.getD_append _ _ _ _ hi,get_tile hi]
      constructor
      · rintro rfl; exact ⟨0,by simp,by simp⟩
      · rintro ⟨j,hj,he⟩
        cases j with
        | zero => simpa using he
        | succ j => simp only [List.take_succ_cons,span_cons] at he; omega
    · have ht : (tile t).length ≤ i := by omega
      rw [List.getD_append_right _ _ _ _ ht,ih]
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨j+1,by simpa using hj,by simp only [List.take_succ_cons,span_cons]; omega⟩
      · rintro ⟨j,hj,he⟩
        cases j with
        | zero =>
          have hp : 0 < (tile t).length := by cases t <;> decide
          simp at he
          omega
        | succ j => exact ⟨j,by simpa using hj,by simp only [List.take_succ_cons,span_cons] at he; omega⟩

lemma word_ones (i : ℕ) : W i = 1 ↔ ∃ j, i = pos j := by
  change (iter (i+1)).getD i 0 = 1 ↔ _
  rw [iter_eq]
  by_cases hi : i < 2
  · interval_cases i <;> simp only [List.cons_append,List.nil_append] <;>
      simp [pos] <;> intro j <;> omega
  · rw [List.getD_append_right _ _ _ _ (by simpa using (show 2 ≤ i by omega)),get_enc]
    change (∃ j < (blocks (i+1)).length, i-2 = span ((blocks (i+1)).take j)) ↔ _
    constructor
    · rintro ⟨j,hj,h⟩
      have e := size_span ((blocks (i+1)).take j)
      rw [List.length_take,Nat.min_eq_left hj.le] at e
      have hji : j ≤ i+1 := by omega
      rw [stable hji] at h
      exact ⟨j,by unfold pos; omega⟩
    · rintro ⟨j,h⟩
      have e := size_span (pre j)
      rw [len_pre] at e
      unfold pos at h
      have hji : j ≤ i+1 := by omega
      exact ⟨j,by have := size_blocks (i+1); omega,by rw [stable hji]; omega⟩

lemma nth_ones : Nat.nth (fun i => W i = 1) = pos := by
  have he : Set.ofPred (fun i => W i = 1) = Set.range pos := by
    ext i
    change W i = 1 ↔ ∃ j, pos j = i
    rw [word_ones]; simp only [eq_comm]
  have hinf := he ▸ Set.infinite_range_of_injective pos_mono.injective
  exact ((Nat.nth_strictMono hinf).range_inj pos_mono).mp ((Nat.range_nth_of_infinite hinf).trans he)

lemma a_succ (n : ℕ) : a (n+1) = 3+span (pre n) := by
  simp [a,nth_ones,pos]; omega

end ZeroGaps

namespace ZeroGaps
open Letter

lemma whole_sub (t : Letter) : 2*(sub t).length ≤ span (sub t) ∧ span (sub t) ≤ 3*(sub t).length := by
  cases t <;> decide

lemma prefix_sub (t : Letter) (n : ℕ) :
    2*((sub t).take n).length ≤ span ((sub t).take n) ∧
    span ((sub t).take n) ≤ 3*((sub t).take n).length + 1 := by
  by_cases h : (sub t).length ≤ n
  · rw [List.take_of_length_le h]
    have := whole_sub t
    omega
  · have hn : n < 2 := by
      have : (sub t).length ≤ 2 := by cases t <;> decide
      omega
    interval_cases n <;> cases t <;> decide

lemma crude_list (l : List Letter) (n : ℕ) :
    2*((morph l).take n).length ≤ span ((morph l).take n) ∧
    span ((morph l).take n) ≤ 3*((morph l).take n).length+1 := by
  induction l generalizing n with
  | nil => simp [morph]
  | cons t l ih =>
    change 2*(((sub t) ++ morph l).take n).length ≤ _ ∧ _ ≤ 3*(((sub t) ++ morph l).take n).length+1
    change 2*(((sub t) ++ morph l).take n).length ≤ span (((sub t) ++ morph l).take n) ∧ span (((sub t) ++ morph l).take n) ≤ _
    by_cases h : n ≤ (sub t).length
    · rw [List.take_append_of_le_length h]
      exact prefix_sub t n
    · rw [List.take_append,List.take_of_length_le (by omega : (sub t).length ≤ n),span_append,List.length_append]
      have := whole_sub t
      have := ih (n-(sub t).length)
      omega

lemma crude (n : ℕ) : 2*n ≤ span (pre n)+1 ∧ span (pre n) ≤ 3*n := by
  cases n with
  | zero => decide
  | succ n =>
    have e : pre (n+1) = A :: (morph (blocks n)).take n := by
      unfold pre
      rw [← grow_blocks]
      rfl
    have u := len_pre (n+1)
    rw [e,List.length_cons] at u
    rw [e,span_cons]
    have := crude_list (blocks n) n
    change 2*(n+1) ≤ (1+span ((morph (blocks n)).take n))+1 ∧
      1+span ((morph (blocks n)).take n) ≤ 3*(n+1)
    omega

lemma position_bounds (n : ℕ) (hn : 1 ≤ n) :
    2*n ≤ TransferredOnes.a n ∧ TransferredOnes.a n ≤ 3*n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [a_succ]
  have := crude k
  omega
end ZeroGaps

namespace ZeroGaps
open Letter Filter Topology

noncomputable def value (v : Letter → ℝ) (l : List Letter) := (l.map v).sum
@[simp] lemma value_append (v : Letter → ℝ) (a b : List Letter) :
    value v (a++b) = value v a + value v b := by simp [value]
@[simp] lemma value_cons (v : Letter → ℝ) (a : Letter) (b : List Letter) :
    value v (a::b) = v a + value v b := by simp [value]
@[simp] lemma value_nil (v : Letter → ℝ) : value v [] = 0 := rfl

lemma value_gen (v : Letter → ℝ) (k : ℕ) (t : Letter) : value v (gen k t) = orbit k v t := by
  induction k generalizing t with
  | zero => simp [gen,orbit]
  | succ k ih => cases t <;> simp [gen,sub,orbit,transfer,ih]

lemma value_count (l : List Letter) : value (fun _ => 300) l = 300*(l.length:ℝ) := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih]; ring

noncomputable def err (m : ℝ) (l : List Letter) := (span l:ℝ) - m*(l.length:ℝ)
@[simp] lemma err_append (m : ℝ) (a b : List Letter) : err m (a++b) = err m a+err m b := by
  simp [err]; ring

lemma value_dev (r : ℝ) (l : List Letter) : value (dev r) l = err (r^3-1) l := by
  induction l with
  | nil => simp [err]
  | cons t l ih =>
    simp [ih,err,dev,width]
    ring

lemma blocks_accurate {r : ℝ} (hr : lambdaPoly r = 0) (hi : r ∈ Set.Icc (1.55897:ℝ) 1.55899)
    (n : ℕ) (t : Letter) :
    |err (r^3-1) (gen (6*n) t)| ≤ 300*(56/57:ℝ)^n*((gen (6*n) t).length:ℝ) := by
  have h := error_control hr hi n t
  have g := count_control n t
  rw [← value_gen,value_dev] at h
  rw [← value_gen,value_count] at g
  calc
    _ ≤ 14^n * weight t := h
    _ = (56/57:ℝ)^n * ((57/4:ℝ)^n * weight t) := by rw [← mul_assoc,← mul_pow]; norm_num
    _ ≤ (56/57:ℝ)^n * (300*((gen (6*n) t).length:ℝ)) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by ring

lemma span_upper (l : List Letter) : span l ≤ 4*l.length := by
  induction l with
  | nil => decide
  | cons t l ih =>
    have ht : (tile t).length ≤ 4 := by cases t <;> decide
    simp only [span_cons,List.length_cons]
    omega

lemma abs_err_le (m : ℝ) (hm : 0 ≤ m ∧ m ≤ 3) (l : List Letter) :
    |err m l| ≤ 4*(l.length:ℝ) := by
  have g : (span l:ℝ) ≤ 4*(l.length:ℝ) := by exact_mod_cast span_upper l
  apply abs_le.mpr
  unfold err
  have h3 := mul_le_mul_of_nonneg_right hm.2 (Nat.cast_nonneg (α:=ℝ) l.length)
  have h0 := mul_nonneg hm.1 (Nat.cast_nonneg (α:=ℝ) l.length)
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (span l), Nat.cast_nonneg (α:=ℝ) l.length]

def blockMax (k : ℕ) := (gen k A).length + (gen k B).length + (gen k C).length + (gen k D).length

lemma le_blockMax (k : ℕ) (t : Letter) : (gen k t).length ≤ blockMax k := by
  cases t <;> unfold blockMax <;> omega

lemma approx_take {m e : ℝ} (hm : 0 ≤ m ∧ m ≤ 3) (he : 0 ≤ e) (k : ℕ)
    (h : ∀ t, |err m (gen k t)| ≤ e*((gen k t).length:ℝ)) (l : List Letter) (n : ℕ) :
    |err m ((l.flatMap (gen k)).take n)| ≤
       e*(((l.flatMap (gen k)).take n).length:ℝ) + 4*(blockMax k:ℝ) := by
  induction l generalizing n with
  | nil => simp [err]
  | cons t l ih =>
    rw [List.flatMap_cons]
    by_cases hn : n ≤ (gen k t).length
    · rw [List.take_append_of_le_length hn]
      have hlen : ((gen k t).take n).length ≤ blockMax k := by
        rw [List.length_take]; exact (min_le_right ..).trans (le_blockMax k t)
      have hh : (((gen k t).take n).length:ℝ) ≤ blockMax k := by exact_mod_cast hlen
      linarith [abs_err_le m hm ((gen k t).take n),
        mul_nonneg he (Nat.cast_nonneg (α:=ℝ) ((gen k t).take n).length)]
    · rw [List.take_append,List.take_of_length_le (by omega : (gen k t).length ≤ n),err_append,List.length_append,Nat.cast_add,mul_add]
      exact (abs_add_le ..).trans (by linarith [h t,ih (n-(gen k t).length)])

lemma approx_pre {m e : ℝ} (hm : 0 ≤ m ∧ m ≤ 3) (he : 0 ≤ e) (k : ℕ)
    (h : ∀ t, |err m (gen k t)| ≤ e*((gen k t).length:ℝ)) (n : ℕ) :
    |err m (pre n)| ≤ e*(n:ℝ) + 4*((blocks k).length:ℝ) + 4*(blockMax k:ℝ) := by
  have q := stable (n:=n) (N:=k+n) (by omega)
  rw [blocks_add,List.take_append] at q
  let u := (blocks k).take n
  let v := ((blocks n).flatMap (gen k)).take (n-(blocks k).length)
  change u++v = pre n at q
  have w : v.length ≤ n := by dsimp [v]; simp
  have z : u.length ≤ (blocks k).length := by dsimp [u]; simp
  have hv : (v.length:ℝ) ≤ n := by exact_mod_cast w
  have hu : (u.length:ℝ) ≤ (blocks k).length := by exact_mod_cast z
  have hv' : |err m v| ≤ e*(v.length:ℝ) + 4*(blockMax k:ℝ) := approx_take hm he k h _ _
  rw [← q,err_append]
  exact (abs_add_le ..).trans (by linarith [abs_err_le m hm u,mul_le_mul_of_nonneg_left hv he])

end ZeroGaps

namespace ZeroGaps
open TransferredOnes Filter Topology

theorem frequency {r : ℝ} (hr : lambdaPoly r = 0) (hi : r ∈ Set.Icc (1.55897:ℝ) 1.55899) :
    Tendsto (fun n : ℕ => (a n:ℝ) / n) atTop (𝓝 (r^3-1)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 56/57)
    (by norm_num : (56/57:ℝ)<1)
  obtain ⟨j,hj⟩ := (Metric.tendsto_atTop.mp small) (ε/600) (by positivity)
  have hj' : (56/57:ℝ)^j < ε/600 := by
    simpa [Real.dist_eq,abs_of_nonneg (show 0 ≤ (56/57:ℝ)^j by positivity)] using hj j le_rfl
  let k := 6*j
  let e := 300*(56/57:ℝ)^j
  let m := r^3-1
  let C : ℝ := 4*((blocks k).length:ℝ) + 4*(blockMax k:ℝ) + 3
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ ε/2 := by dsimp [e]; linarith
  have hm : 0 ≤ m ∧ m ≤ 3 := by have h := root_digits hi; dsimp [m]; constructor <;> linarith [h.1,h.2]
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε)
  refine ⟨N+1,?_⟩
  intro n hn
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hv : (0:ℝ) < (v:ℝ)+1 := by positivity
  have hNv : (N:ℝ) ≤ (v:ℝ)+1 := by exact_mod_cast (show N ≤ v+1 by omega)
  have hC := (div_lt_iff₀ hε).mp (hN.trans_le hNv)
  have hh := approx_pre hm he k (fun t => blocks_accurate hr hi j t) v
  have h3 : |3-m| ≤ 3 := by rw [abs_of_nonneg (by linarith [hm.2])]; linarith [hm.1]
  calc
    dist ((a (v+1):ℝ)/(v+1:ℕ)) (r^3-1) = |3-m+err m (pre v)| / ((v:ℝ)+1) := by
      rw [Real.dist_eq,a_succ,Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat,← abs_of_pos hv,← abs_div]
      congr 1
      rw [abs_of_pos hv]
      change (3+(span (pre v):ℝ))/((v:ℝ)+1)-m = _
      unfold err
      rw [len_pre]
      field_simp
      ring
    _ < ε := by
      apply (div_lt_iff₀ hv).mpr
      have ha := abs_add_le (3-m) (err m (pre v))
      have heV := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) v)
      dsimp [C] at hC
      nlinarith

theorem intended : ∃ r ∈ Set.Icc (1.55897:ℝ) 1.55899,
    r^4-r^3-2*r+1 = 0 ∧
    (2.78 < r^3-1 ∧ r^3-1 < 2.79) ∧
    Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 (r^3-1)) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n:ℝ)/n - (r^3-1) ∧ (a n:ℝ)/n - (r^3-1) < 1 := by
  obtain ⟨r,hi,hr⟩ := exists_root
  have hm := root_digits hi
  refine ⟨r,hi,hr,hm,frequency hr hi,?_⟩
  intro n hn
  have h := position_bounds n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have g : (2:ℝ) ≤ (a n:ℝ)/n := (le_div_iff₀ hp).mpr (by exact_mod_cast h.1)
  have f : (a n:ℝ)/n ≤ 3 := (div_le_iff₀ hp).mpr (by exact_mod_cast h.2)
  constructor <;> linarith [hm.1,hm.2]
end ZeroGaps

namespace ComplementGaps
open ZeroGaps Letter OMA.S_oeis_a285352 Filter Topology

abbrev ones (i : ℕ) : Prop := W i = 1
abbrev zeros (i : ℕ) : Prop := W i = 0
abbrev co := Nat.count ones
abbrev cz := Nat.count zeros

lemma ones_infinite : (Set.ofPred ones).Infinite := by
  have eq : Set.ofPred ones = Set.range pos := by
    ext i
    change W i = 1 ↔ ∃ j, pos j = i
    rw [word_ones]; simp only [eq_comm]
  exact eq ▸ Set.infinite_range_of_injective pos_mono.injective

lemma binary (i : ℕ) : W i ≤ 1 := by
  change (TransferredOnes.iter (i+1)).getD i 0 ≤ 1
  rw [iter_eq,List.getD_eq_getElem?_getD]
  cases h : ([0,0] ++ enc (blocks (i+1)))[i]? with
  | none => decide
  | some k =>
    change k ≤ 1
    have hm := List.mem_of_getElem? h
    rcases List.mem_append.mp hm with a | a
    · simpa using (show k=0 from by simpa using a).le.trans (show 0 ≤ 1 by decide)
    · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp a
      cases t <;> simp [tile] at ht <;> omega

lemma counts (n : ℕ) : co n + cz n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.count ones (n+1) + Nat.count zeros (n+1) = _
    rw [Nat.count_succ,Nat.count_succ]
    change co n + (if W n = 1 then 1 else 0) + (cz n + (if W n = 0 then 1 else 0)) = n+1
    have := binary n
    by_cases h : W n = 0
    · simp [h]; omega
    · have u : W n = 1 := by omega
      simp [u]; omega

lemma half (n : ℕ) : n ≤ cz (2*n) := by
  have ho : co (2*n) ≤ n := by
    apply (Nat.count_le_iff_le_nth ones_infinite).2
    have g := (position_bounds (n+1) (by omega)).1
    change 2*(n+1) ≤ Nat.nth ones ((n+1)-1)+1 at g
    simp only [Nat.add_sub_cancel] at g
    omega
  have := counts (2*n)
  omega

lemma zeros_infinite : (Set.ofPred zeros).Infinite := by
  intro hf
  have h := Nat.count_le_card hf (2*(hf.toFinset.card+1))
  have g := half (hf.toFinset.card+1)
  change cz _ ≤ _ at h
  omega

lemma zero_bounds (n : ℕ) (hn : 1 ≤ n) : n ≤ a n ∧ a n ≤ 2*n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  change j+1 ≤ Nat.nth zeros ((j+1)-1)+1 ∧ Nat.nth zeros ((j+1)-1)+1 ≤ 2*(j+1)
  simp only [Nat.add_sub_cancel]
  have lo : j ≤ Nat.nth zeros j := (Nat.nth_strictMono zeros_infinite).id_le j
  have hi : Nat.nth zeros j < 2*(j+1) := (Nat.lt_nth_iff_count_lt zeros_infinite).mp
    (show j < cz (2*(j+1)) by have := half (j+1); omega)
  omega

lemma count_top : Tendsto co atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨Nat.nth ones b,fun n hn => ?_⟩
  rw [← Nat.count_nth_of_infinite ones_infinite b]
  exact Nat.count_monotone _ hn

end ComplementGaps

namespace ComplementGaps
open ZeroGaps OMA.S_oeis_a285352 Filter Topology

lemma ones_density {m : ℝ} (hm : m ≠ 0)
    (hlim : Tendsto (fun n : ℕ => (TransferredOnes.a n:ℝ)/n) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => (co n:ℝ)/n) atTop (𝓝 m⁻¹) := by
  have hpos : ∀ᶠ n in atTop, 1 ≤ co n := count_top.eventually_ge_atTop 1
  have hlo := hlim.comp count_top
  have hshift := hlim.comp ((tendsto_add_atTop_nat 1).comp count_top)
  have hone : Tendsto (fun n : ℕ => 1+1/(co n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp count_top)
  have hhi := hshift.mul hone
  have inv : Tendsto (fun n : ℕ => (n:ℝ)/(co n:ℝ)) atTop (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (by simpa using hhi)
    · filter_upwards [hpos] with n h
      have g : Nat.nth ones (co n-1) < n :=
        (Nat.lt_nth_iff_count_lt ones_infinite).mp (show co n-1 < co n by omega)
      have hh : TransferredOnes.a (co n) ≤ n := by
        change Nat.nth ones (co n-1)+1 ≤ n
        omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)
    · filter_upwards [hpos] with n h
      have hh : n ≤ Nat.nth ones (co n) := Nat.le_nth_count ones_infinite n
      have hb : n ≤ TransferredOnes.a (co n+1) := by
        change n ≤ Nat.nth ones ((co n+1)-1)+1
        simp only [Nat.add_sub_cancel]
        omega
      have cpos : 0 < (co n:ℝ) := by exact_mod_cast h
      change (n:ℝ)/(co n:ℝ) ≤ (TransferredOnes.a (co n+1):ℝ)/((co n:ℝ)+1)*(1+(co n:ℝ)⁻¹)
      calc
        _ ≤ (TransferredOnes.a (co n+1):ℝ)/co n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hb) cpos.le
        _ = _ := by field_simp
  simpa [inv_div] using inv.inv₀ hm

lemma zeros_density {r : ℝ} (hr : lambdaPoly r=0) (hi : r ∈ Set.Icc (1.55897:ℝ) 1.55899) :
    Tendsto (fun n : ℕ => (cz n:ℝ)/n) atTop (𝓝 r⁻¹) := by
  have hd := root_digits hi
  have hp : r^3-1 ≠ 0 := by linarith [hd.1]
  have rp : r ≠ 0 := by linarith [hi.1]
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (ones_density hp (frequency hr hi))
  have iden : 1-(r^3-1)⁻¹ = r⁻¹ := by
    field_simp
    unfold lambdaPoly at hr
    linear_combination hr
  rw [iden] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have e : (co n:ℝ)+(cz n:ℝ)=n := by exact_mod_cast counts n
  change 1-(co n:ℝ)/n = (cz n:ℝ)/n
  field_simp; linarith

lemma zero_frequency {r : ℝ} (hr : lambdaPoly r=0) (hi : r ∈ Set.Icc (1.55897:ℝ) 1.55899) :
    Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 r) := by
  have top := (tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono zeros_infinite).tendsto_atTop
  have h := (zeros_density hr hi).comp top
  change Tendsto (fun n => (cz (Nat.nth zeros n+1):ℝ)/(Nat.nth zeros n+1:ℕ)) atTop (𝓝 r⁻¹) at h
  have hr0 : r ≠ 0 := by linarith [hi.1]
  have hh := h.inv₀ (inv_ne_zero hr0)
  apply (tendsto_add_atTop_iff_nat (f:=fun n : ℕ => (a n:ℝ)/n) 1).mp
  simpa only [inv_inv,inv_div,Nat.count_nth_succ_of_infinite zeros_infinite,cz,a,Nat.add_sub_cancel] using hh

theorem intended : ∃ r ∈ Set.Icc (1.55897:ℝ) 1.55899,
    r^4-r^3-2*r+1=0 ∧ (1.55 < r ∧ r < 1.56) ∧
    Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 r) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n:ℝ)/n-r ∧ (a n:ℝ)/n-r<1 := by
  obtain ⟨r,hi,hr⟩ := exists_root
  refine ⟨r,hi,hr,⟨by linarith [hi.1],by linarith [hi.2]⟩,zero_frequency hr hi,?_⟩
  intro n hn
  have h := zero_bounds n hn
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  have lo : (1:ℝ) ≤ (a n:ℝ)/n := (le_div_iff₀ hp).mpr (by simpa using (show (n:ℝ) ≤ a n by exact_mod_cast h.1))
  have hi' : (a n:ℝ)/n ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast h.2)
  constructor <;> linarith [hi.1,hi.2]
end ComplementGaps

-- Previously accepted disproof of literal wording: https://github.com/lefttosolve2/open-math-agents/pull/46378

open OMA.S_oeis_a285352

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285352.main) := by
  rintro ⟨m, ⟨hm₁, hm₂⟩, _, h⟩
  have H := h 3 (by decide)
  have index := Nat.nth_count (p := fun i => W i = 0) (show W 4 = 0 by decide +kernel)
  change Nat.nth _ 2 = _ at index
  simp [a, index] at H
  grind
