import OMAStatements.S_oeis_a284025

/-! The prior fixed-offset spatial-periodicity observation in the A284025 desk notes motivates the moving-frame argument. Here the onset and period are explicit, uniform across all rows, and imply periodicity of the trailing digits at every precision. -/
namespace Moving782
open OMA.S_oeis_a284025

def run (f : ℕ → Bool → Bool) (t : ℕ) : ℕ → Bool → Bool
  | 0, b => b
  | k+1, b => f (t+k) (run f t k b)

theorem run_orbit {x : ℕ → Bool} {f : ℕ → Bool → Bool}
    (hx : ∀ n, x (n+1) = f n (x n)) (t k : ℕ) :
    x (t+k) = run f t k (x t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, hx, ih]; rfl

theorem run_shift {f : ℕ → Bool → Bool} {T P t : ℕ}
    (hf : ∀ n ≥ T, f (n+P) = f n) (ht : T ≤ t) (k : ℕ) (b : Bool) :
    run f (t+P) k b = run f t k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih]
    rw [show t+P+k=t+k+P by omega, hf (t+k) (by omega)]

theorem unary_cube (g : Bool → Bool) (b : Bool) : g (g (g b)) = g b := by
  cases h0 : g false <;> cases h1 : g true <;> cases b <;> simp [h0,h1]

theorem twice_period {x : ℕ → Bool} {f : ℕ → Bool → Bool} {T P : ℕ}
    (hx : ∀ n, x (n+1) = f n (x n)) (hf : ∀ n ≥ T, f (n+P) = f n)
    (n : ℕ) (h : T+P ≤ n) : x (n+(P+P)) = x n := by
  let t := n-P
  have ht : T ≤ t := by dsimp [t]; omega
  have hn : n=t+P := by dsimp [t];omega
  let g := run f t P
  have a : x (t+P) = g (x t) := run_orbit hx t P
  have b : x (t+P+P) = g (x (t+P)) := (run_orbit hx (t+P) P).trans (run_shift hf ht P _)
  have c : x (t+P+P+P) = g (x (t+P+P)) :=
    (run_orbit hx (t+P+P) P).trans ((run_shift hf (show T ≤ t+P by omega) P _).trans (run_shift hf ht P _))
  rw [hn, show t+P+(P+P)=t+P+P+P by omega,c,b,a,unary_cube g (x t)]

def W (t : ℕ) (d y : ℤ) := cell 782 t ((t:ℤ)-d) y

theorem beyond (t : ℕ) (i j : ℤ) (h : t < i) : cell 782 t i j = false := by
  induction t generalizing i j with
  | zero => simp [cell,show i ≠ 0 by omega]
  | succ t ih =>
    simp only [cell]
    rw [ih i j (by omega),ih (i+1) j (by omega),ih (i-1) j (by omega),
        ih i (j+1) (by omega),ih i (j-1) (by omega)]
    decide

def update (c e w n s : Bool) := Nat.testBit 782 (c.toNat+2*(e.toNat+w.toNat+n.toNat+s.toNat))

theorem step (t : ℕ) (d y : ℤ) :
    W (t+1) d y = update (W t (d-1) y) (W t (d-2) y) (W t d y)
      (W t (d-1) (y+1)) (W t (d-1) (y-1)) := by
  simp only [W,cell,update,Nat.cast_add,Nat.cast_one]
  rw [show (t:ℤ)+1-d+1=t-(d-2) by ring, show (t:ℤ)+1-d-1=t-d by ring,
      show (t:ℤ)+1-d=t-(d-1) by ring]

/-- A uniform period and onset for all rows and all depths smaller than k
in the moving half-plane. -/
theorem front_period (k : ℕ) : ∀ (d y : ℤ), d < k → ∀ t : ℕ, 2^k ≤ t →
    W (t+2^k) d y = W t d y := by
  induction k with
  | zero =>
    intro d y hd t _
    unfold W
    rw [beyond _ _ _ (by omega), beyond _ _ _ (by omega)]
  | succ k ih =>
    intro d y hd t ht
    rw [pow_succ, Nat.mul_two] at ht ⊢
    by_cases h : d < (k:ℤ)
    · rw [← Nat.add_assoc, ih d y h _ (by omega), ih d y h t (by omega)]
    · let f (u : ℕ) (w : Bool) := update (W u (d-1) y) (W u (d-2) y) w
          (W u (d-1) (y+1)) (W u (d-1) (y-1))
      apply twice_period (x:=fun u => W u d y) (f:=f) (T:=2^k) (P:=2^k) _ _ t ht
      · exact fun u => step u d y
      · intro u hu
        funext w
        dsimp [f]
        rw [ih (d-1) y (by omega) u hu,ih (d-2) y (by omega) u hu,
            ih (d-1) (y+1) (by omega) u hu,ih (d-1) (y-1) (by omega) u hu]


end Moving782



namespace Moving782
open OMA.S_oeis_a284025

def digit (t j : ℕ) : ℤ := if W t j 0 then 10^j else 0

theorem reverse_axis (t : ℕ) : a t = ∑ j ∈ Finset.range (t+1), digit t j := by
  rw [← Finset.sum_range_reflect (digit t) (t+1)]
  unfold a
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ t := by simp at hj; omega
  simp [digit,W,Nat.cast_sub h]

theorem high_digits (t k : ℕ) (h : k ≤ t+1) :
    (10:ℤ)^k ∣ a t - ∑ j ∈ Finset.range k, digit t j := by
  rw [reverse_axis,← Finset.sum_range_add_sum_Ico (digit t) h,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  have hkj := (Finset.mem_Ico.mp hj).1
  unfold digit
  split
  · exact pow_dvd_pow _ hkj
  · exact dvd_zero _

/-- Every fixed number of trailing decimal digits has a uniform explicit dyadic
period, without assuming persistence of any core cell. -/
theorem decimal_period (k t : ℕ) (ht : 2^k ≤ t) :
    (10:ℤ)^k ∣ a (t+2^k) - a t := by
  have hk := Nat.lt_two_pow_self (n:=k)
  have eq : ∑ j ∈ Finset.range k, digit (t+2^k) j = ∑ j ∈ Finset.range k, digit t j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [digit,front_period k j 0 (by exact_mod_cast hj') t ht]
  have h1 := high_digits (t+2^k) k (by omega)
  have h2 := high_digits t k (by omega)
  rw [eq] at h1
  have hh := dvd_sub h1 h2
  have he : (a (t+2^k) - ∑ j ∈ Finset.range k, digit t j) - (a t - ∑ j ∈ Finset.range k, digit t j) = a (t+2^k) - a t := by abel
  rwa [he] at hh

#print axioms front_period
#print axioms decimal_period
end Moving782
