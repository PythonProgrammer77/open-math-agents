import Mathlib

/-!
# An odd singleton in OEIS A232398

The OEIS comment suggests no odd index has exactly one representation.
At 39,529 the unique representation has p = 37,501 and k = m = 10.
The separate conjecture that every n > 3 has a representation remains open.

Source: https://oeis.org/A232398
Credit: @PythonProgrammer77
-/
namespace ShiftPrime

def shift (k : ℕ) : ℕ := 2^k-k

theorem power_dominates (k : ℕ) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have := Nat.one_le_two_pow (n:=k)
    omega

theorem shift_mono {a b : ℕ} (h : a ≤ b) : shift a ≤ shift b := by
  apply monotone_nat_of_le_succ _ h
  intro k
  unfold shift
  rw [pow_succ]
  have := power_dominates k
  omega

theorem range_of_rep {n p k m B : ℕ} (hn : n=p+shift k+shift m)
    (cap : n < shift B) : m < B := by
  by_contra! h
  have := shift_mono h
  omega


def Represents (n p k m : ℕ) : Prop :=
  p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + shift k + shift m

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem finite_certificate : ∀ k m : Fin 16, 0 < k.val → k.val ≤ m.val →
    (39529 - shift k.val - shift m.val).Prime →
    k.val = 10 ∧ m.val = 10 := by
  intro k m
  fin_cases k <;> fin_cases m <;> norm_num [shift]

theorem unique_39529 (p k m : ℕ) : Represents 39529 p k m ↔
    p = 37501 ∧ k = 10 ∧ m = 10 := by
  constructor
  · rintro ⟨hp, hk, hkm, hn⟩
    have bound := range_of_rep hn (B := 16) (by decide)
    have sub : 39529 - shift k - shift m = p := by omega
    have cert := finite_certificate ⟨k, by omega⟩ ⟨m, bound⟩ hk hkm (sub ▸ hp)
    change k = 10 ∧ m = 10 at cert
    rcases cert with ⟨rfl, rfl⟩
    norm_num [shift] at hn
    exact ⟨by omega, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [Represents, shift]

/-- The proposed absence of odd indices with a single representation is false. -/
theorem odd_singleton : Odd 39529 ∧ ∃! w : ℕ × ℕ × ℕ, Represents 39529 w.1 w.2.1 w.2.2 := by
  constructor
  · exact ⟨19764, rfl⟩
  · refine ⟨(37501, 10, 10), (unique_39529 _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨p, k, m⟩ hw
    obtain ⟨rfl, rfl, rfl⟩ := (unique_39529 p k m).mp hw
    rfl

#print axioms odd_singleton
end ShiftPrime
