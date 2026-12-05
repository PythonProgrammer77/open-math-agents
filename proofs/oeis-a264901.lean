import OMAStatements.S_oeis_a264901
import Mathlib

/-!
# A264901, existence of the one-based sorted enumeration with multiplicity

Credit: @PythonProgrammer77.
Bounded representations are finite. The representations
2^(k+4) = 2^(k+3) + 2^(k+3) make the support unbounded. Inverting the
cumulative counts gives a monotone enumeration and a bijection between
each fiber and the block of ranks having that value.
-/

namespace OMA.A264901Proof
open OMA.S_oeis_a264901

private theorem pair_bound {b e m : ℕ} (hb : 0 < b) (he : 2 < e)
    (hn : b=1 → e=3) (hv : b^e ≤ m) : b < m+4 ∧ e < m+4 := by
  by_cases h : b=1
  · have := hn h
    omega
  · have hb' : 1 < b := by omega
    have hx : e < b^e := Nat.lt_pow_self hb'
    have hy : b ≤ b^e := le_self_pow₀ hb'.le (by omega)
    omega

private def coords (r : Representation) : Fin 6 → ℕ := ![r.A,r.x,r.B,r.y,r.C,r.z]

private theorem finite_reps (m : ℕ) : Finite (representations m) := by
  have bounded (r : representations m) : ∀ i, coords r.1 i < m+4 := by
    obtain ⟨ha,hb,hc,hx,hy,hz,_,hp,hq,na,nb,nc⟩ := r.2
    obtain ⟨ba,bx⟩ := pair_bound ha hx na (show r.1.A^r.1.x ≤ m by omega)
    obtain ⟨bb,by'⟩ := pair_bound hb hy nb (show r.1.B^r.1.y ≤ m by omega)
    obtain ⟨bc,bz⟩ := pair_bound hc hz nc hp.le
    intro i
    fin_cases i <;> simpa [coords] using (by first | exact ba | exact bx | exact bb | exact by' | exact bc | exact bz)
  let enc (r : representations m) (i : Fin 6) : Fin (m+4) :=
    ⟨coords r.1 i, bounded r i⟩
  apply Finite.of_injective enc
  intro r s h
  apply Subtype.ext
  exact congrArg (fun f : Fin 6 → Fin (m+4) =>
    (⟨f 0, f 1, f 2, f 3, f 4, f 5⟩ : Representation)) h

private theorem support_unbounded (n : ℕ) :
    ∃ m, n ≤ m ∧ (representations m).Nonempty := by
  refine ⟨2^(n+4), ?_, ⟨⟨2,n+3,2,n+3,2,n+4⟩, ?_⟩⟩
  · have : n+4 < 2^(n+4) := Nat.lt_two_pow_self
    omega
  · simp [representations, pow_succ, Nat.mul_two]

private def before (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => before c m+c m

private theorem before_mono (c : ℕ → ℕ) : Monotone (before c) :=
  monotone_nat_of_le_succ fun m => by simp [before]

private theorem enough {c : ℕ → ℕ} (live : ∀ n, ∃ m, n ≤ m ∧ 0 < c m)
    (k : ℕ) : ∃ m, k ≤ before c (m+1) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨m,hm,hc⟩ := live (j+1)
    have h := before_mono c hm
    exact ⟨m, by rw [before]; omega⟩

private noncomputable def rankValue {c : ℕ → ℕ}
    (live : ∀ n, ∃ m, n ≤ m ∧ 0 < c m) (k : ℕ+) : ℕ :=
  Nat.find (enough live (k:ℕ))

private theorem rank_le {c : ℕ → ℕ} (live : ∀ n, ∃ m, n ≤ m ∧ 0 < c m)
    (k : ℕ+) (m : ℕ) : rankValue live k ≤ m ↔ (k:ℕ) ≤ before c (m+1) := by
  constructor
  · intro h
    exact (Nat.find_spec (enough live (k:ℕ))).trans
      (before_mono c (Nat.succ_le_succ h))
  · intro h
    exact Nat.find_min' (enough live (k:ℕ)) h

private theorem rank_eq {c : ℕ → ℕ} (live : ∀ n, ∃ m, n ≤ m ∧ 0 < c m)
    (k : ℕ+) (m : ℕ) : rankValue live k = m ↔
      before c m < (k:ℕ) ∧ (k:ℕ) ≤ before c (m+1) := by
  have right := rank_le live k m
  cases m with
  | zero =>
    constructor
    · intro h
      exact ⟨k.property,(rank_le live k 0).mp h.le⟩
    · intro h
      exact Nat.eq_zero_of_le_zero ((rank_le live k 0).mpr h.2)
  | succ m =>
    have left := rank_le live k m
    omega

private noncomputable def rankBlock {c : ℕ → ℕ} (live : ∀ n, ∃ m, n ≤ m ∧ 0 < c m)
    (m : ℕ) : {k : ℕ+ // rankValue live k = m} ≃ Fin (c m) where
  toFun k := ⟨(k.1:ℕ)-before c m-1, by
    obtain ⟨lo,hi⟩ := (rank_eq live k.1 m).mp k.2
    rw [before] at hi
    omega⟩
  invFun i := ⟨⟨before c m + i.val + 1, by omega⟩, by
    apply (rank_eq live _ m).mpr
    change before c m < before c m+i.val+1 ∧ before c m+i.val+1 ≤ before c (m+1)
    rw [before]
    omega⟩
  left_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    change before c m + ((k.1:ℕ)-before c m-1) + 1 = (k.1:ℕ)
    have := ((rank_eq live k.1 m).mp k.2).1
    omega
  right_inv i := by
    apply Fin.ext
    change before c m+i.val+1-before c m-1=i.val
    omega

theorem enumeration : type_of% @OMA.S_oeis_a264901.main := by
  classical
  letI (m : ℕ) : Finite (representations m) := finite_reps m
  letI (m : ℕ) : Fintype (representations m) := Fintype.ofFinite _
  let c (m : ℕ) := Fintype.card (representations m)
  have live (n : ℕ) : ∃ m, n ≤ m ∧ 0 < c m := by
    obtain ⟨m,hm,r,hr⟩ := support_unbounded n
    exact ⟨m, hm, Fintype.card_pos_iff.mpr ⟨⟨r,hr⟩⟩⟩
  refine ⟨rankValue live, ?_, ?_⟩
  · intro i j hij
    apply (rank_le live i _).mpr
    exact (show (i:ℕ) ≤ j from hij).trans ((rank_le live j _).mp le_rfl)
  · intro m
    exact ENat.card_congr ((rankBlock live m).trans (Fintype.equivFin (representations m)).symm)

end OMA.A264901Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264901.main :=
  OMA.A264901Proof.enumeration
