import OMAStatements.S_oeis_a397755

namespace A397755Transfer
open OMA.S_oeis_a397755

def good (d q : ℕ) : Prop :=
  q.Prime ∧ Odd (d + q) ∧ 1 < d + q ∧ ¬ (d + q).Prime

def candidates (d : ℕ) (U : List ℕ) : Set ℕ :=
  {q | q.Prime ∧ q ∉ U ∧ Odd (d + q) ∧ 1 < d + q ∧ ¬ (d + q).Prime}

theorem candidate_iff (d q : ℕ) (U : List ℕ) :
    q ∈ candidates d U ↔ good d q ∧ q ∉ U := by
  simp only [candidates, Set.mem_setOf_eq, good]
  tauto

/-- Only eligible queries at or below the chosen prime can affect the next step. -/
theorem transfer_choice {d : ℕ} {U V : List ℕ} (hne : (candidates d U).Nonempty)
    (hagree : ∀ q ≤ sInf (candidates d U), good d q → (q ∈ U ↔ q ∈ V)) :
    sInf (candidates d V) = sInf (candidates d U) := by
  let p := sInf (candidates d U)
  have hp : p ∈ candidates d U := Nat.sInf_mem hne
  have hpU := (candidate_iff _ _ _).mp hp
  have hpV : p ∈ candidates d V := (candidate_iff _ _ _).mpr
    ⟨hpU.1, fun h => hpU.2 ((hagree p le_rfl hpU.1).mpr h)⟩
  have hle := Nat.sInf_le hpV
  have hv := (candidate_iff _ _ _).mp (Nat.sInf_mem ⟨p,hpV⟩)
  exact le_antisymm hle (Nat.sInf_le ((candidate_iff _ _ _).mpr
    ⟨hv.1, fun h => hv.2 ((hagree _ hle hv.1).mp h)⟩))

theorem transfer_next {L K : List ℕ} (hL : (L.length + 1) % 2 = 1)
    (hK : (K.length + 1) % 2 = 1) (hd : K.getLastD 0 = L.getLastD 0)
    (hne : (candidates (L.getLastD 0) (used L)).Nonempty)
    (hagree : ∀ q ≤ sInf (candidates (L.getLastD 0) (used L)), good (L.getLastD 0) q →
      (q ∈ used L ↔ q ∈ used K)) : next K = next L := by
  simp only [next, if_pos hK, if_pos hL, hd]
  exact congrArg _ (transfer_choice hne hagree)

end A397755Transfer
#print axioms A397755Transfer.transfer_next
