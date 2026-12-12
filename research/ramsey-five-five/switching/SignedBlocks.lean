import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

namespace RamseySignedBlocks

variable {V : Type*} [DecidableEq V]

/-- A cut toggles an edge exactly when its two endpoint bits differ. -/
def switched (edge : V → V → Bool) (cut : V → Bool) (u v : V) : Bool :=
  (edge u v ^^ cut u) ^^ cut v

def mono (edge : V → V → Bool) (t : Bool) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → edge u v = t

/-- k gives the forbidden clique size separately for each edge colour. -/
def avoids (edge : V → V → Bool) (k : Bool → ℕ) : Prop :=
  ∀ t s, mono edge t s → s.card < k t

def part (s : Finset V) (label cut : V → Bool) (j : Bool) : Finset V :=
  s.filter fun v => (label v ^^ cut v) = j

private theorem sameEdge : ∀ a b c d e : Bool,
    (b ^^ d) = (c ^^ e) → ((a ^^ b) ^^ c) = ((a ^^ d) ^^ e) := by decide

/-- The signed discrepancy inequalities are necessary and sufficient for a
Ramsey colouring of a switching class, for every graph and both thresholds. -/
theorem avoids_iff_signed_blocks (edge : V → V → Bool) (cut : V → Bool) (k : Bool → ℕ) :
    avoids (switched edge cut) k ↔
    ∀ t s label, mono (switched edge label) t s →
      ∀ j, (part s label cut j).card < k t := by
  constructor
  · intro good t s label h j
    apply good
    intro u hu v hv ne
    obtain ⟨us, ub⟩ := Finset.mem_filter.mp hu
    obtain ⟨vs, vb⟩ := Finset.mem_filter.mp hv
    exact (sameEdge (edge u v) (label u) (label v) (cut u) (cut v) (ub.trans vb.symm)).symm.trans
      (h u us v vs ne)
  · intro bounds t s h
    simpa [part] using bounds t s cut h false

private theorem parts_sum (s : Finset V) (label cut : V → Bool) :
    (part s label cut true).card + (part s label cut false).card = s.card := by
  have hf (v : V) : (label v ^^ cut v) = false ↔ ¬(label v ^^ cut v) = true := by
    cases (label v ^^ cut v) <;> decide
  simpa only [part, hf] using
    (Finset.card_filter_add_card_filter_not (s := s) (p := fun v => (label v ^^ cut v) = true))

private theorem xor_count (s : Finset V) (label cut : V → Bool) :
    (part s label cut true).card % 2 =
    ((s.filter (fun v => label v = true)).card + (s.filter (fun v => cut v = true)).card) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp [part]
  | @insert a s ha ih =>
    unfold part at ih ⊢
    cases hb : label a <;> cases hc : cut a <;>
      simp [Finset.filter_insert, ha, hb, hc] at * <;> omega

/-- A saturated coherent block imposes an affine binary equation, including
when its original two sides have unequal size. -/
theorem affine_parity (edge : V → V → Bool) (cut label : V → Bool) (k : Bool → ℕ)
    (good : avoids (switched edge cut) k) (s : Finset V) (t : Bool) (q : ℕ)
    (thresh : k t = q+1) (size : s.card = 2*q) (coherent : mono (switched edge label) t s) :
    ((s.filter (fun v => cut v = true)).card + (s.filter (fun v => label v = true)).card) % 2
      = q % 2 := by
  have each := (avoids_iff_signed_blocks edge cut k).mp good t s label coherent
  have h₁ := each true
  have h₂ := each false
  have sum := parts_sum s label cut
  have balanced : (part s label cut true).card = q := by omega
  rw [Nat.add_comm, ← xor_count, balanced]

/-- One vertex below saturation, a seven-set for the pentagon-sized clique
threshold contributes a quadratic equation in the effective cut bits. -/
theorem seven_quadratic (edge : V → V → Bool) (cut label : V → Bool) (k : Bool → ℕ)
    (good : avoids (switched edge cut) k) (s : Finset V) (t : Bool)
    (thresh : k t = 5) (size : s.card = 7) (coherent : mono (switched edge label) t s) :
    let w := (part s label cut true).card
    (w.choose 2 + w) % 2 = 0 := by
  have each := (avoids_iff_signed_blocks edge cut k).mp good t s label coherent
  have h₁ := each true
  have h₂ := each false
  have sum := parts_sum s label cut
  have hw : (part s label cut true).card = 3 ∨ (part s label cut true).card = 4 := by omega
  rcases hw with h | h <;> simp only [h] <;> decide

#print axioms avoids_iff_signed_blocks
#print axioms affine_parity
#print axioms seven_quadratic

end RamseySignedBlocks
