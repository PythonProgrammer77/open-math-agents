import Skip
import Lift
namespace QuotientWindow
open OMA.S_oeis_a335898

/-- At each scale only the current and two immediately preceding source
blocks can affect the phase. In particular the evaluator never iterates up
to the enormous index of the sequence term itself. -/
def fast : ℕ → ℕ → Bool
  | 0,s => decide (s%3≠0)
  | i+1,s =>
    let V:=2*v i
    let q:=s/V
    let src:=fun t => fast i (1+t)
    decide (out (short_step (src q) (s%V) (origin_phase V q src))=1)

lemma false_of_level (i s : ℕ) (hs : s≤width i) (h : a (right i+s)=v i) :
    excess i s=false := by
  have e:=exact_profile i s hs
  cases b:excess i s <;> simp_all

theorem fast_exact (i : ℕ) : ∀ s≤width i, fast i s=excess i s := by
  induction i with
  | zero =>
    intro s hs
    change s≤6 at hs
    interval_cases s <;> decide +kernel
  | succ i ih =>
    intro s hs
    change s≤right i at hs
    let V:=2*v i
    have hv : 2≤V := by have:=v0 i;dsimp [V];omega
    let src:=fun t => excess i (1+t)
    let q:=s/V
    have lim : 1+q≤width i := by
      have := parent_width i
      have := Nat.div_le_div_right (c := V) hs
      dsimp [q,V] at *
      omega
    have three (k : ℕ) (hk : k+2<q) : src k=false ∨ src (k+1)=false ∨ src (k+2)=false := by
      have z:=three_terms i (1+k) (by omega)
      rcases z with b|b|b
      · exact Or.inl (false_of_level i _ (by omega) b)
      · exact Or.inr (Or.inl (false_of_level i _ (by omega) (by simpa only [Nat.add_assoc] using b)))
      · exact Or.inr (Or.inr (false_of_level i _ (by omega) (by simpa only [Nat.add_assoc] using b)))
    have skip:=skip_read hv src s three
    change decide (out (short_step (fast i (1+q)) (s%V) (origin_phase V q (fun t => fast i (1+t))))=1)
      = decide (out (trace (fun t => src (t/V)) s)=1)
    rw [skip]
    have eqn (j : ℕ) (hj : j≤q) : fast i (1+j)=src j := ih _ (by omega)
    simp only [origin_phase,eqn q le_rfl,eqn (q-1) (Nat.sub_le q 1),eqn (q-2) (Nat.sub_le q 2)]
    rfl

theorem fast_value (i n : ℕ) (lo : right i≤n) (hi : n≤right i+width i)
    (H : fast i (n-right i)=true) : a n=v i+1 := by
  rw [fast_exact i _ (by omega)] at H
  have val:=exact_profile i (n-right i) (by omega)
  rwa [Nat.add_sub_of_le lo,H] at val

theorem certificate (i n : ℕ) (lo : right (i+1) ≤ n)
    (hi : n+5 < (2*v i)*(right i+width i+1))
    (flat : n+5 < (2*v i+2)*(right i+1))
    (H : ∀ j : Fin 4, ∀ b : Bool, let x := (n+j.val+2)/(2*v i+b.toNat)
      right i ≤ x ∧ x ≤ right i+width i ∧ fast i (x-right i)=true) :
    ∃ j<4, a (n+j+2)=2*v i+1 ∧ a (n+j+3)=2*v i+2 := by
  apply simultaneous_window i n lo hi flat
  intro j hj
  constructor
  · obtain ⟨l,u,e⟩:=H ⟨j,hj⟩ false
    exact fast_value i _ l u e
  · obtain ⟨l,u,e⟩:=H ⟨j,hj⟩ true
    exact fast_value i _ l u e

#print axioms fast_exact
#print axioms certificate
end QuotientWindow
