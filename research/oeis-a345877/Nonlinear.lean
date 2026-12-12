import NoTail
namespace DivReflect
open OMA.S_oeis_a345877

private theorem congruence_witness {q d x : ℕ} (hq : 0<q) (hg : q.gcd d ∣ x) :
    ∃ t : ℕ, q ∣ x+t*d := by
  obtain ⟨s,rfl⟩ := hg
  let w : ℤ := -(s:ℤ)*Nat.gcdB q d
  refine ⟨(w%q).toNat,Int.natCast_dvd_natCast.mp ?_⟩
  refine ⟨Nat.gcdA q d*(s:ℤ)-(w/q)*d,?_⟩
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (q:ℤ)≠0)),Int.emod_def,Nat.gcd_eq_gcd_ab]
  dsimp [w]
  ring

private theorem recognize_edge {q P n x d y e : ℕ} (hq : 0<q)
    (small : ∀ t : ℕ, x+t*d≤n+t*P+1)
    (link : ∀ t : ℕ, step q (n+t*P) (x+t*d)=y+t*e) : Edge q P n x d y e := by
  have factor (t : ℕ) (hd : q ∣ x+t*d) : q*(y+t*e)=x+t*d := by
    rw [←link,step,if_pos hd,Nat.mul_div_cancel' hd]
  have derived (t : ℕ) (hd : q ∣ x+t*d) : d=q*e := by
    have later : q ∣ x+(t+q)*d := by
      rw [Nat.add_mul,←Nat.add_assoc]; exact dvd_add hd (dvd_mul_right _ _)
    have pair := factor (t+q) later
    have orig := factor t hd
    apply Nat.eq_of_mul_eq_mul_left hq
    nlinarith only [pair,orig]
  by_cases hx : q ∣ x
  · have d0 := derived 0 (by simpa using hx)
    have at0 := link 0
    simp [step,hx] at at0
    exact Or.inl ⟨hx,d0 ▸ dvd_mul_right _ _,at0.symm,by simp [d0,hq]⟩
  · have ng : ¬ q.gcd d ∣ x := by
      intro hg
      obtain ⟨t,ht⟩ := congruence_witness hq hg
      have de := derived t ht
      have dv : q ∣ t*d := dvd_mul_of_dvd_right (de ▸ dvd_mul_right _ _) _
      exact hx ((Nat.dvd_add_iff_left dv).2 ht)
    have rhs (t : ℕ) (no : ¬q ∣ x+t*d) : y+t*e+(x+t*d)=n+t*P+1 := by
      rw [←link t,step,if_neg no,Nat.sub_add_cancel (small t)]
    have no : ¬q ∣ x+q*d := fun h => hx ((Nat.dvd_add_iff_left (dvd_mul_right q d)).2 h)
    have k0 : y+x=n+1 := by simpa using rhs 0 (by simpa using hx)
    have kq := rhs q no
    have sl : e+d=P := by
      apply Nat.eq_of_mul_eq_mul_left hq
      nlinarith only [k0,kq]
    exact Or.inr ⟨ng,by omega,by omega,by omega,by omega⟩

/-- The actual orbit of A345877 is never eventually affine on all residue
classes of any fixed positive period. -/
theorem no_eventual_affine (i N P : ℕ) (X D : ℕ → ℕ)
    (hi : 0 < i) (hn : 0<N) (hp : 0<P) :
    ¬ ∀ t r : ℕ, r<P → a i (N+t*P+r)=X r+t*D r := by
  intro pattern
  let F := fun r => if r=P then X 0+D 0 else X r
  let G := fun r => if r=P then D 0 else D r
  have f0 : F 0=X 0 := if_neg (Nat.ne_of_lt hp)
  have g0 : G 0=D 0 := if_neg (Nat.ne_of_lt hp)
  have patt (t r : ℕ) (hr : r≤P) : a i (N+t*P+r)=F r+t*G r := by
    by_cases h : r=P
    · subst r
      have z := pattern (t+1) 0 hp
      simpa [F,G,Nat.add_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using z
    · simpa [F,G,h] using pattern t r (by omega)
  have origin : a i N=F 0 := by simpa using patt 0 0 (Nat.zero_le _)
  apply no_affine_certificate i N P F G hi hn hp origin (by simp [F,f0,g0]) (by simp [G,g0])
  intro r hr
  apply recognize_edge (by omega)
  · intro t
    have b := (bounds i (N+t*P+r) hi (by omega)).2
    rw [patt t r hr.le] at b
    omega
  · intro t
    have e := step_eq i (N+t*P+r) (by omega)
    rw [patt t r hr.le,show N+t*P+r+1=N+t*P+(r+1) by omega,patt t (r+1) (by omega)] at e
    simpa [show N+r+t*P=N+t*P+r by omega] using e.symm

#print axioms no_eventual_affine
end DivReflect
