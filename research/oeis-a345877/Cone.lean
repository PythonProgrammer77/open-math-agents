import Affine

namespace DivReflect
def zstep (q n x : ℤ) : ℤ := if q ∣ x then x/q else n+1-x
def trapped (n x : ℤ) : Prop := x=0 ∨ (x≤0 ∧ n+1-x≤0)

theorem trapped_step {q n x : ℤ} (hq : 2≤q) (h : trapped n x) :
    trapped (n+1) (zstep q n x) := by
  rcases h with rfl|⟨hx,hy⟩
  · left; simp [zstep]
  by_cases hz : x=0
  · subst x; left; simp [zstep]
  unfold zstep
  split_ifs with hd
  · obtain ⟨u,rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left _ (show q≠0 by omega)]
    have hu : u≤ -1 := by
      by_contra! g
      have hn := mul_nonneg (by omega : 0≤q) (show 0≤u by omega)
      omega
    right
    constructor
    · omega
    · nlinarith [mul_nonneg (show 0≤q-1 by omega) (show 0≤ -u-1 by omega)]
  · exact Or.inr ⟨hy,by omega⟩

theorem zlift {q P n x d y e : ℕ} (hq : 0<q) (h : Edge q P n x d y e) (t : ℤ) :
    zstep q ((n:ℤ)+t*P) ((x:ℤ)+t*d) = (y:ℤ)+t*e := by
  rcases h with ⟨⟨b,rfl⟩,⟨c,rfl⟩,rfl,rfl⟩ | ⟨hbad,hx,hd,rfl,rfl⟩
  · have pos : (q:ℤ)≠0 := by omega
    have eq : (q:ℤ)*b+t*(q*c)=q*((b:ℤ)+t*c) := by ring
    simp [zstep,eq,hq,Int.mul_ediv_cancel_left _ pos]
  · have hnd : ¬(q:ℤ) ∣ (x:ℤ)+t*d := by
      intro hv
      have h1 : ((q.gcd d:ℕ):ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q d
      have h2 : ((q.gcd d:ℕ):ℤ) ∣ d := by exact_mod_cast Nat.gcd_dvd_right q d
      have hs := dvd_trans h1 hv
      have hprod := dvd_mul_of_dvd_right h2 t
      have hz : ((q.gcd d:ℕ):ℤ) ∣ x := (dvd_add_left hprod).1 hs
      exact hbad (by exact_mod_cast hz)
    rw [zstep,if_neg hnd,Nat.cast_sub hx,Nat.cast_sub hd]
    push_cast
    ring

/-- A finite branch certificate with an interior slope cannot describe
any positive state at natural time N. Its affine extension to sufficiently
negative periods enters an invariant region of the integer dynamics. -/
theorem no_interior (q N P : ℕ) (X D : ℕ → ℕ) (hq : 2≤q)
    (pos : 0<X 0)
    (ex : X P=X 0+D 0) (ed : D P=D 0)
    (edges : ∀ r<P, Edge q P (N+r) (X r) (D r) (X (r+1)) (D (r+1))) :
    ∀ j<P, ¬(0<D j ∧ D j<P) := by
  intro j hj h
  let bad (t : ℤ) (r : ℕ) := trapped ((N:ℤ)+r+t*P) ((X r:ℤ)+t*D r)
  have advance (t : ℤ) (r : ℕ) (hr : r<P) (h0 : bad t r) : bad t (r+1) := by
    have s := trapped_step (q:=(q:ℤ)) (by exact_mod_cast hq) h0
    have eq := zlift (by omega) (edges r hr) t
    dsimp [bad] at s ⊢
    push_cast at eq ⊢
    rw [eq] at s
    convert s using 1 <;> ring
  have finish (t : ℤ) (r : ℕ) (hr : r≤P) (hs : bad t r) : bad (t+1) 0 := by
    have through (k : ℕ) (hk : r≤k) : k≤P → bad t k := by
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => hs
      | succ k _ ih =>
        intro z
        exact advance t k (by omega) (ih (by omega))
    have e := through P hr le_rfl
    dsimp [bad] at e ⊢
    rw [ex,ed] at e
    push_cast at e ⊢
    convert e using 1 <;> ring
  let K := N+j+X j+3
  have init : bad (-(K:ℤ)-1) j := by
    right
    have g : 0≤(K:ℤ)+1 := by positivity
    have d : (1:ℤ)≤D j := by omega
    have u : (1:ℤ)≤(P:ℤ)-D j := by omega
    have g1 := mul_nonneg g (sub_nonneg.mpr d)
    have g2 := mul_nonneg g (sub_nonneg.mpr u)
    dsimp [K] at *
    push_cast at *
    constructor <;> nlinarith
  have first : bad (-(K:ℤ)) 0 := by simpa using finish (-(K:ℤ)-1) j hj.le init
  have cont (k : ℕ) : bad (-(K:ℤ)+k) 0 := by
    induction k with
    | zero => simpa using first
    | succ k ih => simpa [add_assoc] using finish (-(K:ℤ)+k) 0 (Nat.zero_le _) ih
  have at0 := cont K
  simp only [neg_add_cancel] at at0
  change trapped _ _ at at0
  rcases at0 with z|⟨z,_⟩ <;> omega

#print axioms trapped_step
#print axioms no_interior
end DivReflect
