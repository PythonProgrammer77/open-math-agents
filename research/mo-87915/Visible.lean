import Mathlib

namespace Visible
open Finset
noncomputable section

abbrev primes (n : ℕ) := ↥n.primeFactors
abbrev Residues (n : ℕ) := (p : primes n) → ZMod p.val

def red (n : ℕ) : ZMod n →+* Residues n :=
  RingHom.pi fun p => ZMod.castHom (Nat.mem_primeFactors.mp p.property).2.1 _

theorem onto (n : ℕ) : Function.Surjective (red n) := by
  have hp : Pairwise (fun p q : primes n => p.val.Coprime q.val) := by
    intro p q e
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => e (Subtype.ext h))
  have hd : (∏ p : primes n, p.val) ∣ n := by
    exact (prod_finset_coe (fun p : ℕ => p) n.primeFactors).symm ▸ Nat.prod_primeFactors_dvd n
  intro y
  obtain ⟨z,rfl⟩ := (ZMod.prodEquivPi (fun p : primes n => p.val) hp).surjective y
  obtain ⟨x,rfl⟩ := ZMod.castHom_surjective hd z
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(a : ZMod n), by rw [map_intCast,map_intCast,map_intCast]⟩

def allowed (p : ℕ) (a : ZMod p) := a ∉ ({0,1,2} : Finset (ZMod p))

theorem localCount (p : ℕ) (h : 3 ≤ p) :
    Nat.card {a : ZMod p // allowed p a} = p - 3 := by
  let : NeZero p := ⟨by omega⟩
  have v1 : (1 : ZMod p).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (show 1 < p by omega)
  have v2 : (2 : ZMod p).val = 2 := by
    simpa using ZMod.val_natCast_of_lt (show 2 < p by omega)
  have h01 : (0:ZMod p) ≠ 1 := fun e => by rw [← e,ZMod.val_zero] at v1; omega
  have h02 : (0:ZMod p) ≠ 2 := fun e => by rw [← e,ZMod.val_zero] at v2; omega
  have h12 : (1:ZMod p) ≠ 2 := fun e => by rw [← e,v1] at v2; omega
  unfold allowed
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card,
    Fintype.card_coe]
  simp [h01,h02,h12]

def split {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (P : H → Prop) :
    {x // P (f x)} ≃ ({y // P y} × f.ker) := by
  choose s hs using hf
  exact {
    toFun := fun x => (⟨f x, x.property⟩, ⟨x.val - s (f x), by
      rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
    invFun := fun y => ⟨y.2.val + s y.1, by
      have h : f y.2 = 0 := y.2.property
      simpa [map_add, h, hs] using y.1.property⟩
    left_inv := fun x => by simp
    right_inv := fun y => by
      have h : f y.2 = 0 := y.2.property
      ext <;> simp [h,hs] }

def Slopes (n : ℕ) := {x : ZMod n // ∀ p : primes n, allowed p.val (red n x p)}

theorem count {n : ℕ} (hn : Odd n) :
    (Nat.card (Slopes n) : ℚ) = (n:ℚ) * ∏ p ∈ n.primeFactors, (1 - 3 / (p:ℚ)) := by
  let f := (red n).toAddMonoidHom
  have hf : Function.Surjective f := onto n
  have H : n = (∏ p : primes n, p.val) * Nat.card f.ker := by
    have h := Nat.card_congr (split f hf (fun _ => True))
    simpa [Nat.card_prod, Nat.card_pi, Nat.card_zmod] using h
  have h3 (p : primes n) : 3 ≤ p.val := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp p.property
    have h := pr.two_le
    by_contra! bad
    have e : p.val = 2 := by omega
    rw [e] at d
    exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr d)
  have h : Nat.card (Slopes n) = (∏ p : primes n, (p.val-3)) * Nat.card f.ker := by
    change Nat.card {x : ZMod n // ∀ p : primes n, allowed p.val (f x p)} = _
    rw [Nat.card_congr (split f hf (fun y => ∀ p : primes n, allowed p.val (y p))),
      Nat.card_prod, Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_pi]
    simp_rw [fun p : primes n => localCount p.val (h3 p)]
  rw [h, Nat.cast_mul, Nat.cast_prod, ← prod_finset_coe (fun p : ℕ => (1 - 3 / (p:ℚ))) n.primeFactors]
  have Hq := congrArg (Nat.cast (R := ℚ)) H
  rw [Nat.cast_mul, Nat.cast_prod] at Hq
  rw [Hq, mul_right_comm]
  erw [← prod_mul_distrib (s:= Finset.univ (α := primes n)) (f:=fun p => (p.val:ℚ)) (g:=fun p => 1-3/(p.val:ℚ))]
  congr 1
  apply prod_congr rfl
  intro p _
  have nz : (p.val:ℚ) ≠ 0 := by exact_mod_cast (show p.val ≠ 0 by have := h3 p; omega)
  rw [Nat.cast_sub (h3 p)]
  push_cast
  field_simp

/-- A primitive first edge can be sent to (1,0) by a determinant-one matrix. -/
theorem normalize (x y : ℤ) (h : IsCoprime x y) :
    ∃ a b c d : ℤ, a*d-b*c = 1 ∧ a*x+b*y = 1 ∧ c*x+d*y = 0 := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,-y,x,by linear_combination h,h,by ring⟩

theorem same_shape (n t u : ℤ) :
    (∃ a b c d : ℤ, a*d-b*c=1 ∧ a=1 ∧ c=0 ∧ a*t+b*n=u ∧ c*t+d*n=n)
      ↔ n ∣ u-t := by
  constructor
  · rintro ⟨a,b,c,d,_,rfl,rfl,h,_⟩
    exact ⟨b,by linear_combination -h⟩
  rintro ⟨b,h⟩
  exact ⟨1,b,0,1,by norm_num,rfl,rfl,by linear_combination -h,by ring⟩
end
end Visible
