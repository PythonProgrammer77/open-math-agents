import Mathlib

/-! MO 447278. A uniformly balanced system of maximal chains, and
counting permutations whose descent set occurs as a initialSet set. -/
noncomputable section
open Finset
namespace BalancedChains

def size (n : ℕ) := (range (n+1)).lcm (Nat.choose n)
def mult (n k : ℕ) := size n / n.choose k
def level (n k : ℕ) : Finset (Finset (Fin n) × ℕ) :=
  (powersetCard k univ) ×ˢ (range (mult n k))

variable {n k : ℕ}

theorem positive (n : ℕ) : 0 < size n := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun _ h => (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp h))).ne'

theorem copies (h : k ≤ n) : mult n k * n.choose k = size n :=
  Nat.div_mul_cancel (dvd_lcm (f := Nat.choose n) (mem_range.mpr (Nat.lt_succ_of_le h)))

theorem card_level (h : k ≤ n) : Fintype.card ↥(level n k) = size n := by
  rw [Fintype.card_coe, level, card_product, card_powersetCard, card_univ,
      Fintype.card_fin, card_range, mul_comm, copies h]

def val (x : ↥(level n k)) := x.1.1

theorem correct (x : ↥(level n k)) : (val x).card = k :=
  (mem_powersetCard.mp (mem_product.mp x.2).1).2

theorem weighted_shadow {U : Finset (Finset (Fin n))}
    (h : k+1 ≤ n) (hu : (U : Set (Finset (Fin n))).Sized (k+1)) :
    U.card * mult n (k+1) ≤ U.shadow.card * mult n k := by
  have hs := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℚ) (Nat.succ_ne_zero k) hu
  simp only [Fintype.card_fin] at hs
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos h)
    (by exact_mod_cast Nat.choose_pos (show k ≤ n by omega))] at hs
  have H : U.card * n.choose k ≤ U.shadow.card * n.choose (k+1) := by exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (show 0 < n.choose k * n.choose (k+1) from
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos h))
  calc
    _ = (U.card * n.choose k) * (mult n (k+1) * n.choose (k+1)) := by ring
    _ ≤ (U.shadow.card * n.choose (k+1)) * (mult n k * n.choose k) := by
      rw [copies h,copies (by omega : k ≤ n)]
      exact Nat.mul_le_mul_right _ H
    _ = _ := by ring

theorem adjacent (h : k+1 ≤ n) :
    ∃ e : ↥(level n (k+1)) ≃ ↥(level n k), ∀ x, val (e x) ⊆ val x := by
  classical
  let r := fun (x : ↥(level n (k+1))) (y : ↥(level n k)) => val y ⊆ val x
  suffices ∃ f : ↥(level n (k+1)) → ↥(level n k), Function.Injective f ∧ ∀ x, r x (f x) by
    obtain ⟨f,hf,hr⟩ := this
    have he := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,(card_level h).trans (card_level (by omega : k ≤ n)).symm⟩
    exact ⟨Equiv.ofBijective f he,hr⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
  intro A
  let U := A.image val
  have hu : (U : Set (Finset (Fin n))).Sized (k+1) := by
    intro s hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    exact correct x
  calc
    A.card ≤ (U ×ˢ range (mult n (k+1))).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      exact fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,(mem_product.mp x.2).2⟩
    _ ≤ (U.shadow ×ˢ range (mult n k)).card := by
      rw [card_product, card_range,card_product,card_range]
      exact weighted_shadow h hu
    _ ≤ _ := by
      rw [← card_image_of_injective _ (Subtype.val_injective (p := (· ∈ level n k)))]
      apply card_le_card
      rintro ⟨s,l⟩ hm
      obtain ⟨hs,hl⟩ := mem_product.mp hm
      obtain ⟨t,ht,hst,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      have hk : s.card = k := Nat.succ.inj (hc.symm.trans (correct x))
      have hm' : (s,l) ∈ level n k :=
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hk⟩,hl⟩
      exact mem_image.mpr ⟨⟨(s,l),hm'⟩,mem_filter.mpr ⟨mem_univ _, x,hx,hst⟩,rfl⟩

/-- Align all levels using the adjacent perfect matchings. -/
def line (n : ℕ) : (k : ℕ) → k ≤ n → (Fin (size n) ≃ ↥(level n k))
  | 0, _ => (Fintype.equivFinOfCardEq (card_level (Nat.zero_le n))).symm
  | k+1, h => (line n k (by omega)).trans (adjacent h).choose.symm

def initialSet (h : k ≤ n) (i : Fin (size n)) := val (line n k h i)

theorem rank (h : k ≤ n) (i : Fin (size n)) : (initialSet h i).card = k := correct _

theorem nested (h : k+1 ≤ n) (i : Fin (size n)) :
    initialSet (show k ≤ n by omega) i ⊆ initialSet h i := by
  let e := (adjacent h).choose
  let x := line n k (by omega) i
  change val x ⊆ val (e.symm x)
  have H : val (e (e.symm x)) ⊆ val (e.symm x) := (adjacent h).choose_spec _
  rwa [e.apply_symm_apply] at H

theorem balanced (h : k ≤ n) (s : Finset (Fin n)) (hs : s.card = k) :
    (univ.filter (fun i => initialSet h i = s)).card = mult n k := by
  rw [← card_range (mult n k)]
  let e := line n k h
  apply card_bij (fun i _ => (e i).1.2)
  · exact fun i _ => (mem_product.mp (e i).2).2
  · intro i hi j hj hij
    apply e.injective
    apply Subtype.ext
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
  · intro a ha
    have hm : (s,a) ∈ level n k :=
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,ha⟩
    let z : ↥(level n k) := ⟨(s,a),hm⟩
    have H : e (e.symm z) = z := e.apply_symm_apply _
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact congrArg val H
    · exact congrArg (fun b : ↥(level n k) => b.1.2) H

/-- Positions are numbered from zero. The last position cannot be a descent. -/
def desc (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ j, j.val = i.val+1 ∧ p j < p i

def permutations (n k : ℕ) :=
  univ.filter (fun p : Equiv.Perm (Fin n) => (desc p).card = k)

def objects (h : k ≤ n) :=
  (permutations n k).sigma (fun p => univ.filter (fun i => initialSet h i = desc p))

/-- Count the compatible pairs using the same chain family at every rank. -/
theorem count (h : k ≤ n) :
    (objects h).card = (size n / n.choose k) * (permutations n k).card := by
  rw [objects,card_sigma]
  calc
    _ = ∑ _p ∈ permutations n k, mult n k :=
      sum_congr rfl (fun p hp => balanced h (desc p) (mem_filter.mp hp).2)
    _ = _ := by simp [mult, mul_comm]

end BalancedChains
