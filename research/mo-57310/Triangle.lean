import Mathlib

/-!
# Infinite quotients of the (2,4,4) triangle group
MathOverflow 57310. We use the two-generator presentation of the question.
-/
namespace Triangle244
open scoped Pointwise

def relations : Set (FreeGroup Bool) :=
  {(FreeGroup.of false)^2, (FreeGroup.of true)^4,
   (FreeGroup.of false * FreeGroup.of true)^4}

abbrev Delta := PresentedGroup relations
def a : Delta := PresentedGroup.of false
def b : Delta := PresentedGroup.of true

lemma a2 : a^2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := (FreeGroup.of false)^2) (by simp [relations])
  rw [map_pow] at h
  exact h

lemma b4 : b^4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := (FreeGroup.of true)^4) (by simp [relations])
  rw [map_pow] at h
  exact h

lemma ab4 : (a*b)^4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := (FreeGroup.of false * FreeGroup.of true)^4) (by simp [relations])
  rw [map_pow,map_mul] at h
  exact h

def x := a*b^2
def y := b*a*b

lemma ai : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq,a2])
lemma bi : b⁻¹ = b^3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ',b4])

lemma rotate_x : MulAut.conj b x = y := by
  rw [MulAut.conj_apply,x,y]; group

lemma rotate_y : MulAut.conj b y = x⁻¹ := by
  rw [MulAut.conj_apply,x,y,mul_inv_rev,ai]
  have h : (b^2)⁻¹ = b^2 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact b4)
  rw [h]; group; norm_num [sq]

lemma commute_xy : Commute x y := by
  have h : x*y⁻¹*x⁻¹*y = 1 := by
    rw [x,y,mul_inv_rev,mul_inv_rev,mul_inv_rev,ai]
    calc
      _ = a*b*a*(b^3)⁻¹*a*b*a*b := by group
      _ = (a*b)^4 := by rw [← bi, inv_inv]; group; simp [pow_succ, mul_assoc]
      _ = 1 := ab4
  apply Commute.inv_right_iff.mp
  show x * y⁻¹ = y⁻¹ * x
  calc
    _ = (x*y⁻¹*x⁻¹*y)*(y⁻¹*x) := by group
    _ = _ := by rw [h, one_mul]

def Normal (g : Delta) : Prop := ∃ i j k : ℤ, g = x^i * y^j * b^k

lemma rotate_normal {g : Delta} (hg : Normal g) : Normal (b*g) := by
  obtain ⟨i,j,k,rfl⟩ := hg
  refine ⟨-j,i,1+k,?_⟩
  have h : b * (x^i*y^j) * b⁻¹ = x^(-j)*y^i := by
    rw [← MulAut.conj_apply, map_mul, map_zpow, map_zpow, rotate_x, rotate_y,
      inv_zpow, ← zpow_neg, (commute_xy.zpow_zpow (-j) i).eq]
  rw [zpow_add, zpow_one, ← h]
  group

lemma reflect_normal {g : Delta} (hg : Normal g) : Normal (a*g) := by
  obtain ⟨i,j,k,h⟩ := rotate_normal (rotate_normal hg)
  refine ⟨1+i,j,k,?_⟩
  rw [zpow_add,zpow_one, mul_assoc, mul_assoc, ← mul_assoc (x^i), ← h,x]
  calc
    _ = a*b^4*g := by rw [b4, mul_one]
    _ = _ := by group

lemma normal (g : Delta) : Normal g := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := relations))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0,0,0,by simp⟩
  | mul_left s hs g _ hg =>
    obtain ⟨i,rfl⟩ := hs
    cases i
    · exact reflect_normal hg
    · exact rotate_normal hg
  | inv_mul_cancel s hs g _ hg =>
    obtain ⟨i,rfl⟩ := hs
    cases i
    · change Normal (a⁻¹*g)
      rw [ai]; exact reflect_normal hg
    · change Normal (b⁻¹*g)
      rw [bi, pow_succ', sq, mul_assoc, mul_assoc]
      exact rotate_normal (rotate_normal (rotate_normal hg))

variable {G : Type*} [Group G] (f : Delta →* G)

lemma infinite_translation [Infinite G] (hf : Function.Surjective f) :
    ¬ IsOfFinOrder (f x) := by
  intro h
  have hy : IsOfFinOrder (f y) := by
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
    rw [← rotate_x, MulAut.conj_apply, map_mul, map_mul, map_inv, ← MulAut.conj_apply,
      ← map_pow, he, map_one]
  have hb : IsOfFinOrder (f b) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, by rw [← map_pow,b4,map_one]⟩
  apply Set.infinite_univ (α := G)
  apply ((h.finite_zpowers.mul hy.finite_zpowers).mul hb.finite_zpowers).subset
  intro g _
  obtain ⟨w,rfl⟩ := hf g
  obtain ⟨i,j,k,rfl⟩ := normal w
  rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow]
  exact Set.mul_mem_mul (Set.mul_mem_mul
    ((Subgroup.zpowers _).zpow_mem (Subgroup.mem_zpowers _) _)
    ((Subgroup.zpowers _).zpow_mem (Subgroup.mem_zpowers _) _))
    ((Subgroup.zpowers _).zpow_mem (Subgroup.mem_zpowers _) _)

lemma independent [Infinite G] (hf : Function.Surjective f) (i j : ℤ)
    (h : f x ^ i * f y ^ j = 1) : i = 0 ∧ j = 0 := by
  have he : f x ^ i = f y ^ (-j) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h
  have hr := congrArg (MulAut.conj (f b)) he
  have hx : MulAut.conj (f b) (f x) = f y := by
    rw [← rotate_x,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  have hy : MulAut.conj (f b) (f y) = (f x)⁻¹ := by
    rw [← map_inv,← rotate_y,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rw [map_zpow,map_zpow,hx,hy,inv_zpow,← zpow_neg,neg_neg] at hr
  have hs : (f x) ^ (i*i+j*j) = 1 := by
    rw [zpow_add, zpow_mul, he, ← zpow_mul, mul_comm (-j), zpow_mul, hr, zpow_neg,
      zpow_mul (f x) j j, inv_mul_cancel]
  have hz : i*i+j*j = 0 := by
    by_contra hn
    exact infinite_translation f hf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨_,hn,hs⟩)
  constructor <;> nlinarith [sq_nonneg i, sq_nonneg j]

lemma rotation_order [Infinite G] (hf : Function.Surjective f) :
    orderOf (f b) = 4 := by
  have hd : orderOf (f b) ∣ 4 :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow,b4,map_one])
  have h2 : ¬orderOf (f b) ∣ 2 := by
    intro he
    have hb := orderOf_dvd_iff_pow_eq_one.mp he
    apply infinite_translation f hf
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨2,by decide,by rw [x,map_mul,map_pow,hb,mul_one,← map_pow,a2,map_one]⟩
  have hle : orderOf (f b) ≤ 4 := Nat.le_of_dvd (by decide) hd
  generalize orderOf (f b) = m at *
  interval_cases m <;> simp_all

/-- The quotient map itself is an isomorphism whenever its target is infinite. -/
theorem quotient_injective [Infinite G] (hf : Function.Surjective f) : Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro g h
  obtain ⟨i,j,k,rfl⟩ := normal g
  rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow] at h
  have he : (f x)^i * (f y)^j = ((f b)^k)⁻¹ := eq_inv_of_mul_eq_one_left h
  have hc : Commute (f x) (f y) := commute_xy.map f
  have ht : (f x)^(i*4) * (f y)^(j*4) = 1 := by
    rw [zpow_mul, zpow_mul (f y), ← (hc.zpow_zpow i j).mul_zpow, he, inv_zpow,
      ← zpow_mul, mul_comm k, zpow_mul]
    have hr : (f b)^(4:ℤ) = 1 := by norm_cast; rw [← map_pow, b4, map_one]
    rw [hr, one_zpow, inv_one]
  obtain ⟨hi,hj⟩ := independent f hf _ _ ht
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  simp only [hi0,hj0,zpow_zero,one_mul] at h ⊢
  rw [← orderOf_dvd_iff_zpow_eq_one,rotation_order f hf] at h
  apply orderOf_dvd_iff_zpow_eq_one.mp
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one b4)) h

private def halfTurn : Equiv.Perm (ℤ × ℤ) where
  toFun p := (1-p.1,-p.2)
  invFun p := (1-p.1,-p.2)
  left_inv := by intro ⟨u,v⟩; simp
  right_inv := by intro ⟨u,v⟩; simp

private def quarterTurn : Equiv.Perm (ℤ × ℤ) where
  toFun p := (-p.2,p.1)
  invFun p := (p.2,-p.1)
  left_inv := by intro ⟨u,v⟩; simp
  right_inv := by intro ⟨u,v⟩; simp

private def gen : Bool → Equiv.Perm (ℤ × ℤ) := fun t => if t then quarterTurn else halfTurn

private lemma action_rel : ∀ r ∈ relations, FreeGroup.lift gen r = 1 := by
  intro r hr
  simp only [relations,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl <;>
    simp only [map_mul,map_pow,FreeGroup.lift_apply_of] <;>
    apply Equiv.ext <;> rintro ⟨u,v⟩ <;>
    simp [gen,halfTurn,quarterTurn,pow_succ]

theorem triangle_infinite : Infinite Delta := by
  let d := PresentedGroup.toGroup action_rel
  have h : ∀ n : ℕ, d (x^n) (0,0) = ((n:ℤ),0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih]
      have ha : d a = halfTurn := PresentedGroup.toGroup.of action_rel
      have hb : d b = quarterTurn := PresentedGroup.toGroup.of action_rel
      rw [x,map_mul,map_pow,ha,hb]
      simp [halfTurn,quarterTurn,sq,add_comm]
  apply Infinite.of_injective (fun n : ℕ => x^n)
  intro n m e
  change x^n = x^m at e
  have hm := h m
  rw [← e, h] at hm
  simpa using hm

theorem classification :
    Infinite Delta ∧ ∀ (H : Type*) [Group H] (π : Delta →* H),
      Function.Surjective π → (Infinite H ↔ Function.Injective π) := by
  refine ⟨triangle_infinite, ?_⟩
  intro H _ π hs
  constructor
  · intro h
    exact quotient_injective π hs
  · intro h
    let := triangle_infinite
    exact Infinite.of_injective π h

end Triangle244
