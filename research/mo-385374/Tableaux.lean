import Mathlib

/-!
# A bijection on standard Young tableaux, MO 385374

Cells carry row and column coordinates starting at zero. The theorem also
allows shapes with gaps in rows, as long as each column is top-justified.
-/
noncomputable section
namespace TwoMaj
open Finset
open scoped Classical

structure Shape (C : Type) where
  row : C → ℕ
  col : C → ℕ
  height : ℕ
  width : ℕ
  hr : ∀ x, row x < height
  hc : ∀ x, col x < width
  unique : ∀ x y, row x = row y → col x = col y → x = y
  above : ∀ y, 0 < row y → ∃ x, row x + 1 = row y ∧ col x = col y

variable {C : Type} {n : ℕ} {D : Shape C}

def Edge (D : Shape C) (x y : C) :=
  (D.row x = D.row y ∧ D.col x < D.col y) ∨
  (D.row x + 1 = D.row y ∧ D.col x = D.col y)

def Valid (D : Shape C) (T : C ≃ Fin n) := ∀ x y, Edge D x y → T x < T y
abbrev SYT (D : Shape C) (n : ℕ) := {T : C ≃ Fin n // Valid D T}

def Next (T : C ≃ Fin n) (x y : C) := (T x).val + 1 = (T y).val
def Touch (T : C ≃ Fin n) (x y : C) := Next T x y ∨ Next T y x
def Safe (D : Shape C) (x y : C) := ¬ Edge D x y ∧ ¬ Edge D y x

lemma touch_order {T : C ≃ Fin n} {u v : C} (h : Touch T u v) (x y : C)
    (h1 : ¬(x=u ∧ y=v)) (h2 : ¬(x=v ∧ y=u)) :
    T (Equiv.swap u v x) < T (Equiv.swap u v y) ↔ T x < T y := by
  have ne : ∀ a b, a ≠ b → (T a).val ≠ (T b).val :=
    fun a b hab he => hab (T.injective (Fin.ext he))
  unfold Touch Next at h
  simp only [Fin.lt_def]
  by_cases xu : x = u <;> by_cases xv : x = v <;>
    by_cases yu : y = u <;> by_cases yv : y = v <;>
    simp_all only [Equiv.swap_apply_def,↓reduceIte] <;> grind

def toggle (u v : C) (h : Safe D u v) (T : SYT D n) : SYT D n :=
  if he : Touch T.val u v then
    ⟨(Equiv.swap u v).trans T.val, by
      intro x y hxy
      apply (touch_order he x y ?_ ?_).mpr (T.property x y hxy)
      · rintro ⟨rfl,rfl⟩; exact h.1 hxy
      · rintro ⟨rfl,rfl⟩; exact h.2 hxy⟩
  else T

def move (u v : C) (h : Safe D u v) : SYT D n ≃ SYT D n :=
  Function.Involutive.toPerm (toggle u v h) (by
    intro T
    by_cases he : Touch T.val u v
    · have ht : Touch ((Equiv.swap u v).trans T.val) u v := by
        simpa [Touch,Next,or_comm] using he
      apply Subtype.ext
      simp only [toggle,dif_pos he,dif_pos ht]
      ext x
      simp
    · simp [toggle,he])

variable [Fintype C]
def weight (T : C ≃ Fin n) (x : C) : ℤ := (n:ℤ) - 1 - (T x).val
def score (R : C → C → Prop) (T : SYT D n) : ℤ :=
  ∑ x, ∑ y, if Next T.val x y ∧ R y x then weight T.val x else 0
def cost (f : C → ℕ) (T : SYT D n) := score (fun x y => f x < f y) T

def Close (f : C → ℕ) (u v : C) :=
  f u < f v ∧ ∀ z, f u < f z → f z < f v → False

omit [Fintype C] in
lemma close_cmp {f : C → ℕ} {u v : C} (hf : Function.Injective f) (h : Close f u v)
    (x y : C) (h1 : ¬(x=u ∧ y=v)) (h2 : ¬(x=v ∧ y=u)) :
    f (Equiv.swap u v x) < f (Equiv.swap u v y) ↔ f x < f y := by
  have h3 := h.2 x
  have h4 := h.2 y
  have h5 := h.1
  have hn : ∀ a b, a ≠ b → f a ≠ f b := fun _ _ => hf.ne
  simp only [Equiv.swap_apply_def]
  split_ifs <;> grind

lemma cost_move {f : C → ℕ} (hf : Function.Injective f) {u v : C} (h : Close f u v)
    (hs : Safe D u v) (T : SYT D n) :
    cost (f ∘ Equiv.swap u v) (move u v hs T) = cost f T := by
  change cost _ (toggle u v hs T) = _
  unfold cost score
  by_cases he : Touch T.val u v
  · rw [toggle,dif_pos he]
    refine Fintype.sum_equiv (Equiv.swap u v) _ _ fun x => ?_
    refine Fintype.sum_equiv (Equiv.swap u v) _ _ fun y => ?_
    simp [Next,weight]
    split_ifs <;> rfl
  · rw [toggle,dif_neg he]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hc : Next T.val x y
    · have h1 : ¬(y=u ∧ x=v) := by rintro ⟨rfl,rfl⟩; exact he (.inr hc)
      have h2 : ¬(y=v ∧ x=u) := by rintro ⟨rfl,rfl⟩; exact he (.inl hc)
      simp only [Function.comp_apply, close_cmp hf h y x h1 h2]
      split_ifs <;> rfl
    · simp [hc]

def invs (f g : C → ℕ) :=
  univ.filter fun p : C × C => f p.1 < f p.2 ∧ g p.2 < g p.1

def Agrees (D : Shape C) (f g : C → ℕ) :=
  ∀ x y, Edge D x y → (f x < f y ↔ g x < g y)

lemma shorter {f g : C → ℕ} (hf : Function.Injective f) {u v : C} (h : Close f u v)
    (hg : g v < g u) : invs (f ∘ Equiv.swap u v) g ⊂ invs f g := by
  constructor
  · rintro ⟨x,y⟩ hxy
    obtain ⟨_,ht,hs⟩ := mem_filter.mp hxy
    change f (Equiv.swap u v x) < f (Equiv.swap u v y) at ht
    change g y < g x at hs
    have h1 : ¬(x=u ∧ y=v) := by
      rintro ⟨rfl,rfl⟩
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at ht
      exact (not_lt_of_ge h.1.le) ht
    have h2 : ¬(x=v ∧ y=u) := by rintro ⟨rfl,rfl⟩; exact (not_lt_of_ge hg.le) hs
    exact mem_filter.mpr ⟨mem_univ _,(close_cmp hf h x y h1 h2).mp ht,hs⟩
  · intro hsub
    have hm : (u,v) ∈ invs f g := mem_filter.mpr ⟨mem_univ _,h.1,hg⟩
    have he := (mem_filter.mp (hsub hm)).2.1
    change f (Equiv.swap u v u) < f (Equiv.swap u v v) at he
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right] at he
    exact (not_lt_of_ge h.1.le) he

lemma relabel {f g : C → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Agrees D f g) (n : ℕ) :
    ∃ e : SYT D n ≃ SYT D n, ∀ T, cost g (e T) = cost f T := by
  by_cases hi : (invs f g).Nonempty
  · obtain ⟨⟨u,v⟩,huv,small⟩ := exists_min_image (invs f g)
      (fun p => f p.2 - f p.1) hi
    obtain ⟨_,h1,h2⟩ := mem_filter.mp huv
    change f u < f v at h1
    change g v < g u at h2
    have hc : Close f u v := by
      refine ⟨h1,?_⟩
      intro z huz hzv
      by_cases hx : g z < g u
      · have hs : f v - f u ≤ f z - f u :=
          small (u,z) (mem_filter.mpr ⟨mem_univ _,huz,hx⟩)
        omega
      · have hs : f v - f u ≤ f v - f z :=
          small (z,v) (mem_filter.mpr ⟨mem_univ _,hzv,show g v < g z by omega⟩)
        omega
    have hs : Safe D u v := by
      exact ⟨fun he => (not_lt_of_ge h2.le) ((h u v he).mp h1),
        fun he => (not_lt_of_ge h1.le) ((h v u he).mpr h2)⟩
    have ha : Agrees D (f ∘ Equiv.swap u v) g := by
      intro x y he
      exact (close_cmp hf hc x y
        (by rintro ⟨rfl,rfl⟩;exact hs.1 he)
        (by rintro ⟨rfl,rfl⟩;exact hs.2 he)).trans (h x y he)
    obtain ⟨e,he⟩ := relabel (hf.comp (Equiv.swap u v).injective) hg ha n
    exact ⟨(move u v hs).trans e,fun T =>
      (he _).trans (cost_move hf hc hs T)⟩
  · have hlt (x y : C) : f x < f y ↔ g x < g y := by
      have hn : ∀ x y, f x < f y → ¬g y < g x :=
        fun x y hxy hyx => hi ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy,hyx⟩⟩
      have he : f x = f y ↔ g x = g y := hf.eq_iff.trans hg.eq_iff.symm
      have := hn x y
      have := hn y x
      omega
    refine ⟨Equiv.refl _,fun T => ?_⟩
    have eq : (fun x y => f x < f y) = (fun x y => g x < g y) :=
      funext fun x => funext fun y => propext (hlt x y)
    unfold cost; rw [eq]; rfl
termination_by (invs f g).card
decreasing_by exact card_lt_card (shorter hf hc h2)

lemma outgoing (T : C ≃ Fin n) (x : C) (b : ℤ) :
    (∑ y, if Next T x y then weight T x * b else 0) = weight T x * b := by
  by_cases h : (T x).val + 1 < n
  · let z : Fin n := ⟨(T x).val+1,h⟩
    obtain ⟨y,hy⟩ := T.surjective z
    rw [sum_eq_single_of_mem y (mem_univ y)]
    · rw [if_pos (show Next T x y by unfold Next; rw [hy])]
    · intro w _ hw
      exact if_neg (fun e => hw (T.injective (by rw [hy]; exact Fin.ext e.symm)))
  · have e : weight T x = 0 := by unfold weight; omega
    simp [e]

lemma incoming (T : C ≃ Fin n) (y : C) (b : ℤ) (hb : b = 0 ∨ 0 < (T y).val) :
    (∑ x, if Next T x y then weight T x * b else 0) = (weight T y + 1) * b := by
  rcases hb with rfl|h
  · simp
  let z : Fin n := ⟨(T y).val-1,by omega⟩
  obtain ⟨x,hx⟩ := T.surjective z
  have e : Next T x y := by unfold Next; rw [hx]; dsimp [z]; omega
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · rw [if_pos e]
    congr 1
    unfold weight; unfold Next at e
    omega
  · intro w _ hw
    refine if_neg (fun he => hw (T.injective (Fin.ext ?_)))
    unfold Next at he e
    omega

lemma flow (T : C ≃ Fin n) (A : C → ℤ) (h : ∀ x, A x = 0 ∨ 0 < (T x).val) :
    (∑ x, ∑ y, if Next T x y then weight T x * (A y - A x) else 0) =
      ∑ x, A x := by
  have ite_sub_zero (P : Prop) [Decidable P] (a b : ℤ) :
      (if P then a-b else 0) = (if P then a else 0) - (if P then b else 0) := by
    by_cases he : P <;> simp [he]
  simp only [mul_sub,ite_sub_zero,sum_sub_distrib]
  rw [sum_comm (f := fun x y => if Next T x y then weight T x * A y else 0)]
  simp_rw [fun y => incoming T y (A y) (h y),outgoing]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intros; ring

def orderKey (D : Shape C) (t : ℕ → ℕ) (x : C) := t (D.row x) * D.width + D.col x

omit [Fintype C] in
lemma key_lt (D : Shape C) (t : ℕ → ℕ) (x y : C) :
    orderKey D t x < orderKey D t y ↔
    t (D.row x) < t (D.row y) ∨ (t (D.row x) = t (D.row y) ∧ D.col x < D.col y) := by
  have hx := D.hc x
  have hy := D.hc y
  unfold orderKey
  rcases lt_trichotomy (t (D.row x)) (t (D.row y)) with h|h|h
  · have hh := Nat.mul_le_mul_right D.width h
    rw [Nat.succ_mul] at hh
    omega
  · rw [h]; omega
  · have hh := Nat.mul_le_mul_right D.width h
    rw [Nat.succ_mul] at hh
    omega

omit [Fintype C] in
lemma key_inj (D : Shape C) (t : ℕ → ℕ)
    (ht : ∀ i j, i < D.height → j < D.height → t i = t j → i = j) :
    Function.Injective (orderKey D t) := by
  intro x y he
  have hx := key_lt D t x y
  have hy := key_lt D t y x
  apply D.unique
  · exact ht _ _ (D.hr x) (D.hr y) (by omega)
  · omega

def start (h k i : ℕ) := if i < k then i else k+(h-i)
def middle (h k i : ℕ) := if k < i then h-i else h+i

omit [Fintype C] in
lemma start_inj (D : Shape C) (k : ℕ) :
    Function.Injective (orderKey D (start D.height k)) := by
  apply key_inj
  intro i j hi hj ht
  unfold start at ht; split_ifs at ht <;> omega

omit [Fintype C] in
lemma middle_inj (D : Shape C) (k : ℕ) :
    Function.Injective (orderKey D (middle D.height k)) := by
  apply key_inj
  intro i j hi hj ht
  unfold middle at ht; split_ifs at ht <;> omega

omit [Fintype C] in
lemma agree_keys (D : Shape C) (k : ℕ) :
    Agrees D (orderKey D (start D.height k)) (orderKey D (middle D.height k)) := by
  intro x y he
  have hx := D.hr x
  have hy := D.hr y
  rw [key_lt,key_lt]
  unfold Edge at he
  unfold start middle
  split_ifs <;> omega

def mark (D : Shape C) (k : ℕ) (x : C) : ℤ := if k < D.row x then 1 else 0

omit [Fintype C] in
lemma mark_positive (k : ℕ) (T : SYT D n) (x : C) :
    mark D k x = 0 ∨ 0 < (T.val x).val := by
  by_cases he : k < D.row x
  · obtain ⟨y,hr,hc⟩ := D.above x (by omega)
    have hlt : (T.val y).val < (T.val x).val := T.property y x (.inr ⟨hr,hc⟩)
    omega
  · left; simp [mark,he]

omit [Fintype C] in
lemma change_pair (k : ℕ) (x y : C) (T : SYT D n) :
    (if Next T.val x y ∧ orderKey D (middle D.height k) y <
        orderKey D (middle D.height k) x then weight T.val x else 0) -
    (if Next T.val x y ∧ orderKey D (start D.height (k+1)) y <
        orderKey D (start D.height (k+1)) x then weight T.val x else 0) =
    if Next T.val x y then weight T.val x * (mark D k y - mark D k x) else 0 := by
  have hx := D.hr x
  have hy := D.hr y
  by_cases he : Next T.val x y
  · simp only [he,true_and,ite_true,key_lt,mark,middle,start]
    by_cases h1 : k < D.row x <;> by_cases h2 : k < D.row y <;>
      split_ifs <;> omega
  · simp [he]

lemma rotate (k : ℕ) (T : SYT D n) :
    cost (orderKey D (middle D.height k)) T -
    cost (orderKey D (start D.height (k+1))) T = ∑ x, mark D k x := by
  rw [← flow T.val (mark D k) (mark_positive k T)]
  unfold cost score
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  convert change_pair k x y T using 1
  congr 2

def shift (D : Shape C) (k : ℕ) : ℤ := ∑ x, (min k (D.row x) : ℕ)

lemma shift_succ (D : Shape C) (k : ℕ) :
    shift D (k+1) = shift D k + ∑ x, mark D k x := by
  unfold shift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold mark; split <;> omega

theorem stages (D : Shape C) (n k : ℕ) :
    ∃ e : SYT D n ≃ SYT D n, ∀ T,
      cost (orderKey D (start D.height k)) (e T) + shift D k =
      cost (orderKey D (start D.height 0)) T := by
  induction k with
  | zero => exact ⟨Equiv.refl _,fun T => by simp [shift]⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨p,hp⟩ := relabel (start_inj D k) (middle_inj D k) (agree_keys D k) n
    refine ⟨e.trans p,fun T => ?_⟩
    rw [Equiv.trans_apply,shift_succ]
    have h1 := hp (e T)
    have h2 := he T
    have h3 := rotate k (p (e T))
    omega

def schur (T : SYT D n) := score (fun y x => D.row x < D.row y) T
def natural (T : SYT D n) := score (fun y x => D.row y < D.row x) T
def bStat (D : Shape C) : ℤ := ∑ x, (D.row x : ℤ)

omit [Fintype C] in
lemma horizontal (T : SYT D n) (x y : C) (he : Next T.val x y)
    (hr : D.row y = D.row x) : ¬ D.col y < D.col x := by
  intro hc
  have h : (T.val y).val < (T.val x).val := T.property y x (.inl ⟨hr,hc⟩)
  unfold Next at he; omega

lemma first_cost (T : SYT D n) :
    cost (orderKey D (start D.height 0)) T = schur T := by
  unfold cost schur score
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hx := D.hr x
  have hy := D.hr y
  by_cases he : Next T.val x y
  · have h := horizontal T x y he
    simp only [he,true_and,key_lt,start]
    split_ifs <;> omega
  · simp [he]

lemma last_cost (T : SYT D n) :
    cost (orderKey D (start D.height D.height)) T = natural T := by
  unfold cost natural score
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hx := D.hr x
  have hy := D.hr y
  by_cases he : Next T.val x y
  · have h := horizontal T x y he
    simp only [he,true_and,key_lt,start,if_pos hx,if_pos hy]
    split_ifs <;> omega
  · simp [he]

/-- A bijection for every finite top-justified shape, with no size bound. -/
theorem bijection (D : Shape C) (n : ℕ) :
    ∃ e : SYT D n ≃ SYT D n, ∀ T, natural (e T) = schur T - bStat D := by
  obtain ⟨e,he⟩ := stages D n D.height
  refine ⟨e,fun T => ?_⟩
  have hs : shift D D.height = bStat D := by
    unfold shift bStat
    refine sum_congr rfl fun x _ => ?_
    rw [min_eq_right (D.hr x).le]
  specialize he T
  rw [hs,first_cost,last_cost] at he
  omega

section Young
variable {h w : ℕ}

abbrev Cells (lam : Fin h → ℕ) (w : ℕ) :=
  {p : Fin h × Fin w // p.2.val < lam p.1}

def diagram (lam : Fin h → ℕ) (hl : Antitone lam) (w : ℕ) :
    Shape (Cells lam w) where
  row x := x.val.1.val
  col x := x.val.2.val
  height := h
  width := w
  hr x := x.val.1.isLt
  hc x := x.val.2.isLt
  unique := by
    intro x y e1 e2
    exact Subtype.ext (Prod.ext (Fin.ext e1) (Fin.ext e2))
  above := by
    intro y hy
    let i := y.val.1
    change 0 < i.val at hy
    let j : Fin h := ⟨i.val-1,by omega⟩
    have hj : j ≤ i := Nat.sub_le _ _
    refine ⟨⟨(j,y.val.2),lt_of_lt_of_le y.property (hl hj)⟩,?_,rfl⟩
    exact Nat.sub_add_cancel hy

/-- The cells of each row appear in increasing order and the vertical
relations are those of the Ferrers diagram. Take w at least the largest part. -/
theorem young (lam : Fin h → ℕ) (hl : Antitone lam) (w : ℕ) :
    let shape := diagram lam hl w
    let size := Fintype.card (Cells lam w)
    ∃ e : SYT shape size ≃ SYT shape size, ∀ T, natural (e T) = schur T - bStat shape :=
  bijection _ _

end Young
end TwoMaj
