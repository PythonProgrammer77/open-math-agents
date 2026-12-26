import Mathlib
namespace Axes

section Geometry
variable {ι : Type*} [DecidableEq ι]
def ray (i : ι) (s : ℝ) (k : ι) : ℝ := if k = i then s else 0
def mirror (i : ι) (v : ι → ℝ) (k : ι) : ℝ := 2 * ray i (v i) k - v k

theorem reflection (i j : ι) (s : ℝ) :
    mirror i (ray j s) = ray j (if i = j then s else -s) := by
  funext k
  by_cases h : i = j
  · subst j
    by_cases hk : k = i <;> simp [mirror, ray, hk]
    ring
  by_cases hk : k = j <;> simp [mirror, ray, h, hk]
end Geometry

section Words
variable {E : Type*} [DecidableEq E] (b : E → E)
def act (x y : E) := if y = x ∨ y = b x then y else b y
def swap (x y : E) := (act b x y, act b y x)
def U : List E → List E
  | [] => []
  | x::w => x :: (U w).map (act b x)

theorem length (w : List E) : (U b w).length = w.length := by
  induction w <;> simp_all [U]

variable (hb : Function.Involutive b)
include hb

theorem rule (x y : E) :
    swap b x y = if x=y ∨ y=b x then (y,x) else (b y,b x) := by
  have h : x = b y ↔ y = b x :=
    ⟨fun e => by rw [e, hb y], fun e => by rw [e, hb x]⟩
  simp only [swap,act,h,eq_comm (a := y) (b := x)]
  split <;> rfl

theorem same (x y : E) : act b (act b x y) = act b y := by
  unfold act
  split
  · rfl
  funext z
  simp only [hb y, or_comm]

theorem flip (x y : E) : act b x (b y) = b (act b x y) := by
  have h : b y = x ↔ y = b x :=
    ⟨fun e => by rw [← e,hb y],fun e => by rw [e,hb x]⟩
  have iff' : (b y = x ∨ b y = b x) ↔ (y = x ∨ y = b x) := by
    rw [h,hb.injective.eq_iff,or_comm]
  simp only [act,iff']
  split <;> rfl

theorem cancel (x y : E) : act b x (act b x y) = y := by
  by_cases h : y = x ∨ y = b x
  · have t : act b x y = y := if_pos h
    rw [t,t]
  have t : act b x y = b y := if_neg h
  rw [t,flip b hb,t,hb]

theorem commute (x y : E) : act b x ∘ act b y = act b y ∘ act b x := by
  funext z
  simp only [Function.comp_apply]
  by_cases h : z = x ∨ z = b x
  · have t : act b x z = z := if_pos h
    rw [t]
    by_cases g : z = y ∨ z = b y
    · rw [show act b y z = z from if_pos g,t]
    rw [show act b y z = b z from if_neg g,flip b hb,t]
  have t : act b x z = b z := if_neg h
  rw [t,flip b hb]
  by_cases g : z = y ∨ z = b y
  · rw [show act b y z = z from if_pos g,t]
  rw [show act b y z = b z from if_neg g,flip b hb,t]

theorem map_act (x : E) (w : List E) :
    U b (w.map (act b x)) = (U b w).map (act b x) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    simp only [List.map_cons,U,ih,same b hb,List.map_map,commute b hb x y]

theorem inverse : Function.Involutive (U b) := by
  intro w
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [U,map_act b hb,ih,List.map_map]
    rw [show act b x ∘ act b x = id from funext (cancel b hb x), List.map_id]

/-- Untwisting a twisted adjacent exchange at any position gives the ordinary exchange. -/
theorem conjugates (pre : List E) (x y : E) (post : List E) :
    ∃ a c tail, U b (pre ++ x::y::post) = U b pre ++ a::c::tail ∧
      U b (pre ++ (swap b x y).1::(swap b x y).2::post) = U b pre ++ c::a::tail := by
  induction pre with
  | nil =>
    refine ⟨x,act b x y,(U b post).map (act b x ∘ act b y),?_,?_⟩
    · simp [U]
    · simp only [List.nil_append,swap,U,List.map_cons,same b hb,cancel b hb,List.map_map,
        commute b hb x y]
  | cons z pre ih =>
    obtain ⟨a,c,t,s,u⟩ := ih
    exact ⟨act b z a,act b z c,t.map (act b z), by simp [U,s],by simp [U,u]⟩
end Words
end Axes
