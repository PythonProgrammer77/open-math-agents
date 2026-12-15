import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Right triangles in lattice strips

The empirical columns of R. H. Hardin (OEIS A189814), their pointwise sharp
stabilization at squared height, and the exact first correction band.
-/

namespace GridTriangles
open Finset

structure Legs where
  x₁ : ℤ
  y₁ : ℤ
  x₂ : ℤ
  y₂ : ℤ
  deriving DecidableEq

inductive Face | north | south | east | west
  deriving DecidableEq

instance : Fintype Face := ⟨{.north,.south,.east,.west},fun f => by cases f <;> simp⟩

def Face.vertical : Face → Bool
  | .north | .south => true
  | .east | .west => false

def Directed (f : Face) (d : Legs) : Prop :=
  match f with
  | .north => d.x₁ < 0 ∧ 0 < d.y₁ ∧ 0 < d.x₂ ∧ 0 < d.y₂
  | .south => d.x₁ < 0 ∧ d.y₁ < 0 ∧ 0 < d.x₂ ∧ d.y₂ < 0
  | .east  => 0 < d.x₁ ∧ 0 < d.y₁ ∧ 0 < d.x₂ ∧ d.y₂ < 0
  | .west  => d.x₁ < 0 ∧ 0 < d.y₁ ∧ d.x₂ < 0 ∧ d.y₂ < 0

def Orthogonal (d : Legs) : Prop := d.x₁*d.x₂+d.y₁*d.y₂=0

def swap (d : Legs) : Legs := ⟨d.x₂,d.y₂,d.x₁,d.y₁⟩

/-- Each pair of tilted perpendicular legs has one direction and one order,
using left leg first for north/south and upper leg first for east/west. -/
theorem unique_direction (d : Legs) (ortho : Orthogonal d)
    (tilt : d.x₁ ≠ 0 ∧ d.y₁ ≠ 0 ∧ d.x₂ ≠ 0 ∧ d.y₂ ≠ 0) :
    ∃! option : Face × Bool, Directed option.1 (if option.2 then swap d else d) := by
  rcases d with ⟨x,u,y,v⟩
  change x*y+u*v=0 at ortho
  change x≠0 ∧ u≠0 ∧ y≠0 ∧ v≠0 at tilt
  have product : x*y= -(u*v) := by omega
  have signs : ((0<x ∧ y<0) ∨ (x<0 ∧ 0<y)) ↔ ((0<u ∧ 0<v) ∨ (u<0 ∧ v<0)) := by
    rw [←mul_neg_iff,←mul_pos_iff,product]
    omega
  rcases lt_or_gt_of_ne tilt.1 with hx|hx <;> rcases lt_or_gt_of_ne tilt.2.1 with hu|hu <;>
    rcases lt_or_gt_of_ne tilt.2.2.1 with hy|hy <;> rcases lt_or_gt_of_ne tilt.2.2.2 with hv|hv
  all_goals first | exfalso; omega | skip
  all_goals
    first
    | refine ⟨(.north,false),by simp [Directed]; omega,?_⟩
    | refine ⟨(.north,true),by simp [Directed,swap]; omega,?_⟩
    | refine ⟨(.south,false),by simp [Directed]; omega,?_⟩
    | refine ⟨(.south,true),by simp [Directed,swap]; omega,?_⟩
    | refine ⟨(.east,false),by simp [Directed]; omega,?_⟩
    | refine ⟨(.east,true),by simp [Directed,swap]; omega,?_⟩
    | refine ⟨(.west,false),by simp [Directed]; omega,?_⟩
    | refine ⟨(.west,true),by simp [Directed,swap]; omega,?_⟩
  all_goals
    rintro ⟨f,sw⟩ other
    cases f <;> cases sw <;> simp [Directed,swap] at other ⊢ <;>
      first | rfl | exfalso; omega

abbrev Point := ℤ × ℤ

def inInterval (n : ℕ) (z a b : ℤ) : Prop :=
  (0 ≤ z ∧ z ≤ n) ∧ (0 ≤ z+a ∧ z+a ≤ n) ∧ (0 ≤ z+b ∧ z+b ≤ n)

def fits (n h : ℕ) (d : Legs) (p : Point) : Prop :=
  inInterval n p.1 d.x₁ d.x₂ ∧ inInterval h p.2 d.y₁ d.y₂

def span (a b : ℤ) : ℕ := (max 0 (max a b)-min 0 (min a b)).toNat

def placements (n : ℕ) (a b : ℤ) :
    {z : ℤ // inInterval n z a b} ≃ Fin (n+1-span a b) where
  toFun z := ⟨(z.val+min 0 (min a b)).toNat,by
    have hz := z.property
    unfold inInterval at hz
    unfold span
    omega⟩
  invFun i := ⟨(i.val:ℤ)-min 0 (min a b),by
    have hi := i.isLt
    unfold span at hi
    unfold inInterval
    omega⟩
  left_inv := by
    intro z
    apply Subtype.ext
    have hz := z.property
    unfold inInterval at hz
    dsimp
    omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp
    omega

def placements₂ (n h : ℕ) (d : Legs) :
    {p : Point // fits n h d p} ≃ Fin (n+1-span d.x₁ d.x₂) × Fin (h+1-span d.y₁ d.y₂) where
  toFun p := (placements n _ _ ⟨p.1.1,p.2.1⟩,placements h _ _ ⟨p.1.2,p.2.2⟩)
  invFun ij := ⟨(((placements n _ _).symm ij.1).val,((placements h _ _).symm ij.2).val),
    ((placements n _ _).symm ij.1).property,((placements h _ _).symm ij.2).property⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,hx,hy⟩
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val ((placements n d.x₁ d.x₂).left_inv ⟨x,hx⟩))
      (congrArg Subtype.val ((placements h d.y₁ d.y₂).left_inv ⟨y,hy⟩))
  right_inv := by
    rintro ⟨x,y⟩
    exact Prod.ext ((placements n d.x₁ d.x₂).right_inv x) ((placements h d.y₁ d.y₂).right_inv y)

structure Factors where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Factors.valid (s : Factors) : Prop :=
  0<s.u ∧ 0<s.v ∧ 0<s.a ∧ 0<s.b ∧ s.a*s.b=s.u*s.v

def Factors.legs (s : Factors) : Face → Legs
  | .north => ⟨-(s.a:ℤ),s.u,s.b,s.v⟩
  | .south => ⟨-(s.a:ℤ),-(s.u:ℤ),s.b,-(s.v:ℤ)⟩
  | .east  => ⟨s.a,s.u,s.b,-(s.v:ℤ)⟩
  | .west  => ⟨-(s.a:ℤ),s.u,-(s.b:ℤ),-(s.v:ℤ)⟩

def Legs.factors (d : Legs) : Factors := ⟨d.y₁.natAbs,d.y₂.natAbs,d.x₁.natAbs,d.x₂.natAbs⟩

theorem valid_factors {d : Legs} {f : Face} (dir : Directed f d) (ortho : Orthogonal d) :
    d.factors.valid := by
  have prod : d.x₁*d.x₂ = -(d.y₁*d.y₂) := by unfold Orthogonal at ortho; omega
  have eq := congrArg Int.natAbs prod
  simp only [Int.natAbs_mul,Int.natAbs_neg] at eq
  refine ⟨?_,?_,?_,?_,eq⟩ <;> cases f <;> unfold Directed at dir <;> unfold Legs.factors <;> dsimp <;> omega

theorem recover_legs {d : Legs} {f : Face} (dir : Directed f d) : d.factors.legs f = d := by
  rcases d with ⟨x,u,y,v⟩
  cases f <;> simp only [Directed] at dir <;> simp only [Legs.factors,Factors.legs,Legs.mk.injEq] <;> omega

theorem recover_factors (s : Factors) (f : Face) : (s.legs f).factors = s := by
  cases s
  cases f <;> simp [Factors.legs,Legs.factors]

theorem legs_valid {s : Factors} (hs : s.valid) (f : Face) :
    Directed f (s.legs f) ∧ Orthogonal (s.legs f) := by
  rcases s with ⟨u,v,a,b⟩
  change 0<u ∧ 0<v ∧ 0<a ∧ 0<b ∧ a*b=u*v at hs
  obtain ⟨hu,hv,ha,hb,e⟩ := hs
  have eq : (a:ℤ)*b = (u:ℤ)*v := by exact_mod_cast e
  cases f <;> simp only [Directed,Orthogonal,Factors.legs] <;> constructor
  all_goals first | omega | linear_combination eq | linear_combination -eq

def Factors.width (s : Factors) (f : Face) : ℕ := if f.vertical then s.a+s.b else max s.a s.b
def Factors.height (s : Factors) (f : Face) : ℕ := if f.vertical then max s.u s.v else s.u+s.v

theorem spans (s : Factors) (f : Face) :
    span (s.legs f).x₁ (s.legs f).x₂ = s.width f ∧ span (s.legs f).y₁ (s.legs f).y₂ = s.height f := by
  cases f <;> simp only [Factors.legs,Factors.width,Factors.height,Face.vertical,span,Bool.false_eq_true,
    ite_true,ite_false] <;> omega

end GridTriangles

namespace GridTriangles
open Finset

/-- The vertical leg magnitudes and one positive horizontal factor. -/
abbrev Index (h : ℕ) :=
  (u : ↥(Icc 1 h)) × (v : ↥(Icc 1 h)) × ↥(u.val*v.val).divisors

def parameters {h : ℕ} (i : Index h) : Factors :=
  ⟨i.1.val,i.2.1.val,i.2.2.val,(i.1.val*i.2.1.val)/i.2.2.val⟩

theorem parameters_valid {h : ℕ} (i : Index h) : (parameters i).valid := by
  rcases i with ⟨⟨u,hu⟩,⟨v,hv⟩,⟨a,ha⟩⟩
  obtain ⟨du,_⟩ := mem_Icc.mp hu
  obtain ⟨dv,_⟩ := mem_Icc.mp hv
  have pos := Nat.pos_of_mem_divisors ha
  have dvd := Nat.dvd_of_mem_divisors ha
  have eq : a*(u*v/a) = u*v := Nat.mul_div_cancel' dvd
  change 0<u ∧ 0<v ∧ 0<a ∧ 0<u*v/a ∧ a*(u*v/a)=u*v
  refine ⟨du,dv,pos,?_,eq⟩
  exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos du dv) dvd) pos

def indexOf {h : ℕ} (s : Factors) (hs : s.valid) (hu : s.u ≤ h) (hv : s.v ≤ h) : Index h :=
  ⟨⟨s.u,mem_Icc.mpr ⟨hs.1,hu⟩⟩,⟨s.v,mem_Icc.mpr ⟨hs.2.1,hv⟩⟩,
   ⟨s.a,Nat.mem_divisors.mpr ⟨⟨s.b,hs.2.2.2.2.symm⟩,(Nat.mul_pos hs.1 hs.2.1).ne'⟩⟩⟩

theorem parameters_indexOf {h : ℕ} (s : Factors) (hs : s.valid) (hu : s.u ≤ h) (hv : s.v ≤ h) :
    parameters (indexOf s hs hu hv) = s := by
  obtain ⟨u,v,a,b⟩ := s
  have eq : u*v=a*b := hs.2.2.2.2.symm
  have ha : 0<a := hs.2.2.1
  simp [parameters,indexOf,eq,Nat.mul_div_cancel_left _ ha]

theorem index_ext {h : ℕ} {i j : Index h} (eq : parameters i = parameters j) : i=j := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨a,ha⟩⟩ := i
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩,⟨b,hb⟩⟩ := j
  change Factors.mk u v a _ = Factors.mk s t b _ at eq
  obtain ⟨rfl,rfl,rfl,_⟩ := Factors.mk.inj eq
  rfl

abbrev Admissible (h : ℕ) (f : Face) := {d : Legs // Directed f d ∧ Orthogonal d ∧
    d.y₁.natAbs ≤ h ∧ d.y₂.natAbs ≤ h}

def legIndex {h : ℕ} {f : Face} (d : Admissible h f) : Index h :=
  indexOf d.val.factors (valid_factors d.2.1 d.2.2.1) d.2.2.2.1 d.2.2.2.2

theorem legIndex_spec {h : ℕ} {f : Face} (d : Admissible h f) :
    parameters (legIndex d) = d.val.factors :=
  parameters_indexOf _ _ _ _

def fromIndex {h : ℕ} (f : Face) (i : Index h) : Admissible h f := by
  let s := parameters i
  have both := legs_valid (parameters_valid i) f
  refine ⟨s.legs f,both.1,both.2,?_,?_⟩
  · change (s.legs f).factors.u ≤ h
    rw [recover_factors]
    exact (mem_Icc.mp i.1.property).2
  · change (s.legs f).factors.v ≤ h
    rw [recover_factors]
    exact (mem_Icc.mp i.2.1.property).2

/-- From the signed legs at the right vertex to the two vertical magnitudes and
one divisor. The sign convention and perpendicularity recover all four legs. -/
def indexEquiv (h : ℕ) (f : Face) : Admissible h f ≃ Index h where
  toFun := legIndex
  invFun := fromIndex f
  left_inv d := by
    apply Subtype.ext
    change (parameters (legIndex d)).legs f = d.val
    exact (congrArg (fun s : Factors => s.legs f) (legIndex_spec d)).trans (recover_legs d.2.1)
  right_inv i := index_ext ((legIndex_spec (fromIndex f i)).trans (recover_factors (parameters i) f))

/-- A tilted triangle consists of actual signed, perpendicular legs at a grid vertex,
with all three vertices on the board. Vertical magnitude bounds follow from fitting. -/
abbrev TiltTriangle (n h : ℕ) (f : Face) :=
  (d : Admissible h f) × {p : Point // fits n h d.val p}

theorem vertical_bounds {n h : ℕ} {d : Legs} {p : Point} (fit : fits n h d p) :
    d.y₁.natAbs ≤ h ∧ d.y₂.natAbs ≤ h := by
  have bounds := fit.2
  unfold inInterval at bounds
  omega

abbrev Boxes (n h : ℕ) (f : Face) :=
  (i : Index h) × Fin (n+1-(parameters i).width f) × Fin (h+1-(parameters i).height f)

def boxesEquiv (n h : ℕ) (f : Face) : TiltTriangle n h f ≃ Boxes n h f := by
  apply Equiv.sigmaCongr (indexEquiv h f)
  intro d
  change {p : Point // fits n h d.val p} ≃
    Fin (n+1-(parameters (legIndex d)).width f) ×
    Fin (h+1-(parameters (legIndex d)).height f)
  rw [legIndex_spec]
  have dims := spans d.val.factors f
  rw [recover_legs d.property.1] at dims
  rw [←dims.1,←dims.2]
  exact placements₂ n h d.val

abbrev DistinctCoords (n : ℕ) := (i : Fin (n+1)) × {j : Fin (n+1) // j ≠ i}

/-- Axis-parallel legs have a specified other horizontal and vertical coordinate.
Every tilted unordered pair of legs has the unique order of unique_direction. -/
abbrev Triangle (n h : ℕ) :=
  (DistinctCoords n × DistinctCoords h) ⊕ ((f : Face) × TiltTriangle n h f)

noncomputable def count (n h : ℕ) := Nat.card (Triangle n h)

theorem coords_card (n : ℕ) : Fintype.card (DistinctCoords n) = (n+1)*n := by
  simp [DistinctCoords,Fintype.card_sigma,Fintype.card_subtype_compl]

def tiltedSum (n h : ℕ) (f : Face) : ℕ :=
  ∑ i : Index h, (n+1-(parameters i).width f)*(h+1-(parameters i).height f)

theorem count_shapes (n h : ℕ) : count n h = n*(n+1)*h*(h+1)+∑ f : Face, tiltedSum n h f := by
  let e := Equiv.sumCongr (Equiv.refl (DistinctCoords n × DistinctCoords h))
    (Equiv.sigmaCongrRight (boxesEquiv n h))
  have card := Nat.card_congr e
  change Nat.card (Triangle n h) = Nat.card ((DistinctCoords n × DistinctCoords h) ⊕
      ((f : Face) × Boxes n h f)) at card
  rw [count,card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,coords_card,coords_card]
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,tiltedSum,Boxes]
  ring

end GridTriangles

namespace GridTriangles
open Finset

theorem factor_sum_le (a b : ℕ) (ha : 0<a) (hb : 0<b) : a+b ≤ a*b+1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  nlinarith only [Nat.zero_le (i*j)]

theorem span_bound {h : ℕ} (i : Index h) (f : Face) : (parameters i).width f ≤ h^2+1 := by
  let s := parameters i
  have val := parameters_valid i
  change s.valid at val
  obtain ⟨_,_,ha,hb,eq⟩ := val
  have hu : s.u ≤ h := (mem_Icc.mp i.1.property).2
  have hv : s.v ≤ h := (mem_Icc.mp i.2.1.property).2
  have cap : s.a*s.b ≤ h^2 := eq ▸ (pow_two h ▸ Nat.mul_le_mul hu hv)
  have first := factor_sum_le _ _ ha hb
  change (if f.vertical then s.a+s.b else max s.a s.b) ≤ h^2+1
  split <;> omega

def rows (h : ℕ) (f : Face) (i : Index h) : ℕ := h+1-(parameters i).height f

def linearCoefficient (h : ℕ) : ℤ :=
  (h:ℤ)*(h+1)+∑ f : Face, ∑ i : Index h, (rows h f i:ℤ)

def constantCoefficient (h : ℕ) : ℤ :=
  ∑ f : Face, ∑ i : Index h, (1-((parameters i).width f:ℤ))*(rows h f i:ℤ)

def polynomial (n h : ℕ) : ℤ :=
  (h:ℤ)*(h+1)*(n:ℤ)^2+linearCoefficient h*n+constantCoefficient h

/-- Amount by which the polynomial continuation undercounts the triangles. -/
def defect (n h : ℕ) : ℕ :=
  ∑ f : Face, ∑ i : Index h, ((parameters i).width f-(n+1))*rows h f i

theorem polynomial_shapes (n h : ℕ) : polynomial n h =
    (n:ℤ)*(n+1)*h*(h+1) + ∑ f : Face, ∑ i : Index h,
      ((n:ℤ)+1-((parameters i).width f:ℤ))*(rows h f i:ℤ) := by
  unfold polynomial linearCoefficient constantCoefficient
  have split : ∀ f : Face, ∑ i : Index h, ((n:ℤ)+1-((parameters i).width f:ℤ))*(rows h f i:ℤ) =
      (∑ i : Index h, (rows h f i:ℤ))*n + ∑ i : Index h, (1-((parameters i).width f:ℤ))*(rows h f i:ℤ) := by
    intro f
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [split]
  rw [sum_add_distrib,←sum_mul]
  ring

theorem exact_defect (n h : ℕ) : (count n h : ℤ) = polynomial n h+defect n h := by
  rw [count_shapes,polynomial_shapes,defect]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_one,tiltedSum]
  rw [add_assoc,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro f _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let w := (parameters i).width f
  change ((n+1-w:ℕ):ℤ)*(rows h f i:ℤ) =
    ((n:ℤ)+1-(w:ℤ))*(rows h f i:ℤ)+((w-(n+1):ℕ):ℤ)*(rows h f i:ℤ)
  rw [←add_mul]
  congr 1
  omega

theorem zero_defect {n h : ℕ} (hn : h^2 ≤ n) : defect n h = 0 := by
  unfold defect
  apply sum_eq_zero
  intro f _
  apply sum_eq_zero
  intro i _
  have b := span_bound i f
  rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]

def widest (h : ℕ) (hh : 0<h) : Index h :=
  indexOf ⟨h,h,1,h^2⟩ (by
    change 0<h ∧ 0<h ∧ 0<1 ∧ 0<h^2 ∧ 1*h^2=h*h
    exact ⟨hh,hh,by decide,pow_pos hh _,by ring⟩) (by rfl) (by rfl)

theorem widest_parameters (h : ℕ) (hh : 0<h) : parameters (widest h hh) = ⟨h,h,1,h^2⟩ :=
  parameters_indexOf .. 

theorem defect_positive {n h : ℕ} (hn : n < h^2) : 0 < defect n h := by
  have hh : 0 < h := by by_contra! h0; rw [show h=0 by omega] at hn; simp at hn
  let i := widest h hh
  have p : parameters i = ⟨h,h,1,h^2⟩ := widest_parameters h hh
  have here : 0 < ((parameters i).width .north-(n+1))*rows h .north i := by
    simp [rows,p,Factors.width,Factors.height,Face.vertical]
    omega
  unfold defect
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨Face.north,mem_univ _,?_⟩
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,here⟩

/-- Hardin's empirical threshold is sharp for every height, even pointwise. -/
theorem stabilization_iff (n h : ℕ) : (count n h : ℤ) = polynomial n h ↔ h^2 ≤ n := by
  have eq := exact_defect n h
  constructor
  · intro same
    by_contra! early
    have := defect_positive early
    omega
  · intro late
    rw [zero_defect late] at eq
    simpa using eq

end GridTriangles

namespace GridTriangles
open Finset

def divisorNumber (m : ℕ) : ℤ := m.divisors.card
def divisorSum (m : ℕ) : ℤ := ∑ a ∈ m.divisors, (a:ℤ)
def largerFactorSum (m : ℕ) : ℤ := ∑ a ∈ m.divisors, ((max a (m/a) : ℕ):ℤ)
def upRows (h u v : ℕ) : ℤ := ((h+1-max u v : ℕ):ℤ)
def sideRows (h u v : ℕ) : ℤ := ((h+1-(u+v) : ℕ):ℤ)

private theorem sum_index (h : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    (∑ i : Index h, g i.1.val i.2.1.val i.2.2.val) =
    ∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h, ∑ a ∈ (u*v).divisors, g u v a := by
  simp only [Index,Fintype.sum_sigma,Finset.sum_coe_sort]
  let F (u v : ℕ) := ∑ a ∈ (u*v).divisors, g u v a
  change (∑ u : ↥(Icc 1 h), ∑ v : ↥(Icc 1 h), F u v) = ∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h, F u v
  have inner (u : ℕ) : (∑ v : ↥(Icc 1 h), F u v) = ∑ v ∈ Icc 1 h, F u v := sum_coe_sort _ _
  simp_rw [inner]
  exact sum_coe_sort (Icc 1 h) (fun u : ℕ => ∑ v ∈ Icc 1 h, F u v)

private theorem sum_faces (g : Face → ℤ) :
    ∑ f, g f = g .north+g .south+g .east+g .west := by
  change ∑ f ∈ ({Face.north,.south,.east,.west} : Finset Face), g f = _
  simp
  ring

private theorem sum_widths (m : ℕ) :
    (∑ a ∈ m.divisors, ((a:ℤ)+(m/a:ℕ))) = 2*divisorSum m := by
  rw [sum_add_distrib,Nat.sum_div_divisors (f:=fun x : ℕ => (x:ℤ))]
  simp only [divisorSum,two_mul]

private theorem constant_weight (m : ℕ) (w : ℤ) :
    (∑ a ∈ m.divisors, (1-((a:ℤ)+(m/a:ℕ)))*w) = (divisorNumber m-2*divisorSum m)*w := by
  rw [←sum_mul,sum_sub_distrib,sum_widths]
  simp [divisorNumber]

private theorem constant_side (m : ℕ) (w : ℤ) :
    (∑ a ∈ m.divisors, (1-((max a (m/a) : ℕ):ℤ))*w) = (divisorNumber m-largerFactorSum m)*w := by
  rw [←sum_mul,sum_sub_distrib]
  simp [divisorNumber,largerFactorSum]

/-- The linear coefficient needs only the divisor count of each vertical product. -/
theorem linear_moment (h : ℕ) : linearCoefficient h =
    (h:ℤ)*(h+1)+2*∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
      (upRows h u v+sideRows h u v)*divisorNumber (u*v) := by
  let U (u v a : ℕ) := upRows h u v
  let S (u v a : ℕ) := sideRows h u v
  have f (face : Face) : ∑ i : Index h, (rows h face i:ℤ) =
      if face.vertical then (∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h, upRows h u v * divisorNumber (u*v))
      else (∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h, sideRows h u v * divisorNumber (u*v)) := by
    by_cases vert : face.vertical=true
    · rw [if_pos vert,←show (∑ i : Index h, U i.1.val i.2.1.val i.2.2.val) =
          ∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h, upRows h u v*divisorNumber (u*v) by
        rw [sum_index]
        simp [U,divisorNumber,mul_comm]]
      apply sum_congr rfl
      intro i _
      simp [rows,Factors.height,vert,parameters,U,upRows]
    · rw [if_neg vert,←show (∑ i : Index h, S i.1.val i.2.1.val i.2.2.val) =
          ∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h, sideRows h u v*divisorNumber (u*v) by
        rw [sum_index]
        simp [S,divisorNumber,mul_comm]]
      apply sum_congr rfl
      intro i _
      simp [rows,Factors.height,vert,parameters,S,sideRows]
  unfold linearCoefficient
  simp_rw [f]
  rw [sum_faces]
  simp [Face.vertical,add_mul,sum_add_distrib]
  ring

/-- The constant coefficient also uses the sum of divisors and the sum of the
larger member of each ordered factor pair. -/
theorem constant_moment (h : ℕ) : constantCoefficient h =
    2*∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
       ((divisorNumber (u*v)-2*divisorSum (u*v))*upRows h u v+
        (divisorNumber (u*v)-largerFactorSum (u*v))*sideRows h u v) := by
  let U (u v a : ℕ) := (1-((a:ℤ)+(u*v/a:ℕ)))*upRows h u v
  let S (u v a : ℕ) := (1-((max a (u*v/a) : ℕ):ℤ))*sideRows h u v
  have f (face : Face) : ∑ i : Index h, (1-((parameters i).width face:ℤ))*(rows h face i:ℤ) =
      if face.vertical then (∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
        (divisorNumber (u*v)-2*divisorSum (u*v))*upRows h u v)
      else (∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
        (divisorNumber (u*v)-largerFactorSum (u*v))*sideRows h u v) := by
    by_cases vert : face.vertical=true
    · rw [if_pos vert,←show (∑ i : Index h, U i.1.val i.2.1.val i.2.2.val) =
          ∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
            (divisorNumber (u*v)-2*divisorSum (u*v))*upRows h u v by
        rw [sum_index]
        simp only [U,constant_weight]]
      apply sum_congr rfl
      intro i _
      simp [rows,Factors.height,Factors.width,vert,parameters,U,upRows]
    · rw [if_neg vert,←show (∑ i : Index h, S i.1.val i.2.1.val i.2.2.val) =
          ∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
            (divisorNumber (u*v)-largerFactorSum (u*v))*sideRows h u v by
        rw [sum_index]
        simp only [S,constant_side]]
      apply sum_congr rfl
      intro i _
      simp [rows,Factors.height,Factors.width,vert,parameters,S,sideRows]
  unfold constantCoefficient
  simp_rw [f]
  rw [sum_faces]
  simp [Face.vertical,sum_add_distrib]
  ring

end GridTriangles

namespace GridTriangles

def Proper (d : Legs) := (d.x₁≠0 ∨ d.y₁≠0) ∧ (d.x₂≠0 ∨ d.y₂≠0)

def AxisOrder (d : Legs) := d.y₁=0 ∧ d.x₁≠0 ∧ d.x₂=0 ∧ d.y₂≠0

inductive Family | axis | tilted (f : Face)
  deriving DecidableEq

def accepts : Family → Legs → Prop
  | .axis, d => AxisOrder d
  | .tilted f, d => Directed f d

/-- In a nondegenerate right triangle the other two vertices have acute angles.
Their dot products equal the squared lengths of the corresponding legs. -/
theorem right_vertex_unique (d : Legs) (proper : Proper d) (ortho : Orthogonal d) :
    0<(-d.x₁)*(d.x₂-d.x₁)+(-d.y₁)*(d.y₂-d.y₁) ∧
    0<(-d.x₂)*(d.x₁-d.x₂)+(-d.y₂)*(d.y₁-d.y₂) := by
  have pos (x y : ℤ) (ne : x≠0 ∨ y≠0) : 0<x^2+y^2 := by
    rcases ne with a|b
    · nlinarith only [sq_pos_of_ne_zero a,sq_nonneg y]
    · nlinarith only [sq_nonneg x,sq_pos_of_ne_zero b]
  have a := pos _ _ proper.1
  have b := pos _ _ proper.2
  unfold Orthogonal at ortho
  constructor <;> nlinarith only [ortho,a,b]

private theorem axis_or_tilt (d : Legs) (proper : Proper d) (ortho : Orthogonal d) :
    AxisOrder d ∨ AxisOrder (swap d) ∨ (d.x₁≠0 ∧ d.y₁≠0 ∧ d.x₂≠0 ∧ d.y₂≠0) := by
  obtain ⟨x,u,y,v⟩ := d
  change (x≠0 ∨ u≠0) ∧ (y≠0 ∨ v≠0) at proper
  change x*y+u*v=0 at ortho
  change (u=0 ∧ x≠0 ∧ y=0 ∧ v≠0) ∨ (v=0 ∧ y≠0 ∧ x=0 ∧ u≠0) ∨ (x≠0 ∧ u≠0 ∧ y≠0 ∧ v≠0)
  by_cases hx : x=0
  · have nz : u≠0 := by omega
    have hv : v=0 := (mul_eq_zero.mp (by simpa [hx] using ortho : u*v=0)).resolve_left nz
    exact Or.inr (Or.inl ⟨hv,by omega,hx,nz⟩)
  by_cases hu : u=0
  · have hy : y=0 := (mul_eq_zero.mp (by simpa [hu] using ortho : x*y=0)).resolve_left hx
    exact Or.inl ⟨hu,hx,hy,by omega⟩
  right; right
  refine ⟨hx,hu,?_,?_⟩
  · intro hy
    have hv : v=0 := (mul_eq_zero.mp (by simpa [hy] using ortho : u*v=0)).resolve_left hu
    omega
  · intro hv
    have hy : y=0 := (mul_eq_zero.mp (by simpa [hv] using ortho : x*y=0)).resolve_left hx
    omega

/-- The raw geometry of unordered nonzero perpendicular legs has exactly one
representative among the counted axis and four tilted families. -/
theorem triangle_order_unique (d : Legs) (proper : Proper d) (ortho : Orthogonal d) :
    ∃! option : Family × Bool, accepts option.1 (if option.2 then swap d else d) := by
  rcases axis_or_tilt d proper ortho with ordered|reverse|tilt
  · refine ⟨(.axis,false),ordered,?_⟩
    rintro ⟨fam,flip⟩ ok
    cases fam with
    | axis => cases flip <;> simp [accepts,AxisOrder,swap] at ok ordered ⊢; tauto
    | tilted f =>
      cases f <;> cases flip <;> simp [accepts,Directed,AxisOrder,swap] at ok ordered <;> omega
  · refine ⟨(.axis,true),reverse,?_⟩
    rintro ⟨fam,flip⟩ ok
    cases fam with
    | axis => cases flip <;> simp [accepts,AxisOrder,swap] at ok reverse ⊢; tauto
    | tilted f =>
      cases f <;> cases flip <;> simp [accepts,Directed,AxisOrder,swap] at ok reverse <;> omega
  · obtain ⟨⟨f,flip⟩,ok,unique⟩ := unique_direction d ortho tilt
    refine ⟨(.tilted f,flip),ok,?_⟩
    rintro ⟨fam,sw⟩ other
    cases fam with
    | axis => cases sw <;> simp [accepts,AxisOrder,swap] at other <;> omega
    | tilted g =>
      have eq : (g,sw)=(f,flip) := unique ⟨g,sw⟩ other
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl

end GridTriangles

namespace GridTriangles

/-- Three geometric vertices, represented by the right vertex and the two signed
displacements to the remaining vertices in the canonical order. -/
abbrev GeometricTriangle (n h : ℕ) := {t : Point × Legs //
  fits n h t.2 t.1 ∧ Orthogonal t.2 ∧ (AxisOrder t.2 ∨ ∃ f, Directed f t.2)}

private abbrev IntervalLeg (n : ℕ) := {p : ℤ × ℤ //
  (0≤p.1 ∧ p.1≤n) ∧ (0≤p.1+p.2 ∧ p.1+p.2≤n) ∧ p.2≠0}

private def value (n : ℕ) (x : ℤ) (b : 0≤x ∧ x≤n) : Fin (n+1) := ⟨x.toNat,by omega⟩

private theorem value_cast {n : ℕ} {x : ℤ} (b : 0≤x ∧ x≤n) : ((value n x b).val:ℤ)=x := by
  simp only [value]
  omega

private def axisInterval (n : ℕ) : DistinctCoords n ≃ IntervalLeg n where
  toFun := fun ⟨i,⟨j,ne⟩⟩ => by
    have ni : j.val≠i.val := fun eq => ne (Fin.ext eq)
    exact ⟨((i.val:ℤ),(j.val:ℤ)-i.val),⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega⟩
  invFun := fun ⟨⟨x,d⟩,bx,by',nz⟩ => by
    refine ⟨value n x bx,value n (x+d) by',?_⟩
    intro eq
    have e := congrArg (fun z : Fin (n+1) => (z.val:ℤ)) eq
    rw [value_cast,value_cast] at e
    omega
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨⟨y,hy⟩,nz⟩⟩
    simp [value]
  right_inv := by
    rintro ⟨⟨x,d⟩,bx,by',nz⟩
    apply Subtype.ext
    apply Prod.ext
    · simp only [value_cast]
    · simp only [value_cast]
      omega

private theorem face_unique {f g : Face} {d : Legs} (a : Directed f d) (b : Directed g d) : f=g := by
  cases f <;> cases g <;> simp only [Directed] at a b <;> first | rfl | exfalso; omega

private theorem face_not_axis {f : Face} {d : Legs} (a : Directed f d) : ¬AxisOrder d := by
  cases f <;> simp only [Directed,AxisOrder] at a ⊢ <;> omega

private def geometricMap {n h : ℕ} : Triangle n h → GeometricTriangle n h
  | .inl coords => by
    let i := axisInterval n coords.1
    let j := axisInterval h coords.2
    refine ⟨((i.val.1,j.val.1),⟨i.val.2,0,0,j.val.2⟩),?_,by simp [Orthogonal],
      Or.inl ⟨rfl,i.2.2.2,rfl,j.2.2.2⟩⟩
    exact ⟨⟨i.2.1,i.2.2.1,by simpa using i.2.1⟩,⟨j.2.1,by simpa using j.2.1,j.2.2.1⟩⟩
  | .inr ⟨f,d,p⟩ => ⟨(p.val,d.val),p.2,d.2.2.1,Or.inr ⟨f,d.2.1⟩⟩

private theorem geometric_axis {n h : ℕ} (x : IntervalLeg n) (y : IntervalLeg h) :
    (geometricMap (.inl ((axisInterval n).symm x,(axisInterval h).symm y))).val =
      ((x.val.1,y.val.1),⟨x.val.2,0,0,y.val.2⟩) := by
  simp [geometricMap]

/-- The count is the cardinality of actual triples of vertices in a grid. -/
theorem count_geometric (n h : ℕ) : count n h = Nat.card (GeometricTriangle n h) := by
  apply Nat.card_congr
  apply Equiv.ofBijective geometricMap
  constructor
  · rintro (⟨x,y⟩|⟨f,d,p⟩) (⟨a,b⟩|⟨g,e,q⟩) eq
    · obtain ⟨x,rfl⟩ := (axisInterval n).symm.surjective x
      obtain ⟨y,rfl⟩ := (axisInterval h).symm.surjective y
      obtain ⟨a,rfl⟩ := (axisInterval n).symm.surjective a
      obtain ⟨b,rfl⟩ := (axisInterval h).symm.surjective b
      have same := congrArg Subtype.val eq
      rw [geometric_axis,geometric_axis] at same
      obtain ⟨loc,legs⟩ := Prod.mk.inj same
      obtain ⟨xx,yy⟩ := Prod.mk.inj loc
      obtain ⟨aa,_,_,bb⟩ := Legs.mk.inj legs
      have ex : x=a := Subtype.ext (Prod.ext xx aa)
      have ey : y=b := Subtype.ext (Prod.ext yy bb)
      rw [ex,ey]
    · obtain ⟨x,rfl⟩ := (axisInterval n).symm.surjective x
      obtain ⟨y,rfl⟩ := (axisInterval h).symm.surjective y
      have same := congrArg Subtype.val eq
      rw [geometric_axis] at same
      have legs := congrArg Prod.snd same
      change (⟨x.val.2,0,0,y.val.2⟩ : Legs) = e.val at legs
      have ax : AxisOrder e.val := legs ▸ ⟨rfl,x.2.2.2,rfl,y.2.2.2⟩
      exact (face_not_axis e.2.1 ax).elim
    · obtain ⟨a,rfl⟩ := (axisInterval n).symm.surjective a
      obtain ⟨b,rfl⟩ := (axisInterval h).symm.surjective b
      have same := congrArg Subtype.val eq.symm
      rw [geometric_axis] at same
      have legs := congrArg Prod.snd same
      change (⟨a.val.2,0,0,b.val.2⟩ : Legs) = d.val at legs
      have ax : AxisOrder d.val := legs ▸ ⟨rfl,a.2.2.2,rfl,b.2.2.2⟩
      exact (face_not_axis d.2.1 ax).elim
    · obtain ⟨d,hd⟩ := d
      obtain ⟨e,he⟩ := e
      obtain ⟨p,hp⟩ := p
      obtain ⟨q,hq⟩ := q
      have same : (p,d)=(q,e) := congrArg Subtype.val eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      obtain rfl := face_unique hd.1 he.1
      rfl
  · rintro ⟨⟨⟨x,y⟩,d⟩,fit,ortho,axis|⟨f,dir⟩⟩
    · obtain ⟨a,u,c,b⟩ := d
      have hu : u=0 := axis.1
      have hc : c=0 := axis.2.2.1
      subst u
      subst c
      have na : a≠0 := axis.2.1
      have nb : b≠0 := axis.2.2.2
      obtain ⟨⟨bx,ba,_⟩,⟨by',_,bb⟩⟩ := fit
      let i : IntervalLeg n := ⟨(x,a),bx,ba,na⟩
      let j : IntervalLeg h := ⟨(y,b),by',bb,nb⟩
      exact ⟨.inl ((axisInterval n).symm i,(axisInterval h).symm j),Subtype.ext (geometric_axis i j)⟩
    · have b := vertical_bounds fit
      exact ⟨.inr ⟨f,⟨d,dir,ortho,b⟩,⟨(x,y),fit⟩⟩,rfl⟩

end GridTriangles

namespace GridTriangles
open Finset

def otherWidest (h : ℕ) (hh : 0<h) : Index h :=
  indexOf ⟨h,h,h^2,1⟩ (by
    change 0<h ∧ 0<h ∧ 0<h^2 ∧ 0<1 ∧ h^2*1=h*h
    exact ⟨hh,hh,pow_pos hh _,by decide,by ring⟩) (by rfl) (by rfl)

theorem otherWidest_parameters (h : ℕ) (hh : 0<h) : parameters (otherWidest h hh) = ⟨h,h,h^2,1⟩ :=
  parameters_indexOf ..

private theorem factor_eq {s t : Factors} (u : s.u=t.u) (v : s.v=t.v) (a : s.a=t.a) (b : s.b=t.b) :
    s=t := by cases s; cases t; simp_all

private theorem interior_factors (a b : ℕ) (ha : 2≤a) (hb : 2≤b) : 2*(a+b) ≤ a*b+4 := by
  obtain ⟨i,rfl⟩ : ∃ i, a=i+2 := ⟨a-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, b=j+2 := ⟨b-2,by omega⟩
  nlinarith only [Nat.zero_le (i*j)]

/-- Only the outermost two factorizations with both vertical legs of length h
can have a nonempty row placement and width above h(h−1)+1. -/
theorem extremal_shapes {h : ℕ} (hh : 3 ≤ h) (i : Index h) (f : Face)
    (nonempty : 0 < rows h f i) (wide : h*(h-1)+1 < (parameters i).width f) :
    f.vertical=true ∧ (i=widest h (by omega) ∨ i=otherWidest h (by omega)) := by
  let s := parameters i
  have valid : s.valid := parameters_valid i
  obtain ⟨hu,hv,ha,hb,prod⟩ := valid
  have bu : s.u≤h := (mem_Icc.mp i.1.property).2
  have bv : s.v≤h := (mem_Icc.mp i.2.1.property).2
  have sum := factor_sum_le _ _ ha hb
  change h*(h-1)+1 < (if f.vertical then s.a+s.b else max s.a s.b) at wide
  have high : h*(h-1)<s.u*s.v := by split at wide <;> omega
  have ev : s.v=h := by
    by_contra ne
    have := Nat.mul_le_mul bu (show s.v≤h-1 by omega)
    omega
  have eu : s.u=h := by
    by_contra ne
    have := Nat.mul_le_mul bv (show s.u≤h-1 by omega)
    rw [Nat.mul_comm s.v s.u] at this
    omega
  have face : f.vertical=true := by
    by_contra! no
    change 0 < h+1-(if f.vertical then max s.u s.v else s.u+s.v) at nonempty
    simp [no,eu,ev] at nonempty
    omega
  rw [if_pos face] at wide
  have product : s.a*s.b=h^2 := by rw [prod,eu,ev,pow_two]
  have small : s.a=1 ∨ s.b=1 := by
    by_contra! ne
    have bound := interior_factors _ _ (by omega : 2≤s.a) (by omega : 2≤s.b)
    have eh : h=h-1+1 := by omega
    have k : 2 ≤ h-1 := by omega
    have boundH : h^2+4 ≤ 2*(h*(h-1)+1) := by
      obtain ⟨j,rfl⟩ : ∃j, h=j+3 := ⟨h-3,by omega⟩
      rw [show j+3-1=j+2 by omega]
      nlinarith only [Nat.zero_le (j^2)]
    omega
  refine ⟨face,?_⟩
  rcases small with a | b
  · left
    apply index_ext
    rw [widest_parameters]
    have be : s.b=h^2 := by simpa [a] using product
    exact factor_eq eu ev a be
  · right
    apply index_ext
    rw [otherWidest_parameters]
    have ae : s.a=h^2 := by simpa [b] using product
    exact factor_eq eu ev ae b

theorem band_defect {n h : ℕ} (hh : 3≤h) (hn : h*(h-1)≤n) :
    defect n h = 4*(h^2-n) := by
  classical
  let i₁ := widest h (by omega)
  let i₂ := otherWidest h (by omega)
  have p₁ : parameters i₁ = ⟨h,h,1,h^2⟩ := widest_parameters h _
  have p₂ : parameters i₂ = ⟨h,h,h^2,1⟩ := otherWidest_parameters h _
  have ne : i₁≠i₂ := by
    intro eq
    rw [eq,p₂] at p₁
    have neq := congrArg Factors.a p₁
    change h^2=1 at neq
    nlinarith
  have terms (f : Face) (i : Index h) :
      ((parameters i).width f-(n+1))*rows h f i =
      if f.vertical then
        (if i=i₁ then h^2-n else 0)+(if i=i₂ then h^2-n else 0)
      else 0 := by
    by_cases vert : f.vertical=true
    · rw [if_pos vert]
      by_cases one : i=i₁
      · subst i
        simp [p₁,ne,Factors.width,Factors.height,rows,vert]
        omega
      by_cases two : i=i₂
      · subst i
        simp [p₂,ne.symm,Factors.width,Factors.height,rows,vert]
      simp only [if_neg one,if_neg two,add_zero]
      by_contra nonzero
      have pos : 0<rows h f i := Nat.pos_of_ne_zero (right_ne_zero_of_mul nonzero)
      have w : h*(h-1)+1 < (parameters i).width f := by
        have := left_ne_zero_of_mul nonzero
        omega
      exact ((extremal_shapes hh i f pos w).2.elim one two)
    · rw [if_neg vert]
      by_contra nonzero
      have pos : 0<rows h f i := Nat.pos_of_ne_zero (right_ne_zero_of_mul nonzero)
      have w : h*(h-1)+1 < (parameters i).width f := by
        have := left_ne_zero_of_mul nonzero
        omega
      exact vert (extremal_shapes hh i f pos w).1
  have faceSum (f : Face) : ∑ i : Index h, ((parameters i).width f-(n+1))*rows h f i =
      if f.vertical then 2*(h^2-n) else 0 := by
    simp_rw [terms]
    by_cases hv : f.vertical=true
    · simp [hv,sum_add_distrib,two_mul]
    · simp [hv]
  unfold defect
  simp_rw [faceSum]
  change ∑ f ∈ ({Face.north,.south,.east,.west} : Finset Face), _ = _
  simp [Face.vertical]
  omega

end GridTriangles

namespace GridTriangles
open Finset

def divisorCoefficients (h : ℕ) : ℤ × ℤ :=
  ((h:ℤ)*(h+1)+2*∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
     (upRows h u v+sideRows h u v)*divisorNumber (u*v),
   2*∑ u ∈ Icc 1 h, ∑ v ∈ Icc 1 h,
     ((divisorNumber (u*v)-2*divisorSum (u*v))*upRows h u v+
      (divisorNumber (u*v)-largerFactorSum (u*v))*sideRows h u v))

theorem coefficient_pair (h : ℕ) :
    (linearCoefficient h,constantCoefficient h) = divisorCoefficients h :=
  Prod.ext (linear_moment h) (constant_moment h)

theorem height_five (n : ℕ) (hn : 25≤n) : (count n 5 : ℤ) = 30*(n:ℤ)^2+468*n-2478 := by
  have numeric : divisorCoefficients 5 = (468,-2478) := by rfl
  have eq := (coefficient_pair 5).trans numeric
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [(stabilization_iff n 5).2 hn,polynomial,a,b]
  ring

end GridTriangles

namespace GridTriangles

private theorem column1 : divisorCoefficients 1 = (4,-2) := rfl
private theorem column2 : divisorCoefficients 2 = (26,-42) := rfl
private theorem column3 : divisorCoefficients 3 = (88,-240) := rfl
private theorem column4 : divisorCoefficients 4 = (228,-930) := rfl
private theorem column5 : divisorCoefficients 5 = (468,-2478) := rfl
private theorem column6 : divisorCoefficients 6 = (886,-6080) := rfl
private theorem column7 : divisorCoefficients 7 = (1480,-12216) := rfl
private theorem column8 : divisorCoefficients 8 = (2344,-23112) := rfl
private theorem column9 : divisorCoefficients 9 = (3516,-40434) := rfl
private theorem column10 : divisorCoefficients 10 = (5090,-67626) := rfl
private theorem column11 : divisorCoefficients 11 = (7016,-105016) := rfl
private theorem column12 : divisorCoefficients 12 = (9564,-162094) := rfl
private theorem column13 : divisorCoefficients 13 = (12572,-236518) := rfl
private theorem column14 : divisorCoefficients 14 = (16230,-337676) := rfl

/-- Hardin's fourteen published coefficient pairs, evaluated directly in the divisor formula. -/
theorem hardin_columns :
    (List.range 14).map (fun i => divisorCoefficients (i+1)) =
    [(4,-2),(26,-42),(88,-240),(228,-930),(468,-2478),(886,-6080),(1480,-12216),
     (2344,-23112),(3516,-40434),(5090,-67626),(7016,-105016),(9564,-162094),
     (12572,-236518),(16230,-337676)] := by
  change [divisorCoefficients 1, divisorCoefficients 2, divisorCoefficients 3,
     divisorCoefficients 4, divisorCoefficients 5, divisorCoefficients 6,
     divisorCoefficients 7, divisorCoefficients 8, divisorCoefficients 9,
     divisorCoefficients 10, divisorCoefficients 11, divisorCoefficients 12,
     divisorCoefficients 13, divisorCoefficients 14] = _
  simp only [column1, column2, column3, column4, column5, column6, column7,
    column8, column9, column10, column11, column12, column13, column14]

end GridTriangles
