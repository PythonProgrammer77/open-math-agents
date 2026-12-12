import OMAStatements.S_oeis_a282166

/-!
# The least sum of a positive word with distinct ordered adjacent pairs

For every length n ≥ 4, the proposed expression gives the minimum when the
threshold is compared with n−2. Directed edges below a price threshold are
paired. On an odd-length trail a two-color parity constraint raises the lower
bound, and a directed triangle attains it.

Max Alekseyev proposed the formula, and the corrected indexing was observed in
https://github.com/lefttosolve2/open-math-agents/issues/122402 . A related
threshold bound and the isolated case n=127 occur in RoaringRagnar's proof at
https://github.com/RoaringRagnar/open-math-agents/blob/58cdbf6581f086813662e01ebca93a8ded4274ba/proofs/oeis-a282166.lean .
-/

namespace TrailMin

/-- Noncrossing edges and endpoint colors of a word determine its length parity. -/
def sameSteps (c : ℕ → Bool) (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if c x = c y then 1 else 0) + sameSteps c y ys

theorem steps_mod_two (c : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    (sameSteps c x xs + (if c x = c (xs.getLastD x) then 0 else 1)) % 2 = xs.length % 2 := by
  induction xs generalizing x with
  | nil => simp [sameSteps]
  | cons y ys ih =>
    have h := ih y
    have hlast : (y :: ys).getLastD x = ys.getLastD y := by cases ys <;> rfl
    rw [hlast, sameSteps, List.length_cons]
    by_cases hxy : c x = c y
    · simp only [hxy, ↓reduceIte] at *
      split at h <;> simp_all <;> omega
    · cases hx : c x <;> cases hy : c y <;> cases hz : c (ys.getLastD y) <;> simp_all <;> omega

theorem odd_same_steps {x : ℕ} {xs : List ℕ} (c : ℕ → Bool)
    (hf : c x = c (xs.getLastD x)) (hodd : xs.length % 2 = 1) :
    sameSteps c x xs % 2 = 1 := by
  simpa [hf,hodd] using steps_mod_two c x xs

/-- An off-diagonal edge on the same side of half the threshold costs
at least 1 at an even threshold and at least 2 at an odd threshold. -/
theorem cost_separation {x y h : ℕ} (hne : x ≠ y)
    (hc : (2*x < h ↔ 2*y < h)) :
    (x+y + 1 + h%2 ≤ h) ∨ (h + 1 + h%2 ≤ x+y) := by
  omega

end TrailMin

namespace TrailMin
open Finset

/-- An odd number of off-diagonal directed edges cannot occur in reverse pairs. -/
theorem unpaired_of_odd (s : Finset (ℕ × ℕ))
    (hoff : ∀ p ∈ s, p.1 ≠ p.2) (hodd : s.card % 2 = 1) :
    ∃ p ∈ s, p.swap ∉ s := by
  by_contra! hc
  let lo := s.filter (fun p => p.1 < p.2)
  let hi := lo.image Prod.swap
  have hsplit : lo ∪ hi = s := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [Finset.mem_union, hi, Finset.mem_image, lo, Finset.mem_filter]
    constructor
    · rintro (⟨hs,_⟩|⟨p,⟨hs,_⟩,hp⟩)
      · exact hs
      · exact hp ▸ hc p hs
    · intro hs
      by_cases h : x < y
      · exact Or.inl ⟨hs,h⟩
      · have hne := hoff (x,y) hs
        exact Or.inr ⟨(y,x),⟨hc (x,y) hs,by dsimp at *; omega⟩,rfl⟩
  have hd : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h2 with ⟨q,hq,rfl⟩
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp hq).2
    exact (not_lt_of_ge a.le) b
  have hcard : hi.card = lo.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hh := Finset.card_union_of_disjoint hd
  rw [hsplit,hcard] at hh
  omega
end TrailMin

namespace TrailMin

abbrev Arc := ℕ × ℕ
def edges (x : ℕ) : List ℕ → List Arc
  | [] => []
  | y :: ys => (x,y) :: edges y ys

theorem last_cons (x y : ℕ) (ys : List ℕ) :
    (y::ys).getLastD x = ys.getLastD y := by cases ys <;> rfl

theorem last_append (x : ℕ) (xs ys : List ℕ) :
    (xs++ys).getLastD x = ys.getLastD (xs.getLastD x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih => simpa only [List.cons_append,last_cons] using ih a

theorem edges_append (x : ℕ) (xs ys : List ℕ) :
    edges x (xs++ys) = edges x xs ++ edges (xs.getLastD x) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons y xs ih => simp only [List.cons_append,edges,last_cons,ih]

theorem length_edges (x : ℕ) (xs : List ℕ) : (edges x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [edges,ih]

theorem weight_path (x : ℕ) (xs : List ℕ) :
    2*(x::xs).sum = x+xs.getLastD x+((edges x xs).map (fun p => p.1+p.2)).sum := by
  induction xs generalizing x with
  | nil => simp [edges]; omega
  | cons y ys ih =>
    have h := ih y
    simp only [List.sum_cons, edges, List.map_cons,last_cons] at *
    omega

theorem vertex_present {s t x : ℕ} {xs : List ℕ} (h : (s,t) ∈ edges x xs) :
    s ∈ x::xs ∧ t ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp [edges] at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with hh|hh
    · cases hh
      simp
    · obtain ⟨hs,ht⟩ := ih hh
      exact ⟨List.mem_cons_of_mem _ hs,List.mem_cons_of_mem _ ht⟩

theorem splice {v x : ℕ} (xs ys : List ℕ) (hv : v ∈ x::xs) (hy : ys.getLastD v = v) :
    ∃ zs, zs.getLastD x = xs.getLastD x ∧
      (edges x zs).Perm (edges v ys ++ edges x xs) := by
  induction xs generalizing x with
  | nil =>
    have he : v = x := by simpa using hv
    subst v
    exact ⟨ys,hy,by simp [edges]⟩
  | cons y xs ih =>
    rcases List.mem_cons.mp hv with hv|hv
    · subst v
      exact ⟨ys++(y::xs),by rw [last_append,hy],by rw [edges_append,hy]⟩
    · obtain ⟨zs,hl,he⟩ := ih hv
      refine ⟨y::zs,by simpa only [last_cons] using hl,?_⟩
      exact (he.cons (x,y)).trans List.perm_middle.symm

def Tour (v : ℕ) (es : List Arc) : Prop :=
  ∃ xs : List ℕ, xs.getLastD v = v ∧ (edges v xs).Perm es

theorem join_tours {v x : ℕ} {a b : List Arc} (ha : Tour x a) (hb : Tour v b)
    (h : v=x ∨ ∃ w, (v,w) ∈ a ∨ (w,v) ∈ a) : Tour x (b++a) := by
  obtain ⟨xs,hx,h1⟩ := ha
  obtain ⟨ys,hy,h2⟩ := hb
  have hv : v ∈ x::xs := by
    rcases h with rfl|⟨w,h|h⟩
    · exact List.mem_cons_self
    · exact (vertex_present (h1.mem_iff.mpr h)).1
    · exact (vertex_present (h1.mem_iff.mpr h)).2
  obtain ⟨zs,hl,he⟩ := splice xs ys hv hy
  exact ⟨zs,hl.trans hx,he.trans (h2.append h1)⟩

theorem pair_tour (x y : ℕ) : Tour x [(x,y),(y,x)] := ⟨[y,x],rfl,.refl _⟩
theorem triangle_tour (x y z : ℕ) : Tour x [(x,y),(y,z),(z,x)] := ⟨[y,z,x],rfl,.refl _⟩
end TrailMin

namespace TrailMin
open Finset
namespace Price
abbrev P := ℕ × ℕ
def cost (p : P) := p.1+p.2
def good (p : P) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2
instance (p : P) : Decidable (good p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def cheap (h : ℕ) : Finset P :=
  ((range h) ×ˢ (range h)).filter (fun p => good p ∧ cost p < h)
theorem mem_cheap {p : P} {h : ℕ} : p ∈ cheap h ↔ good p ∧ cost p < h := by
  simp only [cheap, mem_filter, mem_product, mem_range]
  constructor
  · exact And.right
  · rintro ⟨hg,hlt⟩
    have hc := hlt
    unfold cost at hc
    exact ⟨⟨by omega,by omega⟩,hg,hlt⟩

def capacity (h : ℕ) := ∑ p ∈ cheap h, (h-cost p)
def penalty (h : ℕ) (s : Finset P) (p : P) :=
  if p ∈ s then cost p-h else h-cost p
def slack (h : ℕ) (s : Finset P) := ∑ p ∈ s ∪ cheap h, penalty h s p

theorem restrict_sum {α : Type*} [DecidableEq α] {s u : Finset α} (hs : s ⊆ u)
    (f : α → ℕ) : (∑ p ∈ u, if p ∈ s then f p else 0) = ∑ p ∈ s, f p := by
  rw [← Finset.sum_filter]
  have hh : u.filter (fun p => p ∈ s) = s := by
    ext p
    exact (Finset.mem_filter.trans ⟨And.right,fun hp => ⟨hs hp,hp⟩⟩)
  rw [hh]

theorem identity (h : ℕ) (s : Finset P) (hv : ∀ p ∈ s, good p) :
    h*s.card + slack h s = (∑ p ∈ s, cost p) + capacity h := by
  let u := s ∪ cheap h
  have hs : s ⊆ u := Finset.subset_union_left
  have hc : cheap h ⊆ u := Finset.subset_union_right
  have eqn : ∀ p ∈ u,
      ((if p ∈ s then h else 0) + penalty h s p) =
       ((if p ∈ s then cost p else 0) + (if p ∈ cheap h then h-cost p else 0)) := by
    intro p hu
    by_cases he : p ∈ s
    · by_cases hl : p ∈ cheap h
      · simp only [penalty,he,hl,if_true]; omega
      · have hb : h ≤ cost p := by
          by_contra! hlt
          exact hl (mem_cheap.mpr ⟨hv _ he,hlt⟩)
        simp only [penalty,he,hl,if_true,if_false]; omega
    · have hl := (Finset.mem_union.mp hu).resolve_left he
      simp [penalty,he,hl]
  have hh := Finset.sum_congr (s₁ := u) (s₂ := u) rfl eqn
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    restrict_sum hs (fun _ => h),restrict_sum hs cost,restrict_sum hc (fun p => h-cost p)] at hh
  simpa only [slack,capacity,u,Finset.sum_const,smul_eq_mul,Nat.mul_comm s.card h] using hh

theorem unpaired_penalty (h : ℕ) (s : Finset P) {p : P} (hp : p ∈ s)
    (hg : good p) (ha : p.swap ∉ s) (gap : ℕ)
    (hd : cost p+gap ≤ h ∨ h+gap ≤ cost p) : gap ≤ slack h s := by
  let u := s ∪ cheap h
  have one (e : P) (he : e ∈ u) : penalty h s e ≤ slack h s :=
    Finset.single_le_sum (fun q _ => Nat.zero_le (penalty h s q)) he
  by_cases hz : gap=0
  · omega
  rcases hd with hd|hd
  · have hg' : good p.swap := ⟨hg.2.1,hg.1,Ne.symm hg.2.2⟩
    have hv : cost p.swap = cost p := Nat.add_comm _ _
    have hc : p.swap ∈ cheap h := mem_cheap.mpr ⟨hg',by omega⟩
    have HH := one p.swap (Finset.mem_union_right _ hc)
    simp only [penalty,ha,if_false,hv] at HH
    omega
  · have HH := one p (Finset.mem_union_left _ hp)
    simp only [penalty,hp,if_true] at HH
    omega
end Price
end TrailMin

namespace TrailMin
open OMA.S_oeis_a282166
def capQ (h : ℕ) : ℚ :=
  let r : ℚ := (h/2 : ℕ)
  r*(r-1)*(4*r-5+6*(h%2 : ℕ))/3

def dual (n h : ℕ) : ℚ :=
  ((h : ℚ)*((n:ℚ)-1) - capQ h +
   (if n%2=0 then 4+((h%2 : ℕ) : ℚ) else 2))/2

theorem prediction_dual (n m : ℕ) : prediction n m = dual n (m+4) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, m = 2*j+0 ∨ m = 2*j+1 := ⟨m/2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 2*k+0 ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  rcases hj with hm|hm <;> rcases hk with hn|hn <;> subst m <;> subst n
  · have hm : (2*j+0)%2 = 0 := by omega
    have hn : (2*k+0)%2 = 0 := by omega
    have hq : ((2*j+0)+4)/2 = j+2 := by omega
    have hr : ((2*j+0)+4)%2 = 0 := by omega
    have hp : (-1:ℚ)^(2*k+0) = (-1:ℚ)^0 := by rw [pow_add,pow_mul]; norm_num
    simp only [prediction, dual, capQ, hm, hn, hq, hr, hp]
    norm_num <;> push_cast <;> ring
  · have hm : (2*j+0)%2 = 0 := by omega
    have hn : (2*k+1)%2 = 1 := by omega
    have hq : ((2*j+0)+4)/2 = j+2 := by omega
    have hr : ((2*j+0)+4)%2 = 0 := by omega
    have hp : (-1:ℚ)^(2*k+1) = (-1:ℚ)^1 := by rw [pow_add,pow_mul]; norm_num
    simp only [prediction, dual, capQ, hm, hn, hq, hr, hp]
    norm_num <;> push_cast <;> ring
  · have hm : (2*j+1)%2 = 1 := by omega
    have hn : (2*k+0)%2 = 0 := by omega
    have hq : ((2*j+1)+4)/2 = j+2 := by omega
    have hr : ((2*j+1)+4)%2 = 1 := by omega
    have hp : (-1:ℚ)^(2*k+0) = (-1:ℚ)^0 := by rw [pow_add,pow_mul]; norm_num
    simp only [prediction, dual, capQ, hm, hn, hq, hr, hp]
    norm_num <;> push_cast <;> ring
  · have hm : (2*j+1)%2 = 1 := by omega
    have hn : (2*k+1)%2 = 1 := by omega
    have hq : ((2*j+1)+4)/2 = j+2 := by omega
    have hr : ((2*j+1)+4)%2 = 1 := by omega
    have hp : (-1:ℚ)^(2*k+1) = (-1:ℚ)^1 := by rw [pow_add,pow_mul]; norm_num
    simp only [prediction, dual, capQ, hm, hn, hq, hr, hp]
    norm_num <;> push_cast <;> ring
end TrailMin

namespace TrailMin
open Finset Price

def line (h : ℕ) : Finset Price.P :=
  (range ((h-1)/2)).image (fun i => (i+1,h-(i+1)))

theorem mem_line {p : Price.P} {h : ℕ} :
    p ∈ line h ↔ 0 < p.1 ∧ p.1 < p.2 ∧ Price.cost p = h := by
  rcases p with ⟨x,y⟩
  simp only [line,Finset.mem_image,Finset.mem_range,Prod.mk.injEq,Price.cost]
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    omega
  · rintro ⟨hx,hy,he⟩
    exact ⟨x-1,by omega,by omega,by omega⟩

theorem line_card (h : ℕ) : (line h).card = (h-1)/2 := by
  rw [line,Finset.card_image_of_injective,Finset.card_range]
  intro i j h
  have := congrArg Prod.fst h
  simpa using this

def layer (h : ℕ) := line h ∪ (line h).image Prod.swap

theorem mem_layer {p : Price.P} {h : ℕ} :
    p ∈ layer h ↔ Price.good p ∧ Price.cost p = h := by
  rcases p with ⟨x,y⟩
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with lo|hi
    · have hh := mem_line.mp lo
      unfold Price.good Price.cost at *
      dsimp only at *
      omega
    · obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_image.mp hi
      have hh := mem_line.mp hab
      have ha := congrArg Prod.fst e
      have hb := congrArg Prod.snd e
      unfold Price.good Price.cost at *
      dsimp only [Prod.swap] at *
      omega
  · rintro ⟨⟨hx,hy,hn⟩,hc⟩
    by_cases hh : x<y
    · exact Finset.mem_union_left _ (mem_line.mpr ⟨hx,hh,hc⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(y,x),mem_line.mpr ⟨hy,?_,?_⟩,rfl⟩
      · dsimp only at *; omega
      · unfold Price.cost at *; dsimp only at *; omega

theorem layer_card (h : ℕ) : (layer h).card = 2*((h-1)/2) := by
  have hd : Disjoint (line h) ((line h).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hh
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    exact (not_lt_of_ge (mem_line.mp hp).2.1.le) (mem_line.mp hq).2.1
  rw [layer,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ Prod.swap_injective,line_card]
  omega

theorem cheap_succ (h : ℕ) : cheap (h+1) = cheap h ∪ layer h := by
  ext p
  rw [Finset.mem_union,mem_cheap,mem_cheap,mem_layer]
  constructor
  · rintro ⟨hg,hb⟩
    by_cases he : Price.cost p=h
    · exact Or.inr ⟨hg,he⟩
    · exact Or.inl ⟨hg,by omega⟩
  · rintro (⟨hg,hl⟩|⟨hg,hl⟩) <;> exact ⟨hg,by omega⟩

theorem card_succ (h : ℕ) : (cheap (h+1)).card = (cheap h).card+2*((h-1)/2) := by
  have hd : Disjoint (cheap h) (layer h) := by
    rw [Finset.disjoint_left]
    intro p hp hl
    have hh := (mem_cheap.mp hp).2
    exact (Nat.ne_of_lt hh) (mem_layer.mp hl).2
  rw [cheap_succ,Finset.card_union_of_disjoint hd,layer_card]

theorem capacity_succ (h : ℕ) : capacity (h+1) = capacity h + (cheap (h+1)).card := by
  have hsub : cheap h ⊆ cheap (h+1) := by rw [cheap_succ]; exact Finset.subset_union_left
  have hal : (∑ p ∈ cheap h,(h-Price.cost p)) = ∑ p ∈ cheap (h+1),(h-Price.cost p) := by
    apply Finset.sum_subset hsub
    intro p hp hn
    have hw := (mem_cheap.mp hp).1
    by_contra! hne
    have htt : Price.cost p < h := by omega
    exact hn (mem_cheap.mpr ⟨hw,htt⟩)
  have he (p : Price.P) (hp : p ∈ cheap (h+1)) :
      h+1-Price.cost p = (h-Price.cost p)+1 := by
    have := (mem_cheap.mp hp).2
    omega
  unfold capacity
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←hal]
  simp

end TrailMin

namespace TrailMin
open Finset Price OMA.S_oeis_a282166

theorem cheap_even (h : ℕ) : (cheap h).card%2=0 := by
  induction h with
  | zero => decide +kernel
  | succ h ih => rw [card_succ]; omega

theorem cap_even (h : ℕ) : capacity h % 2 = 0 := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    rw [capacity_succ]
    have := cheap_even (h+1)
    omega

theorem counts_pair (j : ℕ) :
    (cheap (2*j+2)).card=2*j*j ∧
    (cheap (2*j+3)).card=2*j*(j+1) ∧
    3*capacity (2*j+2)+(j+1)*j = 4*(j+1)*j*j ∧
    3*capacity (2*j+3)=(j+1)*j*(4*j+5) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    obtain ⟨_,a,b,c⟩ := ih
    have d := card_succ (2*j+3)
    have e := card_succ (2*j+4)
    have f := capacity_succ (2*j+3)
    have g := capacity_succ (2*j+4)
    rw [show 2*j+3+1=2*j+4 by omega,show (2*j+3-1)/2=j+1 by omega] at d
    rw [show 2*j+4+1=2*j+5 by omega,show (2*j+4-1)/2=j+1 by omega] at e
    rw [show 2*j+3+1=2*j+4 by omega] at f
    rw [show 2*j+4+1=2*j+5 by omega] at g
    rw [show 2*(j+1)+2=2*j+4 by omega,show 2*(j+1)+3=2*j+5 by omega]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [a,c,d,e,f,g]

theorem threshold_card (m : ℕ) :
    threshold m = ((cheap (m+4)).card : ℚ)-1-((m%2 : ℕ):ℚ) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, m=2*j+0 ∨ m=2*j+1 := ⟨m/2,by omega⟩
  rcases hj with rfl|rfl
  · have ha := (counts_pair (j+1)).1
    rw [show 2*j+0+4=2*(j+1)+2 by omega,ha,show (2*j+0)%2=0 by omega]
    norm_num [threshold,pow_add,pow_mul] <;> ring
  · have ha := (counts_pair (j+1)).2.1
    rw [show 2*j+1+4=2*(j+1)+3 by omega,ha,show (2*j+1)%2=1 by omega]
    norm_num [threshold,pow_add,pow_mul] <;> ring

theorem cap_value (m : ℕ) : (capacity (m+4) : ℚ) = capQ (m+4) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, m=2*j+0 ∨ m=2*j+1 := ⟨m/2,by omega⟩
  rcases hj with rfl|rfl
  · have hh := (counts_pair (j+1)).2.2.1
    rw [show 2*(j+1)+2=2*j+0+4 by omega] at hh
    have hc : (3:ℚ)*capacity (2*j+0+4)+((j:ℚ)+1+1)*(j+1)=4*(j+1+1:ℚ)*(j+1)*(j+1) := by exact_mod_cast hh
    simp only [capQ,show (2*j+0+4)/2=j+2 by omega,show (2*j+0+4)%2=0 by omega]
    push_cast
    linarith only [hc]
  · have hh := (counts_pair (j+1)).2.2.2
    rw [show 2*(j+1)+3=2*j+1+4 by omega] at hh
    have hc : (3:ℚ)*capacity (2*j+1+4)=((j:ℚ)+1+1)*(j+1)*(4*(j+1)+5) := by exact_mod_cast hh
    simp only [capQ,show (2*j+1+4)/2=j+2 by omega,show (2*j+1+4)%2=1 by omega]
    push_cast
    linarith only [hc]

end TrailMin

namespace TrailMin
open OMA.S_oeis_a282166 Finset
theorem edges_pairs (x : ℕ) (xs : List ℕ) : edges x xs = pairs (x::xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact congrArg (List.cons (x,y)) (ih y)

theorem same_count (c : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    (edges x xs).countP (fun p => decide (c p.1 = c p.2)) = sameSteps c x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : c x = c y <;> simp [edges,sameSteps,List.countP_cons,ih,h,Nat.add_comm]

theorem last_present (x : ℕ) (xs : List ℕ) : xs.getLastD x ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => rw [last_cons]; exact List.mem_cons_of_mem _ (ih y)

def bonus (n h : ℕ) := if n%2 = 1 then 2 else 4+h%2

theorem raw_lower (h x : ℕ) (xs : List ℕ) (hv : valid (x::xs)) (hh : 4 ≤ h)
    (hcap : Price.capacity h % 2 = 0) :
    h*xs.length + bonus (xs.length+1) h ≤ 2*(x::xs).sum + Price.capacity h := by
  let s := (edges x xs).toFinset
  let z := xs.getLastD x
  let c := fun v : ℕ => decide (2*v<h)
  have hx : 0<x := hv.1 _ List.mem_cons_self
  have hz : 0<z := hv.1 _ (last_present x xs)
  have hnd : (edges x xs).Nodup := by simpa only [edges_pairs] using hv.2.2
  have hg (p : Arc) (hp : p ∈ s) : Price.good p := by
    have he : p ∈ edges x xs := List.mem_toFinset.mp hp
    have he' : (p.1,p.2) ∈ edges x xs := he
    have vc := vertex_present he'
    exact ⟨hv.1 _ vc.1,hv.1 _ vc.2,hv.2.1 _ (edges_pairs x xs ▸ he)⟩
  have hnum : s.card = xs.length := (List.toFinset_card_of_nodup hnd).trans (length_edges x xs)
  have hval := Price.identity h s hg
  rw [hnum, List.sum_toFinset _ hnd] at hval
  change h*xs.length+Price.slack h s=((edges x xs).map Price.cost).sum+Price.capacity h at hval
  have hp := weight_path x xs
  change 2*(x::xs).sum = x+z+((edges x xs).map Price.cost).sum at hp
  let D := Price.slack h s
  have eq : 2*(x::xs).sum+Price.capacity h = h*xs.length+(x+z+D) := by dsimp only [D]; omega
  rw [eq,Nat.add_le_add_iff_left]
  by_cases he : xs.length%2=0
  · have hl : (xs.length+1)%2=1 := by omega
    simp only [bonus,hl,if_true]
    omega
  · have ho : xs.length%2=1 := by omega
    have hl : (xs.length+1)%2≠1 := by omega
    simp only [bonus, hl, if_false]
    have parity : (h*xs.length+(x+z+D))%2=0 := by
      rw [←eq,Nat.add_mod,hcap]; simp
    rw [Nat.add_mod,Nat.mul_mod,ho] at parity
    by_cases hs : c x = c z
    · let f := s.filter (fun p => c p.1 = c p.2)
      have hf : f.card%2 = 1 := by
        have hc : f.card = sameSteps c x xs := hnd.card_eq_countP.trans (same_count c x xs)
        rw [hc]
        exact odd_same_steps c hs ho
      have hfg (p : Arc) (hp : p ∈ f) : p.1 ≠ p.2 := (hg _ (mem_filter.mp hp).1).2.2
      obtain ⟨p,pf,pnf⟩ := unpaired_of_odd f hfg hf
      have ps := (mem_filter.mp pf).1
      have cc := (mem_filter.mp pf).2
      have pn : p.swap ∉ s := fun a => pnf (mem_filter.mpr ⟨a,cc.symm⟩)
      have col : (2*p.1<h ↔ 2*p.2<h) := by simpa only [c,decide_eq_decide] using cc
      have sep := cost_separation (hg _ ps).2.2 col
      have strength : 1+h%2 ≤ D := Price.unpaired_penalty h s ps (hg _ ps) pn _ (by simpa only [Price.cost,Nat.add_assoc] using sep)
      omega
    · by_cases a : 2*x<h <;> by_cases b : 2*z<h <;> simp [c,a,b] at hs <;> omega
end TrailMin

namespace TrailMin
open Finset
noncomputable def Realized (r : ℕ) (E : Finset Arc) := Tour r E.toList
def Present (r : ℕ) (E : Finset Arc) (v : ℕ) : Prop :=
  v=r ∨ ∃ w, (v,w) ∈ E ∨ (w,v) ∈ E

theorem present_mono {r v : ℕ} {e f : Finset Arc} (h : e ⊆ f)
    (hv : Present r e v) : Present r f v := by
  rcases hv with hv|⟨w,hw|hw⟩
  · exact Or.inl hv
  · exact Or.inr ⟨w,Or.inl (h hw)⟩
  · exact Or.inr ⟨w,Or.inr (h hw)⟩

theorem tour_perm {r : ℕ} {a b : List Arc} (ha : Tour r a) (hh : a.Perm b) : Tour r b := by
  obtain ⟨xs,hx,he⟩ := ha
  exact ⟨xs,hx,he.trans hh⟩

theorem realized_join {r v : ℕ} {e f : Finset Arc} (ha : Realized r e)
    (hb : Realized v f) (hd : Disjoint e f) (hv : Present r e v) : Realized r (e ∪ f) := by
  have hj := join_tours ha hb (by simpa only [Present,Finset.mem_toList] using hv)
  apply tour_perm hj
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro p
    simp only [List.mem_append,Finset.mem_toList,Finset.mem_union]
    exact or_comm
  · apply (Finset.nodup_toList f).append (Finset.nodup_toList e)
    intro p hf he
    exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp he) (Finset.mem_toList.mp hf)

def duo (p : Arc) : Finset Arc := {p,p.swap}
def bid (s : Finset Arc) : Finset Arc := s ∪ s.image Prod.swap

theorem mem_bid {s : Finset Arc} {p : Arc} : p ∈ bid s ↔ p∈s ∨ p.swap∈s := by
  simp only [bid,Finset.mem_union,Finset.mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · intro h
    exact ⟨p.swap,h,Prod.swap_swap p⟩

theorem real_duo (p : Arc) (hn : p.1 ≠ p.2) : Realized p.1 (duo p) := by
  rcases p with ⟨x,y⟩
  have hp : (x,y) ≠ (y,x) := fun e => hn (congrArg Prod.fst e)
  apply tour_perm (pair_tour x y)
  apply (List.perm_ext_iff_of_nodup (by simp [hp]) (Finset.nodup_toList _)).mpr
  intro q
  simp [duo,Prod.swap]

theorem real_empty (r : ℕ) : Realized r ∅ := by
  exact ⟨[],rfl,by simp [edges]⟩

theorem add_pairs (r : ℕ) (base s : Finset Arc) (hbase : Realized r base)
    (hlt : ∀ p∈s,p.1<p.2) (hdis : Disjoint base (bid s))
    (hh : ∀ p∈s,Present r base p.1) : Realized r (base ∪ bid s) := by
  induction s using Finset.induction_on with
  | empty => simpa [bid] using hbase
  | @insert p s hn ih =>
    have hs : bid s ⊆ bid (insert p s) := by
      intro q hq
      exact mem_bid.mpr ((mem_bid.mp hq).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem))
    have lo (q) (hq : q ∈ s) := hlt q (Finset.mem_insert_of_mem hq)
    have hlp := hlt p (Finset.mem_insert_self _ _)
    have res := ih lo (hdis.mono_right hs) (fun q hq => hh q (Finset.mem_insert_of_mem hq))
    have hsum : (base ∪ bid s) ∪ duo p = base ∪ bid (insert p s) := by
      ext q
      simp only [Finset.mem_union,mem_bid,duo,Finset.mem_insert,Finset.mem_singleton]
      have he : q=p.swap ↔ q.swap=p := by constructor <;> rintro e <;> simpa using congrArg Prod.swap e
      tauto
    rw [←hsum]
    apply realized_join res (real_duo p hlp.ne) _ (present_mono Finset.subset_union_left (hh p (Finset.mem_insert_self _ _)))
    rw [Finset.disjoint_left]
    intro q hq hd
    have hqb : q ∈ bid (insert p s) := by
      rcases Finset.mem_insert.mp hd with h|h
      · exact mem_bid.mpr (Or.inl (h ▸ Finset.mem_insert_self _ _))
      · have e : q=p.swap := Finset.mem_singleton.mp h
        simp [mem_bid,e]
    rcases Finset.mem_union.mp hq with hb|hb
    · exact Finset.disjoint_left.mp hdis hb hqb
    · rcases Finset.mem_insert.mp hd with e|e
      · subst q
        rcases mem_bid.mp hb with m|m
        · exact hn m
        · have hl := lo _ m; exact (not_lt_of_ge hlp.le) hl
      · have eq := Finset.mem_singleton.mp e
        subst q
        rcases mem_bid.mp hb with m|m
        · have hl := lo _ m; exact (not_lt_of_ge hlp.le) hl
        · exact hn (by simpa using m)

end TrailMin

namespace TrailMin
open Finset Price

def small (h : ℕ) := (cheap h).filter (fun p => p.1<p.2)

theorem mem_small {p : Arc} {h : ℕ} : p∈small h ↔ 0<p.1 ∧ p.1<p.2 ∧ cost p<h := by
  rw [small,mem_filter,mem_cheap]
  constructor
  · rintro ⟨⟨g,hc⟩,hl⟩; exact ⟨g.1,hl,hc⟩
  · rintro ⟨hx,hl,hc⟩; exact ⟨⟨⟨hx,lt_trans hx hl,hl.ne⟩,hc⟩,hl⟩

theorem cheap_bid (h : ℕ) : cheap h = bid (small h) := by
  ext p
  simp only [mem_bid,mem_cheap,mem_small]
  have hw : cost p.swap = cost p := Nat.add_comm _ _
  rw [hw]
  change (0<p.1 ∧ 0<p.2 ∧ p.1≠p.2) ∧ cost p<h ↔
    (0<p.1 ∧ p.1<p.2 ∧ cost p<h) ∨ (0<p.2 ∧ p.2<p.1 ∧ cost p<h)
  omega

theorem bid_disjoint (s : Finset Arc) (hs : ∀p∈s,p.1<p.2) :
    Disjoint s (s.image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro p hp hin
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hin
  exact (not_lt_of_ge (hs _ hp).le) (hs _ hq)

theorem bid_card (s : Finset Arc) (hs : ∀p∈s,p.1<p.2) : (bid s).card = 2*s.card := by
  rw [bid,Finset.card_union_of_disjoint (bid_disjoint s hs),Finset.card_image_of_injective _ Prod.swap_injective]
  omega

theorem base_price (h : ℕ) : (∑p∈cheap h,cost p)+capacity h=h*(cheap h).card := by
  have hg p (hp : p∈cheap h) := (mem_cheap.mp hp).1
  have hh := Price.identity h (cheap h) hg
  have zero : slack h (cheap h)=0 := by
    simp only [slack,union_self]
    apply Finset.sum_eq_zero
    intro p hp
    simp only [penalty,hp,if_true]
    exact Nat.sub_eq_zero_of_le (mem_cheap.mp hp).2.le
  simpa only [zero,Nat.add_zero] using hh.symm

def edited (h : ℕ) (miss add s : Finset Arc) := (cheap h \ miss) ∪ (add ∪ bid s)

theorem edit_counts (h : ℕ) (miss add s : Finset Arc) (hm : miss ⊆ cheap h)
    (hadd : Disjoint (cheap h) add) (hs : s ⊆ line h) (hex : Disjoint add (bid s)) :
    (edited h miss add s).card+miss.card=(cheap h).card+add.card+2*s.card ∧
    (∑p∈edited h miss add s,cost p)+(∑p∈miss,cost p)+capacity h =
    h*(cheap h).card+(∑p∈add,cost p)+h*(2*s.card) := by
  have hshape (p) (hp : p∈s) := mem_line.mp (hs hp)
  have hbc := bid_card s (fun p hp => (hshape p hp).2.1)
  have hwt (p) (hp : p∈bid s) : cost p = h := by
    rcases mem_bid.mp hp with hp|hp
    · exact (hshape _ hp).2.2
    · have hx := (hshape _ hp).2.2
      simpa only [cost,Prod.fst_swap,Prod.snd_swap,Nat.add_comm] using hx
  have hcl : Disjoint (cheap h) (bid s) := by
    rw [Finset.disjoint_left]
    intro p hl hh
    exact (Nat.ne_of_lt (mem_cheap.mp hl).2) (hwt _ hh)
  have hd : Disjoint (cheap h \ miss) (add∪bid s) := by
    apply Finset.disjoint_union_right.mpr
    exact ⟨hadd.mono_left Finset.sdiff_subset,hcl.mono_left Finset.sdiff_subset⟩
  have hsum : (∑p∈bid s,cost p)=h*(2*s.card) := by
    rw [Finset.sum_congr rfl hwt,Finset.sum_const,hbc,smul_eq_mul,Nat.mul_comm]
  have hdiff : (∑p∈cheap h \ miss,cost p)+(∑p∈miss,cost p)=(∑p∈cheap h,cost p) := Finset.sum_sdiff hm
  have hc : (cheap h \ miss).card+miss.card=(cheap h).card := Finset.card_sdiff_add_card_eq_card hm
  have hpr := base_price h
  constructor
  · simp only [edited,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hex,hbc]
    omega
  · simp only [edited,Finset.sum_union hd,Finset.sum_union hex,hsum]
    omega

end TrailMin

namespace TrailMin
open Finset Price

def star (b : Finset Arc) := b.filter (fun p => p.1=1)

theorem bid_mono {b c : Finset Arc} (hh : b ⊆ c) : bid b ⊆ bid c := by
  intro p hp
  exact mem_bid.mpr ((mem_bid.mp hp).imp (fun h => hh h) (fun h => hh h))

theorem connected_pairs (h a : ℕ) (b d : Finset Arc)
    (goodB : ∀p∈b, 0<p.1 ∧ p.1<p.2 ∧ cost p≤h)
    (hd : Realized a d) (apart : Disjoint d (bid b))
    (root : a=1 ∨ (1,a)∈b)
    (cover : ∀v, 1<v → 1+v<h → (1,v)∈b ∨ Present 1 d v) :
    Realized 1 (d ∪ bid b) := by
  let s := star b
  let t := b \ s
  have ss : s ⊆ b := Finset.filter_subset _ _
  have ts : t ⊆ b := Finset.sdiff_subset
  have pst {v : ℕ} (hv : (1,v)∈b) : Present 1 (bid s) v := by
    apply Or.inr; refine ⟨1,Or.inr ?_⟩
    exact mem_bid.mpr (Or.inl (Finset.mem_filter.mpr ⟨hv,rfl⟩))
  have rs : Realized 1 (bid s) := by
    simpa using add_pairs 1 ∅ s (real_empty 1)
      (fun p hp => (goodB _ (ss hp)).2.1) (by simp)
      (fun p hp => Or.inl ((Finset.mem_filter.mp hp).2))
  have hin : Present 1 (bid s) a := root.elim Or.inl pst
  have rd := realized_join rs hd (apart.symm.mono_left (bid_mono ss)) hin
  have hdt : Disjoint (bid s ∪ d) (bid t) := by
    apply Finset.disjoint_union_left.mpr
    refine ⟨?_,apart.mono_right (bid_mono ts)⟩
    rw [Finset.disjoint_left]
    intro q qs qt
    rcases mem_bid.mp qs with qs|qs <;> rcases mem_bid.mp qt with qt|qt
    · exact (Finset.mem_sdiff.mp qt).2 qs
    · have hl := (goodB _ (ss qs)).2.1
      have hr := (goodB _ (ts qt)).2.1
      exact (not_lt_of_ge hl.le) hr
    · have hl := (goodB _ (ss qs)).2.1
      have hr := (goodB _ (ts qt)).2.1
      exact (not_lt_of_ge hl.le) hr
    · exact (Finset.mem_sdiff.mp qt).2 qs
  have attach (p : Arc) (hp : p∈t) : Present 1 (bid s ∪ d) p.1 := by
    obtain ⟨pos,lt,hw⟩ := goodB p (ts hp)
    by_cases ho : p.1=1
    · exact Or.inl ho
    · have hv : 1+p.1<h := by unfold cost at hw; omega
      rcases cover p.1 (by omega) hv with hh|hh
      · exact present_mono Finset.subset_union_left (pst hh)
      · exact present_mono Finset.subset_union_right hh
  have good := add_pairs 1 (bid s ∪ d) t rd (fun p hp => (goodB _ (ts hp)).2.1) hdt attach
  have eq : (bid s ∪ d) ∪ bid t = d ∪ bid b := by
    ext q
    simp only [Finset.mem_union,mem_bid,t,Finset.mem_sdiff]
    constructor
    · rintro ((hs|hd)|ht)
      · exact Or.inr (hs.imp (fun z => ss z) (fun z => ss z))
      · exact Or.inl hd
      · exact Or.inr (ht.imp And.left And.left)
    · rintro (hd|hb|hb)
      · exact Or.inl (Or.inr hd)
      · by_cases hs : q∈s <;> tauto
      · by_cases hs : q.swap∈s <;> tauto
  exact eq ▸ good

def triU (a b c : ℕ) : Finset Arc := {(a,b),(b,c),(a,c)}
def triD (a b c : ℕ) : Finset Arc := {(a,b),(b,c),(c,a)}
def remPairs (h a b c : ℕ) (s : Finset Arc) := (small h \ triU a b c) ∪ s

theorem directed_triangle {a b c : ℕ} (hab : a<b) (hbc : b<c) :
    Realized a (triD a b c) := by
  apply tour_perm (triangle_tour a b c)
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro p
    simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_toList,triD,Finset.mem_insert,Finset.mem_singleton]
  · simp [List.nodup_cons,hab.ne,hbc.ne,(hab.trans hbc).ne,Ne.symm hab.ne,Ne.symm hbc.ne,Ne.symm (hab.trans hbc).ne]

theorem tri_support {a b c v : ℕ} (hv : (1,v) ∈ triU a b c) :
    Present 1 (triD a b c) v := by
  rcases Finset.mem_insert.mp hv with h|h
  · have e := congrArg Prod.snd h
    change v=b at e
    subst v; exact Or.inr ⟨a,Or.inr (by simp [triD])⟩
  · rcases Finset.mem_insert.mp h with h|h
    · have e := congrArg Prod.snd h
      change v=c at e
      subst v; exact Or.inr ⟨b,Or.inr (by simp [triD])⟩
    · have e := congrArg Prod.snd (Finset.mem_singleton.mp h)
      change v=c at e
      subst v; exact Or.inr ⟨b,Or.inr (by simp [triD])⟩

theorem tri_real (h a b c : ℕ) (s : Finset Arc) (hs : s ⊆ line h)
    (hst : Disjoint s (triU a b c)) (ha : 0<a) (hab : a<b) (hbc : b<c) (hroot : 1+a<h) :
    Realized 1 (triD a b c ∪ bid (remPairs h a b c s)) := by
  let B := remPairs h a b c s
  have shapes (p : Arc) (hp : p∈B) : 0<p.1 ∧ p.1<p.2 ∧ cost p≤h := by
    rcases Finset.mem_union.mp hp with hl|hr
    · obtain ⟨hx,hxy,hw⟩ := mem_small.mp (Finset.mem_sdiff.mp hl).1
      exact ⟨hx,hxy,hw.le⟩
    · obtain ⟨hx,hxy,hw⟩ := mem_line.mp (hs hr)
      exact ⟨hx,hxy,hw.le⟩
  have nobad (p : Arc) (hp : p∈B) : p ∉ triU a b c := by
    rcases Finset.mem_union.mp hp with hl|hr
    · exact (Finset.mem_sdiff.mp hl).2
    · exact Finset.disjoint_left.mp hst hr
  apply connected_pairs h a B _ shapes (directed_triangle hab hbc)
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [triD,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> rcases mem_bid.mp hq with hg|hg
    · exact nobad _ hg (by simp [triU])
    · exact (not_lt_of_ge hab.le) (shapes _ hg).2.1
    · exact nobad _ hg (by simp [triU])
    · exact (not_lt_of_ge hbc.le) (shapes _ hg).2.1
    · exact (not_lt_of_ge (hab.trans hbc).le) (shapes _ hg).2.1
    · exact nobad _ hg (by simp [triU])
  · by_cases hx : a=1
    · exact Or.inl hx
    · apply Or.inr; apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_small.mpr ⟨Nat.zero_lt_one,by omega,hroot⟩,?_⟩
      simp only [triU,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
      omega
  · intro v hv hc
    by_cases hh : (1,v) ∈ triU a b c
    · exact Or.inr (tri_support hh)
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_small.mpr ⟨Nat.zero_lt_one,hv,hc⟩,hh⟩))
end TrailMin

namespace TrailMin
open Finset Price

theorem bid_union (s t : Finset Arc) : bid (s∪t)=bid s∪bid t := by
  ext p; simp only [mem_bid,Finset.mem_union]; tauto

theorem bid_sdiff (s t : Finset Arc) (hs : ∀p∈s,p.1<p.2)
    (ht : ∀p∈t,p.1<p.2) : bid (s\t)=bid s\bid t := by
  ext p
  simp only [mem_bid,Finset.mem_sdiff]
  have one (hs1 : p∈s) (ht1 : p.swap∈t) : False := (not_lt_of_ge (hs _ hs1).le) (ht _ ht1)
  have two (hs1 : p.swap∈s) (ht1 : p∈t) : False := (not_lt_of_ge (ht _ ht1).le) (hs _ hs1)
  tauto

theorem triD_subset (a b c : ℕ) : triD a b c ⊆ bid (triU a b c) := by
  intro p hp
  simp only [triD,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> simp [mem_bid,triU]

theorem triU_lt {a b c : ℕ} (ab : a<b) (bc : b<c) : ∀p∈triU a b c,p.1<p.2 := by
  intro p hp
  simp only [triU,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> dsimp only <;> omega

theorem triangular_edit {h a b c : ℕ} {miss add s : Finset Arc} (hs : s⊆line h)
    (hst : Disjoint s (triU a b c)) (ha : 0<a) (hab : a<b) (hbc : b<c) (hroot : 1+a<h)
    (miss_mem : ∀p, p∈miss ↔ p∈cheap h ∧ p∈bid (triU a b c) ∧ p∉triD a b c)
    (add_mem : ∀p, p∈add ↔ p∈triD a b c ∧ p∉cheap h) :
    let E := edited h miss add s
    Realized 1 E ∧ (∀p∈E,good p) ∧
    E.card+miss.card=(cheap h).card+add.card+2*s.card ∧
    (∑p∈E,cost p)+(∑p∈miss,cost p)+capacity h =
       h*(cheap h).card+(∑p∈add,cost p)+h*(2*s.card) := by
  dsimp only
  have hlow p (hp : p∈small h) := (mem_small.mp hp).2.1
  have htri := triU_lt hab hbc
  have eq : edited h miss add s = triD a b c ∪ bid (remPairs h a b c s) := by
    change _ = triD a b c ∪ bid ((small h \ triU a b c) ∪ s)
    rw [bid_union,bid_sdiff _ _ hlow htri,←cheap_bid]
    ext p
    simp only [edited,Finset.mem_union,Finset.mem_sdiff,miss_mem,add_mem]
    tauto
  have hds : Disjoint (bid (triU a b c)) (bid s) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rcases mem_bid.mp hp with hp|hp <;> rcases mem_bid.mp hq with hq|hq
    · exact Finset.disjoint_left.mp hst hq hp
    · exact (not_lt_of_ge (htri _ hp).le) (mem_line.mp (hs hq)).2.1
    · exact (not_lt_of_ge (htri _ hp).le) (mem_line.mp (hs hq)).2.1
    · exact Finset.disjoint_left.mp hst hq hp
  have ma : miss⊆cheap h := fun p hp => ((miss_mem p).mp hp).1
  have da : Disjoint (cheap h) add := Finset.disjoint_left.mpr (fun p hp ha => ((add_mem p).mp ha).2 hp)
  have db : Disjoint add (bid s) := hds.mono_left (fun p hp => triD_subset _ _ _ ((add_mem p).mp hp).1)
  obtain ⟨hc,hw⟩ := edit_counts h miss add s ma da hs db
  refine ⟨eq ▸ tri_real h a b c s hs hst ha hab hbc hroot,?_,hc,hw⟩
  intro p hp
  rcases Finset.mem_union.mp hp with cp|extra
  · exact (mem_cheap.mp (Finset.mem_sdiff.mp cp).1).1
  · rcases Finset.mem_union.mp extra with aa|ss
    · have ht := ((add_mem p).mp aa).1
      simp only [triD,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> unfold good <;> dsimp only <;> omega
    · rcases mem_bid.mp ss with hh|hh
      · obtain ⟨hx,hy,_⟩ := mem_line.mp (hs hh)
        exact ⟨hx,hx.trans hy,hy.ne⟩
      · obtain ⟨hy,hx,_⟩ := mem_line.mp (hs hh)
        exact ⟨hy.trans hx,hy,Ne.symm hx.ne⟩

end TrailMin

namespace TrailMin
open Finset Price

def Hits (h e delta : ℕ) : Prop := ∃ E : Finset Arc,
    Realized 1 E ∧ (∀p∈E, good p) ∧ E.card=e ∧
    2+(∑p∈E,cost p)+capacity h=h*e+delta

theorem paired_hit (h e k : ℕ) (hk : k≤(h-1)/2) (he : e=(cheap h).card+2*k) :
    Hits h e 2 := by
  have hc : k ≤ (line h).card := by simpa [line_card] using hk
  obtain ⟨s,hs,hsk⟩ := Finset.exists_subset_card_eq hc
  let B := small h ∪ s
  have shape (p : Arc) (hp : p∈B) : 0<p.1 ∧ p.1<p.2 ∧ cost p≤h := by
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨hx,hxy,hh⟩ := mem_small.mp hp
      exact ⟨hx,hxy,hh.le⟩
    · obtain ⟨hx,hxy,hh⟩ := mem_line.mp (hs hp)
      exact ⟨hx,hxy,hh.le⟩
  have rr : Realized 1 (bid B) := by
    have ho := connected_pairs h 1 B ∅ shape (real_empty _) (by simp) (Or.inl rfl)
      (fun v hv hh => Or.inl (Finset.mem_union_left _ (mem_small.mpr ⟨Nat.zero_lt_one,hv,hh⟩)))
    simpa using ho
  have eq : edited h ∅ ∅ s = bid B := by simp [edited,B,bid_union,←cheap_bid]
  obtain ⟨cc,ww⟩ := edit_counts h ∅ ∅ s (by simp) (by simp) hs (by simp)
  simp only [eq,Finset.card_empty,Finset.sum_empty,Nat.add_zero,hsk] at cc ww
  refine ⟨bid B,rr,?_,by omega,?_⟩
  · intro q hq
    rcases mem_bid.mp hq with hq|hq
    · obtain ⟨hx,hxy,_⟩ := shape _ hq
      exact ⟨hx,hx.trans hxy,hxy.ne⟩
    · obtain ⟨hy,hyx,_⟩ := shape _ hq
      exact ⟨hy.trans hyx,hy,Ne.symm hyx.ne⟩
  · calc
      2+(∑p∈bid B,cost p)+capacity h = 2+((∑p∈bid B,cost p)+capacity h) := by omega
      _ = 2+(h*(cheap h).card+h*(2*k)) := by rw [ww]
      _ = h*e+2 := by rw [he,Nat.mul_add h (cheap h).card (2*k)]; omega

theorem choose_excluding {h a b c k : ℕ} (ex : Arc)
    (hex : ex∈line h) (hone : ∀p∈line h,p∈triU a b c→p=ex) (hk : k+1≤(h-1)/2) :
    ∃ s : Finset Arc, s⊆line h ∧ Disjoint s (triU a b c) ∧ s.card=k := by
  have hh : k ≤ ((line h).erase ex).card := by rw [Finset.card_erase_of_mem hex,line_card]; omega
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hh
  have hss : s⊆line h := hs.trans (Finset.erase_subset _ _)
  refine ⟨s,hss,Finset.disjoint_left.mpr ?_,hc⟩
  intro p hp ht
  exact (Finset.mem_erase.mp (hs hp)).1 (hone p (hss hp) ht)

theorem triangle_hit {h e delta a b c k : ℕ} (ex : Arc) (M A : Finset Arc)
    (pos : 0<a) (ab : a<b) (bc : b<c) (rt : 1+a<h)
    (hex : ex∈line h) (one : ∀p∈line h,p∈triU a b c→p=ex) (hk : k+1≤(h-1)/2)
    (mm : ∀p, p∈M ↔ p∈cheap h ∧ p∈bid (triU a b c) ∧ p∉triD a b c)
    (am : ∀p, p∈A ↔ p∈triD a b c ∧ p∉cheap h)
    (size : e+M.card=(cheap h).card+A.card+2*k)
    (price : 2+(∑p∈A,cost p)+h*M.card=delta+h*A.card+(∑p∈M,cost p)) :
    Hits h e delta := by
  obtain ⟨s,hs,hd,hsk⟩ := choose_excluding ex hex one hk
  obtain ⟨hr,hv,hc,hw⟩ := triangular_edit hs hd pos ab bc rt mm am
  rw [hsk] at hc hw
  have hlen : (edited h M A s).card=e := by omega
  have hsize := congrArg (fun j => h*j) size
  simp only [Nat.mul_add] at hsize
  let W (es : Finset Arc) := ∑p∈es,cost p
  change W (edited h M A s)+W M+capacity h=h*(cheap h).card+W A+h*(2*k) at hw
  change 2+W A+h*M.card=delta+h*A.card+W M at price
  refine ⟨edited h M A s,hr,hv,hlen,?_⟩
  change 2+W (edited h M A s)+capacity h=h*e+delta
  omega
end TrailMin

namespace TrailMin
open Finset Price
theorem even_layer (j e k : ℕ) (hk : k+1≤((2*j+4)-1)/2) (size : e=(cheap (2*j+4)).card+1+2*k) : Hits (2*j+4) e 4 := by
  let M : Finset Arc := {((j+2),(j+1))}
  let A : Finset Arc := {((j+2),(j+3)),((j+3),(j+1))}
  have hab : (j+1) ≠ (j+2) := by omega
  have hbc : (j+2) ≠ (j+3) := by omega
  have hac : (j+1) ≠ (j+3) := by omega
  refine triangle_hit (a:=(j+1)) (b:=(j+2)) (c:=(j+3)) (k:=k) ((j+1),(j+3)) M A (by omega) (by omega) (by omega) (by omega) ?_ ?_ hk ?_ ?_ ?_ ?_
  · apply mem_line.mpr; dsimp only [cost]; omega
  · rintro ⟨x,y⟩ hp ht
    obtain ⟨hx,hy,hw⟩ := mem_line.mp hp
    simp only [triU,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at ht ⊢
    dsimp only [cost] at hw
    omega
  · rintro ⟨x,y⟩
    simp only [M,mem_cheap,good,cost,mem_bid,triU,triD,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,Prod.mk.injEq,Prod.swap]
    omega
  · rintro ⟨x,y⟩
    simp only [A,mem_cheap,good,cost,triD,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  · simp [M,A,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac] <;> omega
  · simp [M,A,cost,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac] <;> omega

theorem odd_layer_low (j e k : ℕ) (hk : k+1≤((2*j+5)-1)/2) (size : e+2=(cheap (2*j+5)).card+1+2*k) : Hits (2*j+5) e 5 := by
  let M : Finset Arc := {((j+2),(j+1)),((j+1),(j+3))}
  let A : Finset Arc := {((j+2),(j+3))}
  have hab : (j+1) ≠ (j+2) := by omega
  have hbc : (j+2) ≠ (j+3) := by omega
  have hac : (j+1) ≠ (j+3) := by omega
  refine triangle_hit (a:=(j+1)) (b:=(j+2)) (c:=(j+3)) (k:=k) ((j+2),(j+3)) M A (by omega) (by omega) (by omega) (by omega) ?_ ?_ hk ?_ ?_ ?_ ?_
  · apply mem_line.mpr; dsimp only [cost]; omega
  · rintro ⟨x,y⟩ hp ht
    obtain ⟨hx,hy,hw⟩ := mem_line.mp hp
    simp only [triU,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at ht ⊢
    dsimp only [cost] at hw
    omega
  · rintro ⟨x,y⟩
    simp only [M,mem_cheap,good,cost,mem_bid,triU,triD,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,Prod.mk.injEq,Prod.swap]
    omega
  · rintro ⟨x,y⟩
    simp only [A,mem_cheap,good,cost,triD,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  · simp [M,A,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac] <;> omega
  · simp [M,A,cost,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac] <;> omega

theorem odd_layer_high (j e k : ℕ) (hk : k+1≤((2*j+5)-1)/2) (size : e=(cheap (2*j+5)).card+3+2*k) : Hits (2*j+5) e 5 := by
  let M : Finset Arc := ∅
  let A : Finset Arc := {((j+2),(j+3)),((j+3),(j+4)),((j+4),(j+2))}
  have hab : (j+2) ≠ (j+3) := by omega
  have hbc : (j+3) ≠ (j+4) := by omega
  have hac : (j+2) ≠ (j+4) := by omega
  refine triangle_hit (a:=(j+2)) (b:=(j+3)) (c:=(j+4)) (k:=k) ((j+2),(j+3)) M A (by omega) (by omega) (by omega) (by omega) ?_ ?_ hk ?_ ?_ ?_ ?_
  · apply mem_line.mpr; dsimp only [cost]; omega
  · rintro ⟨x,y⟩ hp ht
    obtain ⟨hx,hy,hw⟩ := mem_line.mp hp
    simp only [triU,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at ht ⊢
    dsimp only [cost] at hw
    omega
  · rintro ⟨x,y⟩
    constructor
    · intro bad
      simp [M] at bad
    · rintro ⟨hc,ht,_⟩
      exfalso
      have hb := (mem_cheap.mp hc).2
      change x+y<2*j+5 at hb
      rcases mem_bid.mp ht with hp|hp <;>
        simp only [triU,Finset.mem_insert,Finset.mem_singleton,Prod.swap,Prod.mk.injEq] at hp <;> omega
  · rintro ⟨x,y⟩
    simp only [A,mem_cheap,good,cost,triD,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  · simp [M,A,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac] <;> omega
  · simp [M,A,cost,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac] <;> omega

end TrailMin

namespace TrailMin
open Finset OMA.S_oeis_a282166 Price

theorem vertex_of_mem {x a : ℕ} {xs : List ℕ} (h : a ∈ x :: xs) :
    a=x ∨ ∃ t, (t,a) ∈ edges x xs := by
  induction xs generalizing x with
  | nil => exact Or.inl (by simpa using h)
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h|h
    · exact Or.inl h
    · rcases ih h with rfl|⟨t,ht⟩
      · exact Or.inr ⟨x,List.mem_cons_self⟩
      · exact Or.inr ⟨t,List.mem_cons_of_mem _ ht⟩

theorem realize_word (e : Finset Arc) (hr : Realized 1 e) (hv : ∀p∈e,good p) :
    ∃ w : List ℕ, valid w ∧ w.length = e.card+1 ∧
      2*w.sum=2+∑p∈e,cost p := by
  obtain ⟨xs,hl,hp⟩ := hr
  have he {p} : p ∈ edges 1 xs ↔ p ∈ e := hp.mem_iff.trans Finset.mem_toList
  have hn := hp.nodup_iff.mpr (Finset.nodup_toList _)
  refine ⟨1::xs,⟨?_,?_,edges_pairs 1 xs ▸ hn⟩,?_,?_⟩
  · intro a ha
    rcases vertex_of_mem ha with h|⟨t,ht⟩
    · omega
    · exact (hv _ (he.mp ht)).2.1
  · intro p h
    exact (hv _ (he.mp (by rwa [edges_pairs]))).2.2
  · have hh := hp.length_eq
    simpa [length_edges] using hh
  · have hh := weight_path 1 xs
    rw [hl] at hh
    have hs : ((edges 1 xs).map cost).sum=(e.toList.map cost).sum := (hp.map cost).sum_eq
    have hvv : (∑p∈e,cost p)=(e.toList.map cost).sum := by
      simpa only [Finset.toList_toFinset] using (List.sum_toFinset (fun p => cost p) (Finset.nodup_toList e))
    change 2*(1::xs).sum=1+1+((edges 1 xs).map cost).sum at hh
    rw [hs,←hvv] at hh
    exact hh

/-- Once a graph attains the dual bound, the proposition uses exactly the
registered minimum and prediction. -/
theorem result_of_graph {n m : ℕ} (hn : 4 ≤ n)
    (e : Finset Arc) (hr : Realized 1 e) (hv : ∀p∈e,good p)
    (hlen : e.card+1=n)
    (opt : 2+(∑p∈e,cost p)+capacity (m+4) =
      (m+4)*(n-1)+bonus n (m+4)) : IsLeast (sums n) (prediction n m) := by
  have alg : 2*prediction n m + ((capacity (m+4):ℕ):ℚ) =
      ((m+4:ℕ):ℚ)*((n-1:ℕ):ℚ)+(bonus n (m+4):ℚ) := by
    rw [prediction_dual,cap_value]
    unfold dual bonus
    rw [Nat.cast_sub (by omega : 1≤n)]
    by_cases he : n%2=0
    · have hx : n%2≠1 := by omega
      simp [he,hx] <;> ring
    · have ho : n%2=1 := by omega
      simp [he,ho] <;> ring
  obtain ⟨w,wb,wl,ws⟩ := realize_word e hr hv
  have big : 2*w.sum+capacity (m+4)=(m+4)*(n-1)+bonus n (m+4) := by omega
  have bigQ : 2*(w.sum:ℚ)+capacity (m+4)=((m+4:ℕ):ℚ)*((n-1:ℕ):ℚ)+bonus n (m+4) := by exact_mod_cast big
  refine ⟨⟨w,wl.trans hlen,wb,by linarith⟩,?_⟩
  rintro v ⟨u,ul,ub,rfl⟩
  rcases u with _|⟨a,as⟩
  · simp at ul; omega
  · have sl : as.length+1=n := by simpa using ul
    have LL := raw_lower (m+4) a as ub (by omega) (cap_even _)
    rw [sl,show as.length=n-1 by omega] at LL
    have qq : ((m+4:ℕ):ℚ)*((n-1:ℕ):ℚ)+bonus n (m+4) ≤
        2*((a::as).sum:ℚ)+capacity (m+4) := by exact_mod_cast LL
    linarith

end TrailMin

namespace TrailMin
open Finset Price OMA.S_oeis_a282166

def Index (n m : ℕ) : Prop := IsGreatest {t : ℕ | threshold t ≤ (n:ℚ)-2} m

theorem threshold_ge (m : ℕ) : (m:ℚ) ≤ threshold m := by
  obtain ⟨j,hj⟩ : ∃j : ℕ, m=2*j+0 ∨ m=2*j+1 := ⟨m/2,by omega⟩
  rcases hj with rfl|rfl <;> norm_num [threshold,pow_add,pow_mul] <;> nlinarith [sq_nonneg (j:ℚ)]

theorem index_exists (n : ℕ) (hn : 4≤n) : ∃m, Index n m := by
  let P := fun t : ℕ => threshold t ≤ (n:ℚ)-2
  have h0 : P 0 := by
    have hnq : (4:ℚ) ≤ n := by exact_mod_cast hn
    change threshold 0 ≤ (n:ℚ)-2
    norm_num [threshold]
    linarith
  refine ⟨Nat.findGreatest P n,Nat.findGreatest_spec (Nat.zero_le _) h0,?_⟩
  intro t ht
  have hh : threshold t ≤ (n:ℚ)-2 := ht
  have hx := threshold_ge t
  have htn : (t:ℚ)≤n := by linarith
  exact Nat.le_findGreatest (by exact_mod_cast htn) ht

theorem window (n m : ℕ) (hn : 4≤n) (hm : Index n m) :
    (cheap (m+4)).card≤n-1+m%2 ∧ n-1+1+((m+1)%2)≤(cheap (m+4)).card+2*((m+4-1)/2) := by
  have lo : threshold m ≤ (n:ℚ)-2 := hm.1
  have hi : (n:ℚ)-2 < threshold (m+1) := by
    by_contra! bad
    exact Nat.not_succ_le_self m (hm.2 bad)
  rw [threshold_card] at lo hi
  have hn' : (n:ℚ)-1=((n-1:ℕ):ℚ) := (Nat.cast_sub (by omega : 1≤n)).symm
  have lq : ((cheap (m+4)).card : ℚ)≤((n-1:ℕ):ℚ)+(m%2:ℕ) := by linarith
  have hq : ((n-1:ℕ):ℚ)+((m+1)%2:ℕ)<((cheap (m+1+4)).card:ℚ) := by linarith
  have hh : n-1+(m+1)%2<(cheap (m+1+4)).card := by exact_mod_cast hq
  rw [show m+1+4=m+4+1 by omega,card_succ] at hh
  exact ⟨by exact_mod_cast lq,by omega⟩

theorem hit_breakpoint (n m : ℕ) (hn : 4≤n) (hm : Index n m) :
    Hits (m+4) (n-1) (bonus n (m+4)) := by
  obtain ⟨lo,hi⟩ := window n m hn hm
  have ce := cheap_even (m+4)
  by_cases ho : n%2=1
  · simp only [bonus,ho,if_true]
    exact paired_hit (m+4) (n-1) (((n-1)-(cheap (m+4)).card)/2) (by omega) (by omega)
  · simp only [bonus,ho,if_false]
    obtain ⟨j,hj⟩ : ∃j : ℕ, m=2*j ∨ m=2*j+1 := ⟨m/2,by omega⟩
    rcases hj with rfl|rfl
    · rw [show (2*j+4)%2=0 by omega]
      apply even_layer j (n-1) ((n-1-(cheap (2*j+4)).card-1)/2) <;> omega
    · rw [show 2*j+1+4=2*j+5 by omega] at ce lo hi ⊢
      rw [show (2*j+5)%2=1 by omega]
      by_cases low : (n-1)+3≤(cheap (2*j+5)).card+2*((2*j+5-1)/2)
      · apply odd_layer_low j (n-1) ((n-1+1-(cheap (2*j+5)).card)/2) <;> omega
      · apply odd_layer_high j (n-1) ((n-1-(cheap (2*j+5)).card-3)/2) <;> omega

theorem intended (n m : ℕ) (hn : 4≤n) (hm : Index n m) : IsLeast (sums n) (prediction n m) := by
  obtain ⟨E,hr,hv,hc,hw⟩ := hit_breakpoint n m hn hm
  exact result_of_graph hn E hr hv (by omega) hw

theorem full_minimum (n : ℕ) (hn : 4≤n) :
    ∃m, Index n m ∧ IsLeast (sums n) (prediction n m) := by
  obtain ⟨m,hm⟩ := index_exists n hn
  exact ⟨m,hm,intended n m hn hm⟩
end TrailMin

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/62956 (via LTS Wiki), the occupied literal disproof.

namespace Proof_S_oeis_a282166

open OMA.S_oeis_a282166 (pairs prediction sums threshold valid)

-- All positive words of the given length whose sum fits the budget.
private def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, s =>
    (List.range (s - k)).flatMap fun i =>
      (words k (s - (i + 1))).map (List.cons (i + 1))

private theorem length_le_sum (w : List ℕ) (hp : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hw := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_words (w : List ℕ) (s : ℕ) (hs : w.sum ≤ s)
    (hp : ∀ a ∈ w, 0 < a) : w ∈ words w.length s := by
  induction w generalizing s with
  | nil => simp [words]
  | cons a w ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hw : ∀ b ∈ w, 0 < b := fun b hb => hp b (List.mem_cons_of_mem _ hb)
    have hl := length_le_sum w hw
    have ha' : a - 1 + 1 = a := by omega
    simp only [List.sum_cons] at hs
    simp only [List.length_cons, words, List.mem_flatMap, List.mem_range]
    refine ⟨a - 1, by omega, ?_⟩
    rw [ha']
    exact List.mem_map.mpr ⟨w, ih _ (by omega) hw, rfl⟩

set_option maxRecDepth 4096 in
private theorem no_valid_edges :
    ∀ w ∈ words 7 12, ¬ ((∀ p ∈ pairs w, p.1 ≠ p.2) ∧ (pairs w).Nodup) := by
  decide

theorem minimum_at_seven : IsLeast (sums 7) 13 := by
  constructor
  · refine ⟨[1, 2, 1, 3, 1, 4, 1], rfl, ?_, by decide⟩
    unfold valid
    decide
  · rintro s ⟨w, hn, hv, rfl⟩
    suffices 13 ≤ w.sum by exact_mod_cast this
    by_contra! h
    have hm := mem_words w 12 (by omega) hv.1
    rw [hn] at hm
    exact no_valid_edges w hm hv.2

theorem greatest_at_seven : IsGreatest {t : ℕ | threshold t ≤ (7 : ℚ)} 2 := by
  constructor
  · change threshold 2 ≤ 7
    norm_num [threshold]
  · intro t ht
    change threshold t ≤ 7 at ht
    by_contra! h
    have ht' : (3 : ℚ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
    have hp : -1 ≤ (-1 : ℚ) ^ t := by
      simpa [abs_pow] using (neg_abs_le ((-1 : ℚ) ^ t))
    unfold threshold at ht
    nlinarith [sq_nonneg ((t : ℚ) - 3)]

theorem prediction_at_seven : prediction 7 2 = 12 := by
  norm_num [prediction]

end Proof_S_oeis_a282166

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282166.main) := by
  intro h
  have predicted := h 7 (by decide) 2 Proof_S_oeis_a282166.greatest_at_seven
  rw [Proof_S_oeis_a282166.prediction_at_seven] at predicted
  have hle : (13 : ℚ) ≤ 12 := Proof_S_oeis_a282166.minimum_at_seven.2 predicted.1
  norm_num at hle
