import Mathlib
import OMAStatements.S_oeis_a271620

/-!
Partial results on three-pile Sharing Nim (A271620).

The rules and Grundy question are from N. B. Ho, arXiv:1506.06961.
The absolute-deviation description of canonical moves is due to nikhound
(Left to Solve team note, 2026-12-04). The coordinates below identify the
multiples-of-three family with unrestricted Schur triples. The matching and
time bounds concern a greedy coloring of those triples. The full correspondence
of Grundy functions and boundedness of the home row are open in this file.
-/


namespace SharingNimIncidence
open OMA.S_oeis_a271620

def diagonal (n i : ℕ) : Position := ![0, i, n-i]

theorem diagonal_move {n i j : ℕ} (ij : i < j) (hj : 2*j ≤ n) :
    IsMove (diagonal n i) (diagonal n j) := by
  refine ⟨2,1,by decide,j-i,by omega,?_,?_,?_,?_⟩
  · change i + 2*(j-i) ≤ n-i
    omega
  · change n-j = n-i-(j-i)
    omega
  · change j = i+(j-i)
    omega
  · intro l h₂ h₁
    fin_cases l <;> simp_all [diagonal]

theorem diagonal_injective {g : Position → ℕ} (hg : IsGrundy g) (n : ℕ) :
    Set.InjOn (fun i => g (diagonal n i)) {i | 2*i ≤ n} := by
  intro i hi j hj same
  change 2*i ≤ n at hi
  change 2*j ≤ n at hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((hg _).1 _ (diagonal_move h hj) same.symm)
  · exact h
  · exact False.elim ((hg _).1 _ (diagonal_move h hi) same)

#print axioms diagonal_move
#print axioms diagonal_injective
end SharingNimIncidence

namespace SharingNimSchur

/-- In increasing order the deviation magnitudes of a canonical position with
spread s and first gap a are d,x,x+d. -/
def incidences (s a : ℕ) : Finset ℕ := {s-2*a,s+a,2*s-a}
def schur (d x : ℕ) : Finset ℕ := {d,x,d+x}

theorem schur_coordinates {s a : ℕ} (valid : 2*a ≤ s) :
    incidences s a = schur (s-2*a) (s+a) ∧ (s-2*a)%3=(s+a)%3 := by
  have e : s-2*a+(s+a)=2*s-a := by omega
  exact ⟨by simp only [incidences,schur,e],by omega⟩

/-- Every Schur triple of the required congruence occurs at exactly the
indicated coordinates. -/
theorem coordinates_of_schur {d x : ℕ} (le : d ≤ x) (h : d%3=x%3) :
    let a := (x-d)/3
    let s := d+2*a
    2*a ≤ s ∧ s-2*a=d ∧ s+a=x ∧ 2*s-a=d+x := by
  dsimp
  omega

theorem component {s a i j : ℕ} (valid : 2*a ≤ s)
    (hi : i ∈ incidences s a) (hj : j ∈ incidences s a) : 3 ∣ i ↔ 3 ∣ j := by
  simp only [incidences,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega

/-- On the component divisible by three, rescaling yields all additive
triples without a residue constraint. -/
theorem all_triples {d x : ℕ} (le : d ≤ x) :
    incidences (d+2*x) (x-d) = schur (3*d) (3*x) := by
  have e₁ : d+2*x-2*(x-d)=3*d := by omega
  have e₂ : d+2*x+(x-d)=3*x := by omega
  have e₃ : 2*(d+2*x)-(x-d)=3*d+3*x := by omega
  simp only [incidences,schur,e₁,e₂,e₃]

#print axioms schur_coordinates
#print axioms coordinates_of_schur
#print axioms component
#print axioms all_triples
end SharingNimSchur

namespace SharingNimIncidence
open OMA.S_oeis_a271620

/-- Center integer piles at their mean on the total divisible by three.
Changing the common translation has no effect on the three signed coordinates. -/
theorem centered (d x : ℕ) (le : d ≤ x) :
    (0 : ℤ)-x = -(x:ℤ) ∧ ((x-d:ℕ):ℤ)-x = -(d:ℤ) ∧
    ((d+2*x:ℕ):ℤ)-x = (d:ℤ)+x := by omega

/-- Redistribution sorts the two active piles more closely. Conversely the
shared sum and smaller quadratic energy determine exactly the permitted move. -/
theorem transfer_iff_energy (a b u v : ℤ) (hab : a ≤ b) (huv : u ≤ v)
    (hs : a+b=u+v) :
    (∃ k : ℤ, 0 < k ∧ a+2*k ≤ b ∧ u=a+k ∧ v=b-k) ↔ u^2+v^2<a^2+b^2 := by
  constructor
  · rintro ⟨k,hk,h,hu,hv⟩
    have hpos : 0 < k*(b-a-k) := mul_pos hk (by omega)
    rw [hu,hv]
    nlinarith
  · intro he
    have ha : a<u := by
      by_contra! bad
      have first : 0 ≤ (a-u)*(b-u) := mul_nonneg (by omega) (by omega)
      have vrel : v=a+b-u := by omega
      rw [vrel] at he
      nlinarith
    exact ⟨u-a,by omega,by omega,by omega,by omega⟩

#print axioms centered
#print axioms transfer_iff_energy
end SharingNimIncidence

namespace SharingNimPacking
open Finset

noncomputable def below (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (· ∈ S)

@[simp] theorem mem_below {S : Set ℕ} {n v : ℕ} : v ∈ below S n ↔ v < n ∧ v ∈ S := by
  classical
  simp [below]

/-- If each largest summand of a disjoint Schur matching is paired with a
different smaller constituent, it consumes an unmarked vertex below half its size. -/
theorem packing {S : Set ℕ} {f : ℕ → ℕ} (pair : ∀ z ∈ S, f z ∉ S ∧ 2*f z ≤ z)
    (unique : S.InjOn f) (n : ℕ) :
    (below S (2*n)).card + (below S n).card ≤ n := by
  classical
  have h : (below S (2*n)).card ≤ ((range n).filter fun z => z ∉ S).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_below.mp hz
      obtain ⟨h3,h4⟩ := pair z h2
      simp only [Finset.mem_coe,mem_filter,mem_range]
      exact ⟨by omega,h3⟩
    · intro u hu v hv h
      exact unique (mem_below.mp hu).2 (mem_below.mp hv).2 h
  have total := card_filter_add_card_filter_not (s:=range n) (fun z => z ∈ S)
  change ((range n).filter (· ∈ S)).card + _ = _ at total
  simp only [card_range] at total
  change _ + ((range n).filter (· ∈ S)).card ≤ n
  omega

/-- A matching cannot block both ends of every sufficiently late translate
pair by its largest elements. The finite exceptional set is arbitrary. -/
theorem escape_pairs {S : Set ℕ} {f : ℕ → ℕ} (pair : ∀ z ∈ S, f z ∉ S ∧ 2*f z ≤ z)
    (unique : S.InjOn f) (d : ℕ) (exceptions : Finset ℕ) :
    ∃ x : ℕ, x ∉ exceptions ∧ x ∉ S ∧ x+d ∉ S := by
  classical
  by_contra! all
  have census (n : ℕ) : n ≤ 2*(below S n).card + d + exceptions.card := by
    let src := ((range (n-d)).filter fun x => x ∉ S).filter fun x => x ∉ exceptions
    have hi : src.card ≤ (below S n).card := by
      apply card_le_card_of_injOn (fun x => x+d)
      · intro x hx
        change x ∈ ((range (n-d)).filter fun x => x ∉ S).filter (fun x => x ∉ exceptions) at hx
        simp only [mem_filter,mem_range] at hx
        exact mem_below.mpr ⟨by change x+d<n; omega,all x hx.2 hx.1.2⟩
      · intro a ha b hb same
        dsimp at same
        omega
    have hExc : (((range (n-d)).filter fun x => x ∉ S).filter (· ∈ exceptions)).card ≤ exceptions.card :=
      card_le_card (fun x hx => (mem_filter.mp hx).2)
    have hS : ((range (n-d)).filter (· ∈ S)).card ≤ (below S n).card := by
      apply card_le_card
      intro x hx
      simp only [mem_filter,mem_range] at hx
      exact mem_below.mpr ⟨by omega,hx.2⟩
    have h1 := card_filter_add_card_filter_not (s:=range (n-d)) (fun x => x ∈ S)
    have h2 := card_filter_add_card_filter_not (s:=(range (n-d)).filter fun x => x ∉ S) (fun x => x ∈ exceptions)
    simp only [card_range] at h1
    dsimp [src] at hi
    omega
  let n := 4*(d+exceptions.card+1)
  have h₁ := census n
  have h₂ := census (2*n)
  have h₃ := packing pair unique n
  dsimp [n] at *
  omega

#print axioms packing
#print axioms escape_pairs
end SharingNimPacking

namespace SharingNimPacking
open Finset
theorem escape_pairs_below {S : Set ℕ} {f : ℕ → ℕ} (pair : ∀ z ∈ S, f z ∉ S ∧ 2*f z ≤ z)
    (unique : S.InjOn f) (d : ℕ) (exceptions : Finset ℕ) :
    ∃ x : ℕ, x < 8*(d+exceptions.card+1) ∧ x ∉ exceptions ∧ x ∉ S ∧ x+d ∉ S := by
  classical
  by_contra! all
  have census (n : ℕ) (hn : n ≤ 8*(d+exceptions.card+1)) : n ≤ 2*(below S n).card + d + exceptions.card := by
    let src := ((range (n-d)).filter fun x => x ∉ S).filter fun x => x ∉ exceptions
    have hi : src.card ≤ (below S n).card := by
      apply card_le_card_of_injOn (fun x => x+d)
      · intro x hx
        change x ∈ ((range (n-d)).filter fun x => x ∉ S).filter (fun x => x ∉ exceptions) at hx
        simp only [mem_filter,mem_range] at hx
        exact mem_below.mpr ⟨by change x+d<n; omega,all x (by omega) hx.2 hx.1.2⟩
      · intro a ha b hb same
        dsimp at same
        omega
    have hExc : (((range (n-d)).filter fun x => x ∉ S).filter (· ∈ exceptions)).card ≤ exceptions.card :=
      card_le_card (fun x hx => (mem_filter.mp hx).2)
    have hS : ((range (n-d)).filter (· ∈ S)).card ≤ (below S n).card := by
      apply card_le_card
      intro x hx
      simp only [mem_filter,mem_range] at hx
      exact mem_below.mpr ⟨by omega,hx.2⟩
    have h1 := card_filter_add_card_filter_not (s:=range (n-d)) (fun x => x ∈ S)
    have h2 := card_filter_add_card_filter_not (s:=(range (n-d)).filter fun x => x ∉ S) (fun x => x ∈ exceptions)
    simp only [card_range] at h1
    dsimp [src] at hi
    omega
  let n := 4*(d+exceptions.card+1)
  have h₁ := census n (by dsimp [n]; omega)
  have h₂ := census (2*n) (by dsimp [n]; omega)
  have h₃ := packing pair unique n
  dsimp [n] at *
  omega

#print axioms escape_pairs_below
end SharingNimPacking


namespace SharingNimPacking

structure Edge where
  lo : ℕ
  mid : ℕ
  ordered : lo ≤ mid
  deriving DecidableEq

def Edge.top (e : Edge) := e.lo + e.mid
def Edge.time (e : Edge) := e.lo + 2*e.mid
def Edge.vertices (e : Edge) : Finset ℕ := {e.lo,e.mid,e.top}

def touches (a b : Edge) : Prop := ∃ v, v ∈ a.vertices ∧ v ∈ b.vertices

def IsGreedy (g : Edge → ℕ) : Prop := ∀ e,
  IsLeast {c : ℕ | ∀ p : Edge, p.time < e.time → touches p e → g p ≠ c} (g e)

@[simp] theorem at_lo (e : Edge) : e.lo ∈ e.vertices := by simp [Edge.vertices]
@[simp] theorem at_mid (e : Edge) : e.mid ∈ e.vertices := by simp [Edge.vertices]
@[simp] theorem at_top (e : Edge) : e.top ∈ e.vertices := by simp [Edge.vertices]

theorem equal_on_level {p e : Edge} (same : p.time=e.time) (touch : touches p e) : p=e := by
  rcases p with ⟨a,b,ab⟩
  rcases e with ⟨u,v,uv⟩
  obtain ⟨n,h₁,h₂⟩ := touch
  simp only [Edge.time] at same
  simp only [Edge.vertices,Edge.top,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  congr 1 <;> rcases h₁ with h|h|h <;> rcases h₂ with j|j|j <;> omega

theorem matching {g : Edge → ℕ} (hg : IsGreedy g) {p e : Edge}
    (col : g p=g e) (touch : touches p e) : p=e := by
  rcases lt_trichotomy p.time e.time with h|h|h
  · exact False.elim ((hg e).1 p h touch col)
  · exact equal_on_level h touch
  · obtain ⟨q,h₁,h₂⟩ := touch
    exact False.elim ((hg p).1 e h ⟨q,h₂,h₁⟩ col.symm)

theorem lower_witness {g : Edge → ℕ} (hg : IsGreedy g) {e : Edge} {c : ℕ}
    (small : c < g e) : ∃ p, p.time<e.time ∧ touches p e ∧ g p=c := by
  by_contra! miss
  have hm : c ∈ {k : ℕ | ∀ p : Edge, p.time < e.time → touches p e → g p ≠ k} := by
    intro p h t
    exact miss p h t
  have le := (hg e).2 hm
  omega

theorem unique_owner {g : Edge → ℕ} (hg : IsGreedy g) (v c : ℕ) :
    ∃ own : Edge, ∀ e : Edge, g e=c → v ∈ e.vertices → e=own := by
  classical
  by_cases h : ∃ e : Edge, g e=c ∧ v ∈ e.vertices
  · obtain ⟨q,hq,vq⟩ := h
    exact ⟨q,fun e he ve => matching hg (he.trans hq.symm) ⟨v,ve,vq⟩⟩
  · exact ⟨⟨0,0,le_rfl⟩,fun e he ve => False.elim (h ⟨e,he,ve⟩)⟩

#print axioms equal_on_level
#print axioms matching
#print axioms lower_witness
end SharingNimPacking


namespace SharingNimPacking
open Finset

/-- Every vertex sees every color in the unrestricted Schur component.
The earlier same-color edges form a disjoint matching. If a vertex did not
see c, nearly all shifted pairs would meet that matching at a largest entry,
contrary to the half-interval packing inequality. -/
theorem saturated_by {g : Edge → ℕ} (hg : IsGreedy g) (d c : ℕ) :
    ∃ e : Edge, g e=c ∧ d ∈ e.vertices ∧ e.time ≤ 129*(d+c+1) := by
  classical
  let owner := fun v k => Classical.choose (unique_owner hg v k)
  have owns (v k : ℕ) (e : Edge) (col : g e=k) (touch : v ∈ e.vertices) :
      e=owner v k := Classical.choose_spec (unique_owner hg v k) e col touch
  let L : Set ℕ := {z | (owner z c).top=z ∧ 0<(owner z c).lo ∧ g (owner z c)=c}
  let partner := fun z => (owner z c).lo
  have small {z : ℕ} (hz : z ∈ L) : partner z ∉ L ∧ 2*partner z ≤ z := by
    obtain ⟨top,pos,col⟩ := hz
    have ord := (owner z c).ordered
    refine ⟨?_,?_⟩
    · intro hh
      obtain ⟨ht,hp,hg'⟩ := hh
      have eq := owns (partner z) c (owner z c) col (at_lo _)
      rw [← eq] at ht
      change (owner z c).lo+(owner z c).mid=(owner z c).lo at ht
      omega
    · change (owner z c).lo + (owner z c).mid = z at top
      change 2*(owner z c).lo ≤ z
      omega
  have inj : L.InjOn partner := by
    intro z hz w hw eq
    obtain ⟨topz,_,cz⟩ := hz
    obtain ⟨topw,_,cw⟩ := hw
    have h := matching hg (cz.trans cw.symm)
      (p:=owner z c) (e:=owner w c) (by
        refine ⟨partner z,at_lo _,?_⟩
        rw [eq]
        exact at_lo _)
    rw [h] at topz
    omega
  let bag := fun u => (owner u c).vertices ∪ ((owner u c).vertices.image fun v => v-d)
  let smalls := (range (d+1)).biUnion bag
  let lows := (range (c+1)).image fun k => (owner d k).mid
  let skip := range d ∪ lows ∪ smalls
  have card_v (p : Edge) : p.vertices.card ≤ 3 := by
    have h := card_insert_le p.lo ({p.mid,p.top} : Finset ℕ)
    have j := card_le_two (a:=p.mid) (b:=p.top)
    change (insert p.lo ({p.mid,p.top} : Finset ℕ)).card ≤ 3
    omega
  have card_bag (u : ℕ) : (bag u).card ≤ 6 := by
    have h := card_union_le (owner u c).vertices ((owner u c).vertices.image fun v => v-d)
    have j := card_image_le (s:=(owner u c).vertices) (f:=fun v => v-d)
    have b := card_v (owner u c)
    dsimp [bag]
    omega
  have card_sm : smalls.card ≤ 6*(d+1) := by
    calc
      smalls.card ≤ ∑ u ∈ range (d+1), (bag u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ range (d+1), 6 := sum_le_sum fun u _ => card_bag u
      _ = _ := by simp [Nat.mul_comm]
  have card_l : lows.card ≤ c+1 := by
    simpa [lows] using (card_image_le (s:=range (c+1)) (f:=fun k => (owner d k).mid))
  have bound : skip.card ≤ 7*d+c+7 := by
    have h₁ := card_union_le (range d) lows
    have h₂ := card_union_le (range d ∪ lows) smalls
    simp only [card_range] at h₁
    dsimp only [skip]
    omega
  obtain ⟨x,hx,havoid,hxL,hyL⟩ := escape_pairs_below (fun z hz => small (z:=z) hz) inj d skip
  have hx0 : x ∉ range d ∧ x ∉ lows ∧ x ∉ smalls := by
    simpa [skip,not_or,and_assoc] using havoid
  have dx : d≤x := by simpa using hx0.1
  let e : Edge := ⟨d,x,dx⟩
  have major : c < g e := by
    by_contra! low
    have heq := owns d (g e) e rfl (at_lo _)
    apply hx0.2.1
    exact mem_image.mpr ⟨g e,mem_range.mpr (by omega),by rw [←heq]⟩
  obtain ⟨p,time,⟨v,vp,ve⟩,col⟩ := lower_witness hg major
  have ptime : p.time ≤ 129*(d+c+1) := by
    change p.time < d+2*x at time
    omega
  by_contra! none
  have missed : d ∉ p.vertices := fun hd => (by have := none p col hd; omega)
  have big : d < p.lo := by
    by_contra! plow
    have heq := owns p.lo c p col (at_lo _)
    have vmem : v=d ∨ v=x ∨ v=d+x := by simpa [e,Edge.vertices,Edge.top] using ve
    rcases vmem with rfl|rfl|rfl
    · exact missed vp
    · apply hx0.2.2
      apply mem_biUnion.mpr
      refine ⟨p.lo,mem_range.mpr (by omega),?_⟩
      dsimp only [bag]
      exact mem_union_left _ (heq ▸ vp)
    · apply hx0.2.2
      apply mem_biUnion.mpr
      refine ⟨p.lo,mem_range.mpr (by omega),?_⟩
      dsimp only [bag]
      apply mem_union_right
      exact mem_image.mpr ⟨d+x,heq ▸ vp,by omega⟩
  have vmem : v=d ∨ v=x ∨ v=d+x := by simpa [e,Edge.vertices,Edge.top] using ve
  have nt : v ≠ p.top := by
    intro eq
    have heq := owns v c p col vp
    have hL : v ∈ L := by
      change (owner v c).top=v ∧ 0<(owner v c).lo ∧ g (owner v c)=c
      rw [←heq]
      exact ⟨eq.symm,by omega,col⟩
    rcases vmem with rfl|rfl|rfl
    · exact missed vp
    · exact hxL hL
    · exact hyL (by simpa [Nat.add_comm] using hL)
  simp only [Edge.vertices,Finset.mem_insert,Finset.mem_singleton] at vp
  change p.lo+2*p.mid < d+2*x at time
  have ord := p.ordered
  rcases vmem with h|h|h
  · exact missed (h ▸ (by simpa [Edge.vertices] using vp : v ∈ p.vertices))
  · rcases vp with j|j|j <;> omega
  · rcases vp with j|j|j <;> omega

#print axioms saturated_by
end SharingNimPacking


namespace SharingNimPacking

def doubleEdge (d : ℕ) : Edge := ⟨d,d,le_rfl⟩

theorem vertex_time {e : Edge} {v : ℕ} (hv : v ∈ e.vertices) : 3*v ≤ 2*e.time := by
  have h := e.ordered
  simp only [Edge.vertices, Edge.top, Finset.mem_insert, Finset.mem_singleton] at hv
  unfold Edge.time
  rcases hv with rfl|rfl|rfl <;> omega

theorem double_gt_iff {g : Edge → ℕ} (hg : IsGreedy g) (B d : ℕ) :
    B < g (doubleEdge d) ↔
    ∀ c ≤ B, ∃ p : Edge, g p=c ∧ d ∈ p.vertices ∧ p.time<3*d := by
  constructor
  · intro h c hc
    obtain ⟨p,ht,⟨v,hv,he⟩,hcol⟩ := lower_witness hg (show c < g (doubleEdge d) by omega)
    have vt := vertex_time hv
    change p.time < d+2*d at ht
    simp [Edge.vertices,Edge.top,doubleEdge] at he
    have vd : v=d := by rcases he with h|h <;> omega
    exact ⟨p,hcol,vd ▸ hv,by omega⟩
  · intro hits
    by_contra! le
    obtain ⟨p,hp,hv,ht⟩ := hits _ le
    have eq := matching hg hp ⟨d,hv,at_lo (doubleEdge d)⟩
    rw [eq] at ht
    change d+2*d < 3*d at ht
    omega

theorem linear_interior {g : Edge → ℕ} (hg : IsGreedy g) (d x c : ℕ) (dx : d ≤ x)
    (late : 129*(d+c+1)<d+2*x) : c < g ⟨d,x,dx⟩ := by
  by_contra! small
  obtain ⟨p,hp,hv,ht⟩ := saturated_by hg d (g ⟨d,x,dx⟩)
  have eq := matching hg hp ⟨d,hv,at_lo ⟨d,x,dx⟩⟩
  rw [eq] at ht
  change d+2*x ≤ 129*(d+g ⟨d,x,dx⟩+1) at ht
  omega

#print axioms double_gt_iff
#print axioms linear_interior
end SharingNimPacking
