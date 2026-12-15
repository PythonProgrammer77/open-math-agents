import OMAStatements.S_oeis_a286430

/-!
# The minimum volume around a largest island

This proves Colin Barker's quadratic and generating function for Craig Knecht's
A286430, corrects the range of its recurrence, and characterizes every optimal
board labeling and every possible spill height in the registered model.
Source: https://oeis.org/A286430
-/

namespace IslandVolume
open OMA.S_oeis_a286430 Finset
open scoped Pointwise

noncomputable def core (n : ℕ) : Finset Cell := square 2 ((n:ℤ)-2)
noncomputable def moat (n : ℕ) : Finset Cell := inside n \ core n

theorem mem_sq {a b x y : ℤ} :
    (x,y) ∈ square a b ↔ (a ≤ x ∧ x ≤ b) ∧ a ≤ y ∧ y ≤ b := by
  simp only [square, mem_product, mem_Icc]

-- Adapted from weizj99's board inclusion for A286429.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a286429.lean (via LTS Wiki)
theorem inside_board (n : ℕ) : inside n ⊆ board n := by
  rintro ⟨x,y⟩ h
  rw [inside,mem_sq] at h
  rw [board,mem_sq]
  omega

theorem core_inside (n : ℕ) : core n ⊆ inside n := by
  rintro ⟨x,y⟩ h
  rw [core,mem_sq] at h
  rw [inside,mem_sq]
  omega

theorem land_core {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (isle : Island n H h I W) : I ⊆ core n := by
  have interior : halo I ⊆ inside n := by
    intro p hp
    by_cases member : p ∈ I
    · exact isle.landInterior member
    · exact isle.waterInterior (isle.surround (mem_sdiff.mpr ⟨hp,member⟩))
  rintro ⟨x,y⟩ hxy
  have low : (x,y)+((-1,-1) : Cell) ∈ halo I :=
    add_mem_add hxy (by norm_num [mem_sq])
  have high : (x,y)+((1,1) : Cell) ∈ halo I :=
    add_mem_add hxy (by norm_num [mem_sq])
  have hl := interior low
  have hh := interior high
  change (x+(-1),y+(-1)) ∈ inside n at hl
  change (x+1,y+1) ∈ inside n at hh
  rw [inside,mem_sq] at hl hh
  rw [core,mem_sq]
  omega

theorem halo_core {n : ℕ} (hn : 4 ≤ n) : halo (core n) = inside n := by
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hu,⟨s,t⟩,hs,eq⟩ := mem_add.mp h
    rw [core,mem_sq] at hu
    rw [mem_sq] at hs
    obtain ⟨ex,ey⟩ := Prod.mk.inj (show (u+s,v+t)=(x,y) from eq)
    rw [inside,mem_sq]
    omega
  · intro h
    rw [inside,mem_sq] at h
    have clamp (z : ℤ) (hz : 1 ≤ z ∧ z ≤ (n:ℤ)-1) :
        ∃ u : ℤ, (2 ≤ u ∧ u ≤ (n:ℤ)-2) ∧ (-1 ≤ z-u ∧ z-u ≤ 1) := by
      exact ⟨max 2 (min z ((n:ℤ)-2)),by omega⟩
    obtain ⟨u,hu,du⟩ := clamp x h.1
    obtain ⟨v,hv,dv⟩ := clamp y h.2
    apply mem_add.mpr
    refine ⟨(u,v), mem_sq.mpr ⟨hu,hv⟩, (x-u,y-v),mem_sq.mpr ⟨du,dv⟩,?_⟩
    apply Prod.ext <;> change _+(_-_) = _ <;> omega

theorem core_card (n : ℕ) : (core n).card = (n-3)^2 := by
  simp only [core,square,card_product,Int.card_Icc,pow_two]
  congr 1 <;> omega

theorem inside_card (n : ℕ) : (inside n).card = (n-1)^2 := by
  simp only [inside,square,card_product,Int.card_Icc,pow_two]
  congr 1 <;> omega

theorem board_card (n : ℕ) : (board n).card = (n+1)^2 := by
  simp [board,square,Int.card_Icc,pow_two]

theorem moat_card {n : ℕ} (hn : 4 ≤ n) : (moat n).card = 4*(n-2) := by
  rw [moat,card_sdiff_of_subset (core_inside n),inside_card,core_card]
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  rw [show k+4-1=k+3 by omega,show k+4-3=k+1 by omega,show k+4-2=k+2 by omega]
  have eq : (k+3)^2 = (k+1)^2+4*(k+2) := by ring
  omega

theorem moat_forced {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (hn : 4 ≤ n) (isle : Island n H h I W) (full : I = core n) : W = moat n := by
  subst I
  apply Subset.antisymm
  · intro p hp
    refine mem_sdiff.mpr ⟨isle.waterInterior hp,?_⟩
    intro hcore
    have := isle.dry p hcore
    have := isle.wet p hp
    omega
  · have fullHalo := isle.surround
    rw [halo_core hn] at fullHalo
    exact fullHalo

theorem no_small_island {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (isle : Island n H h I W) : 4 ≤ n := by
  obtain ⟨⟨x,y⟩,hp⟩ := isle.land
  have hi := land_core isle hp
  rw [core,mem_sq] at hi
  omega

end IslandVolume

namespace IslandVolume
open OMA.S_oeis_a286430 Finset

private theorem along_line {f : ℤ → Bool} {a b : ℤ} (hb : a ≤ b)
    (agree : ∀ z, a ≤ z → z < b → f z = f (z+1)) : f a = f b := by
  have upto (k : ℕ) (cap : a+(k:ℤ) ≤ b) : f a = f (a+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := ih (by omega)
      have hs := agree (a+k) (by omega) (by omega)
      rw [Nat.cast_succ,← add_assoc]
      exact he.trans hs
  simpa only [show a+((b-a).toNat:ℤ)=b by omega] using upto (b-a).toNat (by omega)

private theorem horizontal {S : Finset Cell} {f : Cell → Bool}
    (agree : ∀ p ∈ S, ∀ q ∈ S, Rook p q → f p = f q)
    {a b y : ℤ} (hab : a ≤ b)
    (inside : ∀ x, a ≤ x → x ≤ b → (x,y) ∈ S) : f (a,y) = f (b,y) := by
  apply along_line (f:=fun x => f (x,y)) hab
  intro x hlo hhi
  exact agree _ (inside _ hlo hhi.le) _ (inside _ (by omega) (by omega))
    (Or.inr ⟨rfl,Or.inl rfl⟩)

private theorem vertical {S : Finset Cell} {f : Cell → Bool}
    (agree : ∀ p ∈ S, ∀ q ∈ S, Rook p q → f p = f q)
    {a b x : ℤ} (hab : a ≤ b)
    (inside : ∀ y, a ≤ y → y ≤ b → (x,y) ∈ S) : f (x,a) = f (x,b) := by
  apply along_line (f:=fun y => f (x,y)) hab
  intro y hlo hhi
  exact agree _ (inside _ hlo hhi.le) _ (inside _ (by omega) (by omega))
    (Or.inl ⟨rfl,Or.inl rfl⟩)

private theorem rook_near (p q : Cell) (hr : Rook p q) : Near p q := by
  rcases hr with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ <;> unfold Near <;> omega

theorem core_linked (n : ℕ) : Linked Near (core n) := by
  intro f hf
  have adj : ∀ p ∈ core n, ∀ q ∈ core n, Rook p q → f p = f q :=
    fun p hp q hq e => hf p hp q hq (rook_near p q e)
  have to_corner (p : Cell) (hp : p ∈ core n) : f (2,2) = f p := by
    obtain ⟨x,y⟩ := p
    rw [core,mem_sq] at hp
    trans f (x,2)
    · apply horizontal adj hp.1.1
      intro i hi hi'
      apply mem_sq.mpr
      omega
    · apply vertical adj hp.2.1
      intro i hi hi'
      apply mem_sq.mpr
      omega
  intro p hp q hq
  exact (to_corner p hp).symm.trans (to_corner q hq)

theorem moat_mem {n : ℕ} {x y : ℤ} :
    (x,y) ∈ moat n ↔ (1 ≤ x ∧ x ≤ (n:ℤ)-1) ∧ (1 ≤ y ∧ y ≤ (n:ℤ)-1) ∧
      (x=1 ∨ y=1 ∨ x=(n:ℤ)-1 ∨ y=(n:ℤ)-1) := by
  rw [moat, mem_sdiff, inside,core,mem_sq,mem_sq]
  omega

theorem moat_linked {n : ℕ} (hn : 4 ≤ n) : Linked Rook (moat n) := by
  intro f agree
  let e : ℤ := (n:ℤ)-1
  have he : 1 ≤ e := by dsimp [e]; omega
  have side (u v : ℤ) (hu : 1 ≤ u ∧ u ≤ e) (hv : 1 ≤ v ∧ v ≤ e)
      (edge : u=1 ∨ v=1 ∨ u=e ∨ v=e) : (u,v) ∈ moat n :=
    moat_mem.mpr ⟨hu,hv,edge⟩
  have flat (y x : ℤ) (hy : y=1 ∨ y=e) (hx : 1 ≤ x ∧ x ≤ e) :
      f (1,y) = f (x,y) := by
    apply horizontal agree hx.1
    intro u hu hu'
    exact side u y ⟨hu,by omega⟩ (by rcases hy with rfl|rfl <;> omega)
      (by rcases hy with rfl|rfl <;> simp)
  have tall (x y : ℤ) (hx : x=1 ∨ x=e) (hy : 1 ≤ y ∧ y ≤ e) :
      f (x,1) = f (x,y) := by
    apply vertical agree hy.1
    intro v hv hv'
    exact side x v (by rcases hx with rfl|rfl <;> omega) ⟨hv,by omega⟩
      (by rcases hx with rfl|rfl <;> simp)
  have all (p : Cell) (hp : p ∈ moat n) : f (1,1) = f p := by
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,h⟩ := moat_mem.mp hp
    change x=1 ∨ y=1 ∨ x=e ∨ y=e at h
    rcases h with rfl | rfl | rfl | rfl
    · exact tall 1 y (Or.inl rfl) hy
    · exact flat 1 x (Or.inl rfl) hx
    · exact (flat 1 e (Or.inl rfl) ⟨he,le_rfl⟩).trans (tall e y (Or.inr rfl) hy)
    · exact (tall 1 e (Or.inl rfl) ⟨he,le_rfl⟩).trans (flat e x (Or.inr rfl) hx)
  intro p hp q hq
  exact (all p hp).symm.trans (all q hq)

end IslandVolume

namespace IslandVolume
open OMA.S_oeis_a286430 Finset

/-- Distinct positive depths minimize total volume precisely when there are no gaps. -/
theorem depth_bound (S : Finset ℕ) (positive : ∀ a ∈ S, 0 < a) :
    S.card*(S.card+1) ≤ 2*∑ a ∈ S, a ∧
    (S.card*(S.card+1) = 2*∑ a ∈ S, a → S = Icc 1 S.card) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S larger ih =>
    have fresh : a ∉ S := fun h => (lt_irrefl a) (larger a h)
    have pos : 0 < a := positive _ (mem_insert_self ..)
    have prev := ih fun x hx => positive x (mem_insert_of_mem hx)
    have sub : S ⊆ Ico 1 a := fun x hx => mem_Ico.mpr
      ⟨positive _ (mem_insert_of_mem hx),larger x hx⟩
    have cap := card_le_card sub
    rw [Nat.card_Ico] at cap
    have gap : S.card+1 ≤ a := by omega
    rw [card_insert_of_notMem fresh, sum_insert fresh]
    constructor
    · nlinarith only [gap,prev.1]
    · intro eq
      have top : a = S.card+1 := by nlinarith only [eq,prev.1,gap]
      have previous : S = Icc 1 S.card := prev.2 (by nlinarith only [top,eq])
      ext x
      rw [mem_insert,previous,mem_Icc,mem_Icc]
      rw [Nat.card_Icc] at *
      omega

theorem sum_depth_interval (k : ℕ) : 2*∑ d ∈ Icc 1 k, d = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have next : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext d
      simp only [mem_Icc,mem_insert]
      omega
    rw [next, sum_insert (by simp)]
    nlinarith only [ih]

noncomputable def depths (h : Cell → ℕ) (H : ℕ) (W : Finset Cell) : Finset ℕ :=
  W.image fun p => H-h p

private theorem depths_inj {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (terrain : Terrain n h) (isle : Island n H h I W) :
    Set.InjOn (fun p => H-h p) (W : Set Cell) := by
  intro p hp q hq eq
  have wp := isle.wet p hp
  have wq := isle.wet q hq
  change H-h p = H-h q at eq
  apply terrain.inj (inside_board n (isle.waterInterior hp)) (inside_board n (isle.waterInterior hq))
  omega

theorem depth_card {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (terrain : Terrain n h) (isle : Island n H h I W) :
    (depths h H W).card = W.card :=
  card_image_of_injOn (depths_inj terrain isle)

theorem depth_sum {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (terrain : Terrain n h) (isle : Island n H h I W) :
    ∑ d ∈ depths h H W, d = volume h H W := by
  change (∑ d ∈ W.image (fun p => H-h p), id d) = ∑ p ∈ W, (H-h p)
  simp only [sum_image (depths_inj terrain isle), id_eq]

theorem volume_bound {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (terrain : Terrain n h) (isle : Island n H h I W) :
    W.card*(W.card+1) ≤ 2*volume h H W ∧
    (W.card*(W.card+1) = 2*volume h H W → depths h H W = Icc 1 W.card) := by
  have positive : ∀ d ∈ depths h H W, 0 < d := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact Nat.sub_pos_of_lt (isle.wet p hp)
  have bound := depth_bound _ positive
  rw [depth_card terrain isle,depth_sum terrain isle] at bound
  exact bound

theorem volume_at_low_level {n : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (terrain : Terrain n h) (isle : Island n (W.card+1) h I W) :
    2*volume h (W.card+1) W = W.card*(W.card+1) := by
  have sub : depths h (W.card+1) W ⊆ Icc 1 W.card := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    have low := (terrain.range p (inside_board n (isle.waterInterior hp))).1
    have wet := isle.wet p hp
    apply mem_Icc.mpr
    omega
  have eq : depths h (W.card+1) W = Icc 1 W.card :=
    eq_of_subset_of_card_le sub (by rw [depth_card terrain isle, Nat.card_Icc]; omega)
  rw [← depth_sum terrain isle,eq,sum_depth_interval]

end IslandVolume

namespace IslandVolume
open OMA.S_oeis_a286430 Finset

-- The finite numbering device is from weizj99's proof for A286429.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a286429.lean (via LTS Wiki)
private noncomputable def rank (S : Finset Cell) (p : Cell) : ℕ :=
  if hp : p ∈ S then ((Fintype.equivFin ↥S) ⟨p,hp⟩).val else 0

private theorem rank_lt (S : Finset Cell) (p : Cell) (hp : p ∈ S) :
    rank S p < S.card := by
  simpa [rank, hp] using ((Fintype.equivFin ↥S) ⟨p,hp⟩).isLt

private theorem rank_inj (S : Finset Cell) {p q : Cell} (hp : p ∈ S) (hq : q ∈ S)
    (eq : rank S p = rank S q) : p = q := by
  simp only [rank, dif_pos hp, dif_pos hq] at eq
  exact congrArg Subtype.val ((Fintype.equivFin ↥S).injective (Fin.ext eq))

def corners (n : ℕ) : Finset Cell := {(0,0), (0,(n:ℤ)), ((n:ℤ),0), ((n:ℤ),(n:ℤ))}

theorem corner_mem {n : ℕ} {x y : ℤ} :
    (x,y) ∈ corners n ↔ (x=0 ∨ x=n) ∧ (y=0 ∨ y=n) := by
  simp [corners, Prod.ext_iff]
  tauto

theorem corners_board (n : ℕ) : corners n ⊆ board n := by
  rintro ⟨x,y⟩ h
  rw [corner_mem] at h
  apply mem_sq.mpr
  omega

theorem corner_far {n : ℕ} {p q : Cell} (hp : p ∈ inside n) (hq : q ∈ corners n) :
    ¬ Rook p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  rw [inside,mem_sq] at hp
  rw [corner_mem] at hq
  simp only [Rook]
  omega

theorem inside_not_corner {n : ℕ} {p : Cell} (hp : p ∈ inside n) : p ∉ corners n := by
  obtain ⟨x,y⟩ := p
  rw [inside,mem_sq] at hp
  rw [corner_mem]
  omega

/-- Place the lowest labels at any chosen corners, then label the water ring, its
boundary spill, and the remaining cells in successive groups. -/
theorem realizes_corners {n : ℕ} (hn : 4 ≤ n) (L : Finset Cell) (hc : L ⊆ corners n)
    (s : Cell) (edge : s ∈ board n \ inside n)
    (adj : ∃ w ∈ moat n, Rook w s) :
    ∃ h : Cell → ℕ, Terrain n h ∧ Island n (L.card+(moat n).card+1) h (core n) (moat n) ∧
      (∀ p ∈ L, h p ≤ L.card) ∧
      (∀ p ∈ moat n, L.card < h p) := by
  classical
  let W := moat n
  let U := board n \ insert s (L ∪ W)
  let H := L.card+W.card+1
  have sb := (mem_sdiff.mp edge).1
  have sn := (mem_sdiff.mp edge).2
  have wi {p : Cell} (hp : p ∈ W) : p ∈ inside n := (mem_sdiff.mp hp).1
  have wd {p : Cell} (hp : p ∈ W) : p ∉ L := fun low => inside_not_corner (wi hp) (hc low)
  have sw : s ∉ W := fun h => sn (wi h)
  obtain ⟨w,hw,neigh⟩ := adj
  have sl : s ∉ L := fun hs => corner_far (wi hw) (hc hs) neigh
  have dis : Disjoint L W := disjoint_left.mpr fun _ hl hw => wd hw hl
  have res : insert s (L ∪ W) ⊆ board n := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hr
    · exact sb
    rcases mem_union.mp hr with hl | hw
    · exact corners_board n (hc hl)
    · exact inside_board n (wi hw)
  have reserved : (insert s (L ∪ W)).card = H := by
    rw [card_insert_of_notMem (by simpa using And.intro sl sw),card_union_of_disjoint dis]
  have sizes : H+U.card = (n+1)^2 := by
    have cap := card_le_card res
    rw [reserved,board_card] at cap
    dsimp only [U]
    rw [card_sdiff_of_subset res,reserved,board_card]
    omega
  let h (p : Cell) := if p ∈ L then 1+rank L p else if p ∈ W then L.card+1+rank W p
    else if p=s then H else H+1+rank U p
  have parts (p : Cell) (hp : p ∈ board n) :
      (p ∈ L ∧ h p = 1+rank L p ∧ rank L p < L.card) ∨
      (p ∈ W ∧ h p = L.card+1+rank W p ∧ rank W p < W.card) ∨
      (p=s ∧ h p=H) ∨ (p ∈ U ∧ h p = H+1+rank U p ∧ rank U p < U.card) := by
    by_cases hl : p ∈ L
    · exact Or.inl ⟨hl,by simp [h,hl],rank_lt _ _ hl⟩
    by_cases hw : p ∈ W
    · exact Or.inr (Or.inl ⟨hw,by simp [h,hl,hw],rank_lt _ _ hw⟩)
    by_cases hs : p=s
    · exact Or.inr (Or.inr (Or.inl ⟨hs,by simp [h,hs,sl,sw]⟩))
    have hu : p ∈ U := by simp [U,hp,hs,hl,hw]
    exact Or.inr (Or.inr (Or.inr ⟨hu,by simp [h,hl,hw,hs],rank_lt _ _ hu⟩))
  have level : H=L.card+W.card+1 := rfl
  have terrain : Terrain n h := by
    constructor
    · intro p hp
      rcases parts p hp with ⟨_,e,b⟩ | ⟨_,e,b⟩ | ⟨_,e⟩ | ⟨_,e,b⟩ <;> omega
    · intro p hp q hq eq
      rcases parts p hp with ⟨a,ap,bp⟩ | ⟨a,ap,bp⟩ | ⟨a,ap⟩ | ⟨a,ap,bp⟩ <;>
        rcases parts q hq with ⟨b,aq,bq⟩ | ⟨b,aq,bq⟩ | ⟨b,aq⟩ | ⟨b,aq,bq⟩ <;>
        first | exact a.trans b.symm | exact rank_inj _ a b (by omega) | omega
  have high {p : Cell} (hl : p ∉ L) (hw : p ∉ W) (hs : p ≠ s) : H < h p := by
    simp only [h,if_neg hl,if_neg hw,if_neg hs]
    omega
  have spillHeight : h s=H := by simp [h,sl,sw]
  have wet {p : Cell} (hp : p ∈ W) : L.card < h p ∧ h p < H := by
    have b := rank_lt _ _ hp
    have e : h p = L.card+1+rank W p := by simp [h,wd hp,hp]
    omega
  refine ⟨h,terrain,?_,?_,fun p hp => (wet hp).1⟩
  · refine ⟨⟨(2,2),mem_sq.mpr (by omega)⟩, core_inside n, fun _ hp => wi hp,
      core_linked n, moat_linked hn, ?_, fun _ hp => (wet hp).2, ?_, ?_, ?_⟩
    · intro p hp
      have hi := core_inside n hp
      exact high (fun hl => inside_not_corner hi (hc hl)) (fun hw => (mem_sdiff.mp hw).2 hp)
        (fun eq => sn (eq ▸ hi))
    · rw [halo_core hn]
      exact Subset.rfl
    · intro p hp q _ near outside
      have low : q ∉ L := fun hq => corner_far (wi hp) (hc hq) near
      by_cases eq : q=s
      · change H ≤ h q
        rw [eq,spillHeight]
      · exact (high low outside eq).le
    · exact ⟨w,hw,s,sb,neigh,spillHeight,s,edge,.refl⟩
  · intro p hp
    simpa [h,hp] using (show 1+rank L p ≤ L.card by have := rank_lt _ _ hp; omega)

theorem left_spill {n : ℕ} (hn : 4 ≤ n) :
    ((0,1) : Cell) ∈ board n \ inside n ∧ ∃ w ∈ moat n, Rook w (0,1) := by
  refine ⟨mem_sdiff.mpr ⟨mem_sq.mpr (by omega),fun hi => ?_⟩,(1,1),moat_mem.mpr (by omega),?_⟩
  · rw [inside,mem_sq] at hi
    omega
  · norm_num [Rook]

theorem realizes {n : ℕ} (hn : 4 ≤ n) :
    ∃ h : Cell → ℕ, Terrain n h ∧ Island n ((moat n).card+1) h (core n) (moat n) := by
  obtain ⟨h,ht,hi,_,_⟩ := realizes_corners hn ∅ (empty_subset _) (0,1) (left_spill hn).1
    (left_spill hn).2
  exact ⟨h,ht,by simpa using hi⟩

end IslandVolume

namespace IslandVolume
open OMA.S_oeis_a286430 Finset

theorem largest_area {n : ℕ} (hn : 4 ≤ n) : largest n = (core n).card := by
  have bound : ∀ v ∈ areas n, v ≤ (core n).card := by
    rintro v (rfl | ⟨h,H,I,W,_,hi,rfl⟩)
    · exact Nat.zero_le _
    · exact card_le_card (land_core hi)
  obtain ⟨h,ht,isle⟩ := realizes hn
  apply le_antisymm
  · exact csSup_le ⟨0,Or.inl rfl⟩ bound
  · exact le_csSup (s:=areas n) ⟨_,bound⟩ (Or.inr ⟨_,_,_,_,ht,isle,rfl⟩)

theorem landscape {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell} (hn : 4 ≤ n)
    (isle : Island n H h I W) (maximal : I.card = largest n) : I = core n ∧ W = moat n := by
  have eq : I = core n := eq_of_subset_of_card_le (land_core isle) (maximal.trans (largest_area hn)).ge
  exact ⟨eq,moat_forced hn isle eq⟩

theorem twice_minimum {n : ℕ} (hn : 4 ≤ n) :
    2*leastWater n = (moat n).card*((moat n).card+1) := by
  obtain ⟨h,ht,hi⟩ := realizes hn
  have witness : volume h ((moat n).card+1) (moat n) ∈ volumes n :=
    ⟨_,_,_,_,ht,hi,(largest_area hn).symm,rfl⟩
  have upper : leastWater n ≤ volume h ((moat n).card+1) (moat n) := Nat.sInf_le witness
  have first := volume_at_low_level ht hi
  have attained : leastWater n ∈ volumes n := Nat.sInf_mem ⟨_,witness⟩
  obtain ⟨h',H',I',W',ht',hi',max',eq'⟩ := attained
  have shape := (landscape hn hi' max').2
  have lower := (volume_bound ht' hi').1
  rw [←eq',shape] at lower
  omega

theorem optimal_depths {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (hn : 4 ≤ n) (ht : Terrain n h) (hi : Island n H h I W) (hm : I.card = largest n) :
    volume h H W = leastWater n ↔ depths h H W = Icc 1 W.card := by
  have shape := (landscape hn hi hm).2
  have min := twice_minimum hn
  rw [←shape] at min
  constructor
  · intro eq
    exact (volume_bound ht hi).2 (eq ▸ min.symm)
  · intro eq
    have value := sum_depth_interval W.card
    rw [←eq,depth_sum ht hi] at value
    omega

theorem small {n : ℕ} (hn : n ≤ 3) : leastWater n = 0 := by
  have empty : volumes n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨h,H,I,W,_,hi,_,_⟩
    have := no_small_island hi
    omega
  simp [leastWater,empty]

theorem explicit_volume (n : ℕ) (hn : 4 ≤ n) :
    (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28 := by
  have value := twice_minimum hn
  rw [moat_card hn] at value
  have eq : (2:ℤ)*(leastWater n:ℤ) = 4*((n-2:ℕ):ℤ)*(4*((n-2:ℕ):ℤ)+1) := by
    exact_mod_cast value
  rw [show ((n-2:ℕ):ℤ)=(n:ℤ)-2 by omega] at eq
  linarith only [eq]

-- The finite-difference and coefficient calculation adapts the template of weizj99
-- for A286429. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a286429.lean (via LTS Wiki)
theorem recurrence {n : ℕ} (hn : 7 ≤ n) :
    (leastWater n : ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3) := by
  have h₀ := explicit_volume n (by omega)
  have h₁ := explicit_volume (n-1) (by omega)
  have h₂ := explicit_volume (n-2) (by omega)
  have h₃ := explicit_volume (n-3) (by omega)
  rw [show ((n-1:ℕ):ℤ)=(n:ℤ)-1 by omega] at h₁
  rw [show ((n-2:ℕ):ℤ)=(n:ℤ)-2 by omega] at h₂
  rw [show ((n-3:ℕ):ℤ)=(n:ℤ)-3 by omega] at h₃
  nlinarith only [h₀,h₁,h₂,h₃]

theorem recurrence_iff (n : ℕ) (hn : 2 < n) :
    ((leastWater n : ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3))
      ↔ n=3 ∨ 7 ≤ n := by
  by_cases large : 7 ≤ n
  · exact iff_of_true (recurrence large) (Or.inr large)
  have h₀ := small (n:=0) (by decide)
  have h₁ := small (n:=1) (by decide)
  have h₂ := small (n:=2) (by decide)
  have h₃ := small (n:=3) (by decide)
  have h₄ := explicit_volume 4 (by decide)
  have h₅ := explicit_volume 5 (by decide)
  have h₆ := explicit_volume 6 (by decide)
  norm_num at h₄ h₅ h₆
  interval_cases n <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

open PowerSeries

theorem series_formula : series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2) := by
  have h₀ := small (n:=0) (by decide)
  have h₁ := small (n:=1) (by decide)
  have h₂ := small (n:=2) (by decide)
  have h₃ := small (n:=3) (by decide)
  have h₄ := explicit_volume 4 (by decide)
  have h₅ := explicit_volume 5 (by decide)
  have h₆ := explicit_volume 6 (by decide)
  norm_num at h₄ h₅ h₆
  have lhs (f : Series) : f*(1-X)^3 = f - 3 • (f*X^1) + 3 • (f*X^2) - f*X^3 := by
    simp only [nsmul_eq_mul]
    ring
  have rhs : (2*X^4*(18-15*X+5*X^2) : Series) = 36 • X^4 - 30 • X^5 + 10 • X^6 := by
    simp only [nsmul_eq_mul]
    ring
  rw [lhs,rhs]
  apply PowerSeries.ext
  intro m
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,series,coeff_mk]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  by_cases hm : m ≤ 6
  · interval_cases m <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  · have recur := recurrence (n:=m) (by omega)
    split_ifs <;> omega

end IslandVolume

namespace IslandVolume
open OMA.S_oeis_a286430 Finset

theorem corners_card {n : ℕ} (hn : 4 ≤ n) : (corners n).card = 4 := by
  have pos : (n:ℤ) ≠ 0 := by omega
  simp [corners,Ne.symm pos]

/-- Every noncorner cell on the boundary touches the forced water ring. -/
theorem touches_moat {n : ℕ} (hn : 4 ≤ n) {p : Cell}
    (he : p ∈ board n \ inside n) (hc : p ∉ corners n) : ∃ w ∈ moat n, Rook w p := by
  obtain ⟨x,y⟩ := p
  rcases mem_sdiff.mp he with ⟨board',out⟩
  rw [board,mem_sq] at board'
  rw [inside,mem_sq] at out
  rw [corner_mem] at hc
  by_cases hx : x=0
  · refine ⟨(1,y),moat_mem.mpr (by omega),Or.inr ⟨rfl,Or.inr (by omega)⟩⟩
  by_cases hx' : x=n
  · refine ⟨((n:ℤ)-1,y),moat_mem.mpr (by omega),Or.inr ⟨rfl,Or.inl (by omega)⟩⟩
  by_cases hy : y=0
  · refine ⟨(x,1),moat_mem.mpr (by omega),Or.inl ⟨rfl,Or.inr (by omega)⟩⟩
  · exact ⟨(x,(n:ℤ)-1),moat_mem.mpr (by omega),Or.inl ⟨rfl,Or.inl (by omega)⟩⟩

theorem labels_complete {n : ℕ} {h : Cell → ℕ} (ht : Terrain n h) :
    (board n).image h = Icc 1 ((n+1)^2) := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr (ht.range p hp)
  · rw [card_image_of_injOn ht.inj,Nat.card_Icc,board_card]
    omega

theorem low_labels_on_corners {n H : ℕ} {h : Cell → ℕ} (hn : 4 ≤ n)
    (ht : Terrain n h) (hi : Island n H h (core n) (moat n))
    (optimal : volume h H (moat n) = leastWater n) :
    Icc 1 (H-((moat n).card+1)) ⊆ (corners n).image h := by
  have exactDepths := (optimal_depths hn ht hi (largest_area hn).symm).mp optimal
  have spill := hi.spill
  obtain ⟨w,hw,s,hs,_,eq,_⟩ := spill
  have cap := (ht.range s hs).2
  intro j hj
  have range := mem_Icc.mp hj
  have onBoard : j ∈ (board n).image h := by
    rw [labels_complete ht]
    apply mem_Icc.mpr
    omega
  obtain ⟨p,hp,rfl⟩ := mem_image.mp onBoard
  apply mem_image_of_mem
  by_contra outside
  have nonwater : p ∉ moat n := by
    intro wet
    have d : H-h p ∈ depths h H (moat n) := mem_image_of_mem _ wet
    rw [exactDepths] at d
    have := (mem_Icc.mp d).2
    omega
  have onEdge : p ∈ board n \ inside n := by
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro inside'
    by_cases land : p ∈ core n
    · have := hi.dry p land
      omega
    · exact nonwater (mem_sdiff.mpr ⟨inside',land⟩)
  obtain ⟨u,hu,near⟩ := touches_moat hn onEdge outside
  have := hi.bank u hu p hp near nonwater
  omega

def OptimalSpill (n H : ℕ) : Prop := ∃ h I W,
  Terrain n h ∧ Island n H h I W ∧ I.card=largest n ∧ volume h H W=leastWater n

/-- On every optimal board the spill lies between k+1 and k+5, and each of the
five levels is attained, where k is the number of cells in the water ring. -/
theorem optimal_spill_iff (n H : ℕ) (hn : 4 ≤ n) :
    OptimalSpill n H ↔ (moat n).card+1 ≤ H ∧ H ≤ (moat n).card+5 := by
  constructor
  · rintro ⟨h,I,W,ht,hi,hm,hv⟩
    obtain ⟨shape,water⟩ := landscape hn hi hm
    subst I
    subst W
    have intervals := (optimal_depths hn ht hi hm).mp hv
    have positive : 1 ≤ (moat n).card := by rw [moat_card hn]; omega
    have largestDepth : (moat n).card ∈ depths h H (moat n) := by
      rw [intervals]
      exact mem_Icc.mpr ⟨positive,le_rfl⟩
    obtain ⟨p,hp,eq⟩ := mem_image.mp largestDepth
    have low := (ht.range p (inside_board n (hi.waterInterior hp))).1
    have wet := hi.wet p hp
    have cornersOnly := card_le_card (low_labels_on_corners hn ht hi hv)
    have cnt := card_image_le (s:=corners n) (f:=h)
    rw [corners_card hn] at cnt
    rw [Nat.card_Icc] at cornersOnly
    change H-h p = (moat n).card at eq
    omega
  · rintro ⟨lower,upper⟩
    let t := H-((moat n).card+1)
    have size : t ≤ (corners n).card := by rw [corners_card hn]; dsimp [t]; omega
    obtain ⟨L,hc,card⟩ := exists_subset_card_eq size
    have level : L.card+(moat n).card+1=H := by rw [card]; dsimp [t]; omega
    obtain ⟨h,ht,hi,_,wet⟩ := realizes_corners hn L hc (0,1) (left_spill hn).1 (left_spill hn).2
    rw [level] at hi
    refine ⟨h,_,_,ht,hi,(largest_area hn).symm,(optimal_depths hn ht hi (largest_area hn).symm).mpr ?_⟩
    apply eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      have w₁ := wet p hp
      have w₂ := hi.wet p hp
      apply mem_Icc.mpr
      omega
    · rw [depth_card ht hi,Nat.card_Icc]
      omega

end IslandVolume

namespace IslandVolume
open OMA.S_oeis_a286430 Finset

/-- At offset t the ring gets the next k labels after t, the spill gets the
next one, and only corner cells can have labels at most t. -/
def LabelPattern (n t : ℕ) (h : Cell → ℕ) : Prop :=
  ∃ s ∈ board n \ inside n, s ∉ corners n ∧ h s = t+(moat n).card+1 ∧
    (moat n).image h = Icc (t+1) (t+(moat n).card) ∧
    ∀ p ∈ board n, h p ≤ t → p ∈ corners n

theorem optimal_labeling_iff (n t : ℕ) (hn : 4 ≤ n) (h : Cell → ℕ) (ht : Terrain n h) :
    (∃ I W, Island n (t+(moat n).card+1) h I W ∧ I.card=largest n ∧
      volume h (t+(moat n).card+1) W = leastWater n) ↔ LabelPattern n t h := by
  let W := moat n
  let k := W.card
  let H := t+k+1
  have wi {p : Cell} (hw : p ∈ W) : p ∈ inside n := (mem_sdiff.mp hw).1
  have wb {p : Cell} (hw : p ∈ W) : p ∈ board n := inside_board n (wi hw)
  have kdef : W.card = k := rfl
  have lev : H=t+k+1 := rfl
  constructor
  · rintro ⟨I,V,isle,maximal,optimal⟩
    obtain ⟨il,vl⟩ := landscape hn isle maximal
    subst I
    subst V
    have flat := (optimal_depths hn ht isle maximal).mp optimal
    obtain ⟨w,hw,s,sb,near,spill,drain⟩ := isle.spill
    change h s=H at spill
    have side : s ∉ inside n := by
      intro hi
      by_cases land : s ∈ core n
      · have dry := isle.dry s land
        change H < h s at dry
        omega
      · have wet := isle.wet s (mem_sdiff.mpr ⟨hi,land⟩)
        change h s < H at wet
        omega
    refine ⟨s,mem_sdiff.mpr ⟨sb,side⟩,fun hs => corner_far (wi hw) hs near,spill,?_,?_⟩
    · apply eq_of_subset_of_card_le
      · rintro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        have depth : H-h p ∈ depths h H W := mem_image_of_mem _ hp
        change depths h H W = Icc 1 k at flat
        rw [flat] at depth
        have := mem_Icc.mp depth
        change h p ∈ Icc (t+1) (t+k)
        apply mem_Icc.mpr
        omega
      · have inj : Set.InjOn h (W : Set Cell) := fun _ hp _ hq => ht.inj (wb hp) (wb hq)
        change (Icc (t+1) (t+k)).card ≤ (W.image h).card
        rw [card_image_of_injOn inj,Nat.card_Icc]
        omega
    · intro p hp low
      have subset := low_labels_on_corners hn ht isle optimal
      have j : h p ∈ Icc 1 (H-(k+1)) := mem_Icc.mpr ⟨(ht.range p hp).1,by omega⟩
      obtain ⟨q,hq,eq⟩ := mem_image.mp (subset j)
      exact ht.inj (corners_board n hq) hp eq ▸ hq
  · rintro ⟨s,edge,nc,spill,ringLabels,cornersOnly⟩
    change h s=H at spill
    change W.image h = Icc (t+1) (t+k) at ringLabels
    have sb := (mem_sdiff.mp edge).1
    have sn := (mem_sdiff.mp edge).2
    have ring {p : Cell} (hp : p ∈ W) : t+1 ≤ h p ∧ h p ≤ t+k := by
      exact mem_Icc.mp (ringLabels ▸ mem_image_of_mem h hp)
    have above {p : Cell} (hp : p ∈ board n) (hw : p ∉ W) (hc : p ∉ corners n) : H ≤ h p := by
      by_contra! less
      have low : t < h p := by
        by_contra! l
        exact hc (cornersOnly p hp l)
      have inRange : h p ∈ W.image h := by
        rw [ringLabels]
        exact mem_Icc.mpr ⟨low,by omega⟩
      obtain ⟨q,hq,eq⟩ := mem_image.mp inRange
      have same := ht.inj (wb hq) hp eq
      exact hw (same ▸ hq)
    have isle : Island n H h (core n) W := by
      refine ⟨⟨(2,2),mem_sq.mpr (by omega)⟩,core_inside n,fun _ hp => wi hp,core_linked n,
        moat_linked hn,?_,?_,?_,?_,?_⟩
      · intro p hp
        have hi := core_inside n hp
        have hb := inside_board n hi
        have he : H ≤ h p := above hb (fun hw => (mem_sdiff.mp hw).2 hp) (inside_not_corner hi)
        have ne : h p ≠ H := fun eq => sn ((ht.inj hb sb (eq.trans spill.symm)) ▸ hi)
        omega
      · intro p hp
        have := ring hp
        omega
      · rw [halo_core hn]
        exact Subset.rfl
      · intro p hp q hq adj hout
        exact above hq hout (fun hc => corner_far (wi hp) hc adj)
      · obtain ⟨w,hw,adj⟩ := touches_moat hn edge nc
        exact ⟨w,hw,s,sb,adj,spill,s,edge,.refl⟩
    refine ⟨_,_,isle,(largest_area hn).symm,(optimal_depths hn ht isle (largest_area hn).symm).mpr ?_⟩
    apply eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      have := ring hp
      apply mem_Icc.mpr
      omega
    · rw [depth_card ht isle,Nat.card_Icc]
      omega

end IslandVolume
