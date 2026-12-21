import OMAReductions.R_Erdos100_erdos_100_variants_strong_R4

-- Reduction Erdos100.erdos_100.variants.strong.R4.H3.R1 of step Erdos100.erdos_100.variants.strong.R4.H3
-- Credit: @PythonProgrammer77

/-
# Geometric bounds without a spectrum hypothesis

Every sequence of counterexamples with n tending to infinity must have maximum
line occupancy o(n). The key step is an overlap bound on two lists of distances
to the same line, using the hyperbola traced by the two horizontal offsets.
This reduces a positive proportion on a line to boundedly many parallel rows.
A separate induction on the row count controls the horizontal span.

An occupancy estimate also gives the eventual sharp result on orthogonal grids
with at least seven tenths of their intersections occupied. A separate bound
for separated columns needs no common heights. These are local estimates
that can be applied to subsets of a putative counterexample. The local_rows
theorem allows arbitrarily many rows when each short projected interval
meets at most two, with sufficiently large spacing between rows.

The sharp bound holds in any strip of width W with 4096 W² ≤ n for n ≥ 1024.
It also holds with a segment of length at most 1 + 10^(-13)/n² for n ≥ 100000.
A near-unit segment puts the set in the union of a very narrow strip and the
exact bisector. A second such segment away from the center cannot see both
a distant strip point and a high bisector point. Thus the horizontal part
is almost two-spaced. Pinned distances to a distant strip point save a fixed
fraction in the vertical count. These theorems apply for every spectrum size.
-/
namespace OMA.R_Erdos100_erdos_100_variants_strong_R4_H3_R1
open scoped EuclideanGeometry RealInnerProductSpace
open Metric Finset Erdos100

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330512 (@PythonProgrammer77)
lemma interval {α : Type*} (S : Finset α) (f : α → ℝ) {r : ℝ} (_hr : 0 < r)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ |f p - f q|)
    (l u : ℝ) (hu : l ≤ u+r) (inside : ∀ p ∈ S, l ≤ f p ∧ f p ≤ u) :
    r * S.card ≤ u-l+r := by
  classical
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|ne
    · subst S; simp only [card_empty,Nat.cast_zero,mul_zero]; linarith
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image f ne
    have sub := erase_ssubset hp
    have hstep := ih (S.erase p) sub
      (fun x hx y hy hxy => sep x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
      (f p+r) (by linarith [(inside p hp).2]) (by
        intro q hq
        obtain ⟨ne',hqs⟩ := mem_erase.mp hq
        have hs := sep q hqs p hp ne'
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin q hqs))] at hs
        exact ⟨by linarith,(inside q hqs).2⟩)
    rw [card_erase_of_mem hp, Nat.cast_sub (card_pos.mpr ne), Nat.cast_one] at hstep
    linarith [(inside p hp).1]

lemma pack {α : Type*} (S : Finset α) (f : α → ℝ) {r B : ℝ} (hr : 0 < r) (hb : 0 ≤ B)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ |f p - f q|)
    (span : ∀ p ∈ S, ∀ q ∈ S, |f p - f q| ≤ B) :
    r * S.card ≤ B+r := by
  rcases S.eq_empty_or_nonempty with he|ne
  · subst S; simp only [card_empty,Nat.cast_zero,mul_zero]; linarith
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image f ne
  have hi := interval S f hr sep (f p) (f p+B) (by linarith) (by
    intro q hq
    exact ⟨hmin q hq,by linarith [(abs_le.mp (span q hq p hp)).2]⟩)
  linarith

lemma positive_gap {A : Finset ℝ²} (s : DistancesSeparated A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) : 1 ≤ dist p q := by
  have h := s p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr ne)
  simpa only [dist_self,sub_zero,abs_of_nonneg dist_nonneg] using h

lemma coords {A S : Finset ℝ²} (ncol : ¬ Collinear ℝ (A : Set ℝ²))
    (col : Collinear ℝ (S : Set ℝ²)) (hs : 1 < S.card) :
    ∃ w ∈ A, ∃ X : ℝ² → ℝ, ∃ c : ℝ, 0 < c ∧
    (∀ p ∈ S, dist p w ^ 2 = X p ^ 2+c) ∧
    (∀ p ∈ S, ∀ q ∈ S, dist p q = |X p-X q|) := by
  classical
  obtain ⟨z,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  have vn : v ≠ 0 := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hs
    obtain ⟨t,ht⟩ := hv x hx
    obtain ⟨u,hu⟩ := hv y hy
    intro vz
    exact ne (by rw [ht,hu,vz,smul_zero,smul_zero])
  let e := ‖v‖⁻¹ • v
  have en : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr vn)
  have cover : ∀ p ∈ S, ∃ t : ℝ, p=t • e+z := by
    intro p hp
    obtain ⟨t,ht⟩ := hv p hp
    refine ⟨t*‖v‖,?_⟩
    rw [ht,vadd_eq_add,show e=‖v‖⁻¹ • v from rfl,smul_smul,mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr vn),mul_one]
  choose! f hf using cover
  obtain ⟨w,hw,out⟩ : ∃ w ∈ A, ∀ t : ℝ, w ≠ t • e+z := by
    by_contra! bad
    apply ncol
    exact (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨z,e,bad⟩
  let u := w-z
  let r : ℝ := ⟪e,u⟫
  have cp : 0 < ‖u‖^2-r^2 := by
    have ne : r • e - u ≠ 0 := by
      intro h
      have he : r • e = w-z := sub_eq_zero.mp h
      exact out r (by rw [he]; abel)
    have h := sq_pos_of_pos (norm_pos_iff.mpr ne)
    rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,en,mul_one,sq_abs] at h
    dsimp [r] at h ⊢
    linarith
  refine ⟨w,hw,fun p => f p-r, ‖u‖^2-r^2,cp,?_,?_⟩
  · intro p hp
    rw [dist_eq_norm,show p-w=f p • e-u by unfold u; nth_rw 1 [hf p hp]; abel,
      norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,en,mul_one,sq_abs]
    dsimp [r]; ring
  · intro p hp q hq
    have diff : p-q=(f p-f q) • e := by
      rw [sub_smul]
      linear_combination (norm := abel) (hf p hp) - (hf q hq)
    rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,en,mul_one]
    congr 1
    ring

lemma contraction {x y a b c : ℝ} (hc : 0 < c)
    (ha : a^2=x^2+c) (hb : b^2=y^2+c) (an : 0 ≤ a) (bn : 0 ≤ b)
    (h : 0 < |x-y|) : |a-b| < |x-y| := by
  have ax := (sq_lt_sq₀ (abs_nonneg x) an).mp (by rw [sq_abs]; linarith)
  have by' := (sq_lt_sq₀ (abs_nonneg y) bn).mp (by rw [sq_abs]; linarith)
  have hs : |x+y| < a+b := (abs_add_le x y).trans_lt (by linarith)
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ a+b)
  have eq : |a-b| * (a+b) = |x-y| * |x+y| := by
    rw [← abs_of_nonneg (show 0 ≤ a+b by linarith),← abs_mul,← abs_mul]
    congr 1
    linarith
  rw [eq]
  exact mul_lt_mul_of_pos_left hs h

lemma abs_inj {x y : ℝ} (h : x^2=y^2) (same : x < 0 ↔ y < 0) : x=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · exact e
  · grind


lemma widening {x y : ℝ} (s : 1 ≤ |x-y|) (same : (x < 0 ↔ y < 0) → 2 ≤ |x-y|) :
    let f := fun t : ℝ => if t < 0 then t-1/2 else t+1/2
    2 ≤ |f x - f y| ∧ |f x - f y| ≤ |x-y|+1 := by
  intro f
  unfold f
  split_ifs <;> rw [le_abs,abs_le] <;> grind

lemma finite_spectrum (A : Finset ℝ²) :
    {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.Finite := by
  apply ((A.finite_toSet.prod A.finite_toSet).image (fun z => dist z.1 z.2)).subset
  rintro d ⟨p,hp,q,hq,_,rfl⟩
  exact ⟨(p,q),⟨hp,hq⟩,rfl⟩

set_option maxHeartbeats 1400000 in
theorem line_bound {A S : Finset ℝ²} (sub : S ⊆ A) (s : DistancesSeparated A)
    (ncol : ¬ Collinear ℝ (A : Set ℝ²)) (col : Collinear ℝ (S : Set ℝ²)) :
    6*(S.card : ℝ) ≤ diam (A : Set ℝ²) +
      4*({d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard : ℝ)+7 := by
  classical
  let D := diam (A : Set ℝ²)
  have dpos : 0 ≤ D := diam_nonneg
  let E := {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}
  change 6*(S.card : ℝ) ≤ D+4*(E.ncard : ℝ)+7
  by_cases hs : 1 < S.card
  case neg =>
    have lim : (S.card : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hs
    linarith [Nat.cast_nonneg (α:=ℝ) E.ncard]
  obtain ⟨w,hw,X,c,hc,sq,line⟩ := coords ncol col hs
  have xi (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ S) (eq : X p=X q) : p=q := by
    exact dist_eq_zero.mp (by rw [line p hp q hq,eq,sub_self,abs_zero])
  let f := fun p => dist p w
  obtain ⟨e,he,emin⟩ := S.exists_min_image X (card_pos.mp (by omega))
  let g := fun p => dist p e
  have ge (p : ℝ²) (hp : p ∈ S) : g p = X p-X e := by
    exact (line p hp e he).trans (abs_of_nonneg (sub_nonneg.mpr (emin p hp)))
  let F := S.image g
  have fsize : F.card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq eq
    rw [ge p hp,ge q hq] at eq
    exact xi p hp q hq (by linarith)
  let G := S.filter (fun p => f p ∈ F)
  let T := S.filter (fun p => f p ∉ F)
  have counts : G.card + T.card = S.card := card_filter_add_card_filter_not _
  have inj (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ S)
      (h : f p=f q) (sides : X p < 0 ↔ X q < 0) : p=q := by
    have hh := sq p hp
    unfold f at h
    rw [h,sq q hq] at hh
    exact xi p hp q hq (abs_inj (by linarith) sides)
  let B := T.image f
  have cb : T.card ≤ B.card*2 := by
    let code := fun p => (f p,decide (X p < 0))
    have into : Set.MapsTo code (T : Set ℝ²) (↑(B ×ˢ (univ : Finset Bool))) := by
      intro p hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    have one : Set.InjOn code (T : Set ℝ²) := by
      intro p hp q hq eq
      change (f p,decide (X p < 0)) = (f q,decide (X q < 0)) at eq
      simp only [Prod.mk.injEq,decide_eq_decide] at eq
      exact inj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 eq.1 eq.2
    simpa using card_le_card_of_injOn code into one
  have dis : Disjoint F B := by
    rw [Finset.disjoint_left]
    intro r hr hB
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hp).2 hr
  have union : F ∪ B ⊆ insert (0:ℝ) (finite_spectrum A).toFinset := by
    have add (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) :
        dist p q ∈ insert (0:ℝ) (finite_spectrum A).toFinset := by
      by_cases same : p=q
      · rw [same,dist_self]; exact mem_insert_self _ _
      apply mem_insert_of_mem
      rw [Set.Finite.mem_toFinset]
      exact ⟨p,hp,q,hq,same,rfl⟩
    intro r hr
    rcases mem_union.mp hr with a|b
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      exact add p (sub hp) e (sub he)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp b
      exact add p (sub (mem_filter.mp hp).1) w hw
  have budget : S.card+B.card ≤ E.ncard+1 := by
    have h := (card_le_card union).trans (card_insert_le _ _)
    rw [card_union_of_disjoint dis,fsize] at h
    rw [Set.ncard_eq_toFinset_card E (finite_spectrum A)]
    exact h
  have missing : (T.card : ℝ)+2*S.card ≤ 2*(E.ncard : ℝ)+2 := by
    exact_mod_cast (show T.card + 2*S.card ≤ 2*E.ncard+2 by omega)
  have coordinate (p : ℝ²) (hp : p ∈ G) (q : ℝ²) (hq : q ∈ G) :
      ∃ x ∈ A, ∃ y ∈ A, dist x y = |f p-f q| := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_filter.mp hp).2
    obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_filter.mp hq).2
    exact ⟨x,sub hx,y,sub hy,by rw [line x hx y hy,← ex,← ey,ge x hx,ge y hy]; ring_nf⟩
  let W := fun p => if X p < 0 then X p-1/2 else X p+1/2
  have pair (p : ℝ²) (hp : p ∈ G) (q : ℝ²) (hq : q ∈ G) (ne : p ≠ q) :
      2 ≤ |W p-W q| ∧ |W p-W q| ≤ D+1 := by
    have ps : p ∈ S := (mem_filter.mp hp).1
    have qs : q ∈ S := (mem_filter.mp hq).1
    have dl := line p ps q qs
    have pos : 1 ≤ |X p-X q| := dl ▸ positive_gap s (sub ps) (sub qs) ne
    have up : |X p-X q| ≤ D := dl ▸ dist_le_diam_of_mem A.finite_toSet.isBounded
      (show p ∈ (A : Set ℝ²) from sub ps) (sub qs)
    have same (side : X p < 0 ↔ X q < 0) : 2 ≤ |X p-X q| := by
      have e : f p ≠ f q := fun h => ne (inj p ps q qs h side)
      have gap : 1 ≤ |f p-f q| := s p w q w (sub ps) hw (sub qs) hw e
      have lt : |f p-f q| < |X p-X q| :=
        contraction hc (sq p ps) (sq q qs) dist_nonneg dist_nonneg (by linarith)
      obtain ⟨x,hx,y,hy,ex⟩ := coordinate p hp q hq
      have diff := s p q x y (sub ps) (sub qs) hx hy (by rw [dl,ex]; exact lt.ne')
      rw [dl,ex,abs_of_pos (sub_pos.mpr lt)] at diff
      linarith
    have hh := widening pos same
    exact ⟨hh.1,hh.2.trans (by linarith)⟩
  have thick := pack G W (by norm_num : (0:ℝ)<2) (by linarith : 0 ≤ D+1)
    (fun p hp q hq ne => (pair p hp q hq ne).1) (by
      intro p hp q hq
      by_cases heq : p=q
      · rw [heq,sub_self,abs_zero]; linarith
      exact (pair p hp q hq heq).2)
  have cg : (G.card : ℝ)+T.card=S.card := by exact_mod_cast counts
  linarith


/-- Explicit corollary. A line covering five sixths of a separated set
forces the strong bound, without an asymptotic threshold. -/
theorem dense_line {A S : Finset ℝ²} (sub : S ⊆ A) (s : DistancesSeparated A)
    (col : Collinear ℝ (S : Set ℝ²)) (large : 5*A.card ≤ 6*S.card+2) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  let D := diam (A : Set ℝ²)
  have dn : 0 ≤ D := diam_nonneg
  have top (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  change (A.card : ℝ)-1 ≤ D
  by_cases all : Collinear ℝ (A : Set ℝ²)
  · obtain ⟨z,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp all
    choose! t ht using h
    let f := fun p => t p * ‖v‖
    have eq (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : dist p q = |f p-f q| := by
      have subeq : p-q = (t p-t q) • v := by
        have h1 := ht p hp
        have h2 := ht q hq
        rw [vadd_eq_add] at h1 h2
        rw [sub_smul]
        linear_combination (norm := abel) h1 - h2
      unfold f
      rw [dist_eq_norm,subeq,norm_smul,Real.norm_eq_abs,← sub_mul,abs_mul,
        abs_of_nonneg (norm_nonneg _)]
    have card := pack A f (by norm_num : (0:ℝ)<1) dn
      (fun p hp q hq ne => (positive_gap s hp hq ne).trans_eq (eq p hp q hq))
      (fun p hp q hq => (eq p hp q hq).symm.trans_le (top p hp q hq))
    linarith
  let F := (finite_spectrum A).toFinset
  have ub : (F.card : ℝ) ≤ D := by
    have bound := interval F id (r:=1) (by norm_num) (by
      intro x hx y hy ne
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p,hp,q,hq,_,rfl⟩ := hx
      obtain ⟨u,hu,v,hv,_,rfl⟩ := hy
      exact s p q u v hp hq hu hv ne) 1 D (by linarith) (by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        obtain ⟨p,hp,q,hq,ne,rfl⟩ := hx
        exact ⟨positive_gap s hp hq ne,top p hp q hq⟩)
    linarith
  have h := line_bound sub s all col
  rw [Set.ncard_eq_toFinset_card _ (finite_spectrum A)] at h
  change 6*(S.card : ℝ) ≤ D+4*(F.card : ℝ)+7 at h
  by_contra! bad
  have k : F.card+1 < A.card := by
    exact_mod_cast (show (F.card : ℝ)+1 < A.card by linarith)
  have kk : (F.card : ℝ)+2 ≤ A.card := by
    exact_mod_cast (show F.card+2 ≤ A.card by omega)
  have ll : 5*(A.card : ℝ) ≤ 6*S.card+2 := by exact_mod_cast large
  linarith

lemma bisector_line (x y : ℝ²) (hne : x ≠ y) :
    Collinear ℝ {p : ℝ² | dist p x = dist p y} := by
  let a := y 0 - x 0
  let b := y 1 - x 1
  let z : ℝ² := !₂[(x 0+y 0)/2,(x 1+y 1)/2]
  let v : ℝ² := !₂[b,-a]
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨z,v,?_⟩
  intro p hp
  change dist p x = dist p y at hp
  have sq (q : ℝ²) : dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have he : (p 0-z 0)*a + (p 1-z 1)*b = 0 := by
    have h := sq x
    rw [hp,sq y] at h
    simp [a,b,z]
    linarith
  have va : v 0=b := by simp [v]
  have vb : v 1= -a := by simp [v]
  by_cases ha : a=0
  · have hb : b ≠ 0 := by
      intro h
      apply hne
      apply PiLp.ext
      intro i
      fin_cases i
      · exact (sub_eq_zero.mp ha).symm
      · exact (sub_eq_zero.mp h).symm
    rw [ha,mul_zero,zero_add] at he
    have py := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hb)
    refine ⟨(p 0-z 0)/b, ?_⟩
    rw [vadd_eq_add]
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = (p 0-z 0)/b * v 0 + z 0
      rw [va,div_mul_cancel₀ _ hb]; ring
    · change p 1 = (p 0-z 0)/b * v 1 + z 1
      rw [vb,ha,py]; ring
  · refine ⟨(z 1-p 1)/a, ?_⟩
    rw [vadd_eq_add]
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = (z 1-p 1)/a * v 0 + z 0
      rw [va]; field_simp; linarith
    · change p 1 = (z 1-p 1)/a * v 1 + z 1
      rw [vb]; field_simp; ring
lemma sqdist (p q : ℝ²) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]


/-- Approximating a long distance by its horizontal projection in a strip. -/
lemma box_projection {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {p q : ℝ²} {b W : ℝ} (yp : b ≤ Y p ∧ Y p ≤ b+W) (yq : b ≤ Y q ∧ Y q ≤ b+W)
    (far : 2*W^2 ≤ |X p-X q|) :
    |X p-X q| ≤ dist p q ∧ dist p q < |X p-X q|+1/4 := by
  have he : dist p q ^ 2 = |X p-X q|^2 + (Y p-Y q)^2 := by
    rw [sq_abs]; exact xy p q
  have v : (Y p-Y q)^2 ≤ W^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ W-(Y p-Y q) by linarith)
      (show 0 ≤ W+(Y p-Y q) by linarith)]
  have h0 := dist_nonneg (x:=p) (y:=q)
  have h1 := abs_nonneg (X p-X q)
  constructor
  · nlinarith only [he,h0,h1,sq_nonneg (Y p-Y q)]
  · nlinarith only [he,h0,h1,v,far]

lemma box_witness {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {b W : ℝ} (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W)
    {p q z : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hz : z ∈ A)
    (small : |X p-X q| ≤ 1/2) (far : 2*W^2+1/2 ≤ |X p-X z|) :
    dist p z = dist q z := by
  have t := abs_sub_abs_le_abs_sub (X p-X z) (X q-X z)
  have u := abs_sub_abs_le_abs_sub (X q-X z) (X p-X z)
  rw [sub_sub_sub_cancel_right] at t u
  rw [abs_sub_comm (X q) (X p)] at u
  have h := box_projection xy (ys p hp) (ys z hz) (by linarith)
  have g := box_projection xy (ys q hq) (ys z hz) (by linarith)
  by_contra ne
  have gap := s p z q z hp hz hq hz ne
  exact (not_lt.mpr gap) (abs_lt.mpr (by constructor <;> linarith))

lemma box_bins {A : Finset ℝ²} (X : ℝ² → ℝ) {l L : ℝ} (hL : 0 ≤ L)
    (xs : ∀ p ∈ A, l ≤ X p ∧ X p ≤ l+L)
    (few : ∀ p ∈ A, ∀ q ∈ A, ∀ z ∈ A, p ≠ q → p ≠ z → q ≠ z →
      |X p-X q| ≤ 1/2 → |X p-X z| ≤ 1/2 → |X q-X z| ≤ 1/2 → False) :
    (A.card : ℝ) ≤ 4*L+2 := by
  classical
  let f := fun p => ⌊2*(X p-l)⌋₊
  let B := range (⌊2*L⌋₊+1)
  have mem (p) (hp : p ∈ A) : f p ∈ B :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(xs p hp).2])))
  have bound (i : ℕ) (_ : i ∈ B) : (A.filter (fun p => f p = i)).card ≤ 2 := by
    by_contra! bad
    obtain ⟨p,hp,q,hq,z,hz,hpq,hpz,hqz⟩ := two_lt_card.mp bad
    have rng (a) (ha : a ∈ A.filter (fun p => f p = i)) :
        (i : ℝ) ≤ 2*(X a-l) ∧ 2*(X a-l) < i+1 := by
      obtain ⟨h,eq⟩ := mem_filter.mp ha
      rw [← eq]
      exact ⟨Nat.floor_le (by linarith [(xs a h).1]),Nat.lt_floor_add_one _⟩
    have u := rng p hp
    have v := rng q hq
    have w := rng z hz
    apply few p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 z (mem_filter.mp hz).1 hpq hpz hqz
    all_goals apply abs_le.mpr; constructor <;> linarith
  have num := card_le_mul_card_image_of_maps_to mem 2 bound
  rw [show B = _ from rfl,card_range] at num
  have num' : (A.card : ℝ) ≤ 2*((⌊2*L⌋₊ : ℝ)+1) := by exact_mod_cast num
  linarith [Nat.floor_le (show 0 ≤ 2*L by positivity)]

lemma box_fiber {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {b W : ℝ} (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W)
    (hw : W ≤ 1 ∨ ∀ p ∈ A, 1 < (A.filter (fun z => 2*W^2+1/2 ≤ |X p-X z|)).card)
    (p) (hp : p ∈ A) (q) (hq : q ∈ A) (z) (hz : z ∈ A)
    (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z)
    (xq : |X p-X q| ≤ 1/2) (xz : |X p-X z| ≤ 1/2) (yz : |X q-X z| ≤ 1/2) : False := by
  rcases hw with hw|hw
  · have wide (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ne : i ≠ j) (small : |X i-X j| ≤ 1/2) :
        Y i-Y j < -(1/2) ∨ 1/2 < Y i-Y j := by
      by_contra! h
      have h0 := positive_gap s hi hj ne
      have l := abs_le.mp small
      have h1 := mul_nonneg (show 0 ≤ 1/2-(X i-X j) by linarith)
        (show 0 ≤ 1/2+(X i-X j) by linarith)
      have h2 := mul_nonneg (show 0 ≤ 1/2-(Y i-Y j) by linarith)
        (show 0 ≤ 1/2+(Y i-Y j) by linarith)
      nlinarith only [h0,h1,h2,xy i j]
    have h1 := ys p hp
    have h2 := ys q hq
    have h3 := ys z hz
    rcases wide p hp q hq pq xq with a|a <;>
      rcases wide p hp z hz pz xz with c|c <;>
      rcases wide q hq z hz qz yz with d|d <;> linarith
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (hw p hp)
  obtain ⟨hu,fu⟩ := mem_filter.mp hu
  obtain ⟨hv,fv⟩ := mem_filter.mp hv
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    finrank_euclideanSpace_fin ne pq rfl
    (box_witness s xy ys hp hq hu xq fu).symm (box_witness s xy ys hp hz hu xz fu).symm rfl
    (box_witness s xy ys hp hq hv xq fv).symm (box_witness s xy ys hp hz hv xz fv).symm
  exact h.elim (Ne.symm pz) (Ne.symm qz)

/-- A rectangular local growth bound. Only the transverse width enters quadratically. -/
theorem rectangle {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l b L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (xs : ∀ p ∈ A, l ≤ X p ∧ X p ≤ l+L) (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W) :
    (A.card : ℝ) ≤ max (4*L+2) (100*W^2+2) := by
  classical
  suffices main : ∀ n : ℕ, W ≤ n → (A.card : ℝ) ≤ max (4*L+2) (100*W^2+2) from
    main _ (Nat.le_ceil _)
  intro n
  induction n generalizing A l b L W with
  | zero =>
    intro hn
    exact (box_bins X hL xs (box_fiber s xy ys (Or.inl (by simp at hn; linarith)))).trans
      (le_max_left _ _)
  | succ n ih =>
    intro hn
    by_cases ok : W ≤ 1 ∨ ∀ p ∈ A, 1 < (A.filter (fun z => 2*W^2+1/2 ≤ |X p-X z|)).card
    · exact (box_bins X hL xs (box_fiber s xy ys ok)).trans (le_max_left _ _)
    push Not at ok
    obtain ⟨big,p,hp,few⟩ := ok
    have next : W/2 ≤ n := by
      rw [Nat.cast_succ] at hn
      have pos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
        by_contra! z
        have : n=0 := by omega
        simp [this] at hn
        linarith)
      linarith
    let far := fun z => 2*W^2+1/2 ≤ |X p-X z|
    let S := A.filter (fun z => ¬far z)
    let low := fun z => Y z ≤ b+W/2
    have left (z) (hz : z ∈ S) : X p-4*W^2 ≤ X z ∧ X z ≤ X p-4*W^2+8*W^2 := by
      obtain ⟨_,h⟩ := mem_filter.mp hz
      have u := abs_lt.mp (lt_of_not_ge h)
      constructor <;> nlinarith only [u,big]
    have sub : S ⊆ A := filter_subset _ _
    have half (T : Finset ℝ²) (ht : T ⊆ S) (d : ℝ)
        (hh : ∀ z ∈ T, d ≤ Y z ∧ Y z ≤ d+W/2) : (T.card : ℝ) ≤ 32*W^2+2 := by
      have st : DistancesSeparated T := fun i j k l hi hj hk hl =>
        s i j k l (sub (ht hi)) (sub (ht hj)) (sub (ht hk)) (sub (ht hl))
      have h := ih st (show 0 ≤ 8*W^2 by positivity) (show 0 ≤ W/2 by positivity)
        (fun z hz => left z (ht hz)) hh next
      exact h.trans (max_le (by linarith) (by nlinarith only [sq_nonneg W]))
    have a := half (S.filter low) (filter_subset _ _) b (by
      intro z hz
      obtain ⟨h,u⟩ := mem_filter.mp hz
      exact ⟨(ys z (sub h)).1,u⟩)
    have c := half (S.filter (fun z => ¬low z)) (filter_subset _ _) (b+W/2) (by
      intro z hz
      obtain ⟨h,u⟩ := mem_filter.mp hz
      exact ⟨(lt_of_not_ge u).le,by linarith [(ys z (sub h)).2]⟩)
    have f : ((A.filter far).card : ℝ) ≤ 1 := by exact_mod_cast few
    have size : (A.card : ℝ) = (A.filter far).card + ((S.filter low).card : ℝ) +
        (S.filter (fun z => ¬low z)).card := by
      rw [add_assoc, ← Nat.cast_add,card_filter_add_card_filter_not, ← Nat.cast_add]
      exact_mod_cast (card_filter_add_card_filter_not (s:=A) far).symm
    apply le_trans _ (le_max_right _ _)
    nlinarith only [big,a,c,f,size]

lemma strip_horizontal {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (hw : 0 ≤ W) (ys : ∀ p ∈ A, l ≤ Y p ∧ Y p ≤ l+W)
    (size : 1024 ≤ (A.card : ℝ)) (thin : 1024*W^2 ≤ A.card)
    (bad : diam (A : Set ℝ²) < (A.card : ℝ)-1)
    (p) (hp : p ∈ A) (q) (hq : q ∈ A) (ne : p ≠ q) :
    1/2 < |X p-X q| := by
  classical
  by_contra! small
  let far := fun z => 2*W^2+1/2 ≤ |X p-X z|
  let S := A.filter far
  let T := A.filter (fun z => ¬far z)
  have sub : T ⊆ A := filter_subset _ _
  have st : DistancesSeparated T := fun i j k m hi hj hk hm =>
    s i j k m (sub hi) (sub hj) (sub hk) (sub hm)
  have num := rectangle st X Y xy (l:=X p-(2*W^2+1/2)) (L:=4*W^2+1)
    (by positivity) hw (by
      intro z hz
      have u := abs_lt.mp (lt_of_not_ge (mem_filter.mp hz).2)
      constructor <;> linarith) (fun z hz => ys z (sub hz))
  have col : Collinear ℝ (S : Set ℝ²) := by
    apply (bisector_line p q ne).subset
    intro z hz
    obtain ⟨h,u⟩ := mem_filter.mp (show z ∈ S from hz)
    change dist z p = dist z q
    rw [dist_comm z p,dist_comm z q]
    exact box_witness s xy ys hp hq h small u
  have nt : 6*(T.card : ℝ) ≤ A.card := by
    rcases le_max_iff.mp num with h|h <;> linarith
  have nt' : 6*T.card ≤ A.card := by exact_mod_cast nt
  have sum : S.card+T.card = A.card := card_filter_add_card_filter_not far
  exact bad.not_ge (dense_line (S:=S) (filter_subset _ _) s col (by omega))

lemma strip_middle {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (xa : X a = 0) {D : ℝ} (xb : X b = D)
    (hd : dist a b = D) (pos : 0 < D)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (sep : 1/2 < X q-X p)
    (ap : dist p a < X p+1/4) (aq : X q ≤ dist q a)
    (bp : D-X p ≤ dist p b) (bq : dist q b < D-X q+1/4) :
    1 ≤ X q-X p := by
  have ya : Y a = Y b := by
    have h := xy a b
    rw [xa,xb,hd] at h
    nlinarith only [h]
  have ge : 1 ≤ dist q a - dist p a := by
    have e : dist p a < dist q a := by linarith
    rw [← abs_of_pos (sub_pos.mpr e)]
    exact s q a p a hq ha hp ha (ne_of_gt e)
  have gf : 1 ≤ dist p b - dist q b := by
    have e : dist q b < dist p b := by linarith
    rw [← abs_of_pos (sub_pos.mpr e)]
    exact s p b q b hp hb hq hb (ne_of_gt e)
  have sum : dist q a^2-dist p a^2+dist p b^2-dist q b^2 = 2*D*(X q-X p) := by
    rw [xy q a,xy p a,xy p b,xy q b,xa,xb,ya]; ring
  have t (z : ℝ²) : D ≤ dist z a + dist z b := by
    rw [← hd,dist_comm z a]
    exact dist_triangle a z b
  have ea := mul_le_mul_of_nonneg_right ge (show 0 ≤ dist q a+dist p a by positivity)
  have eb := mul_le_mul_of_nonneg_right gf (show 0 ≤ dist p b+dist q b by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
  linarith only [sum,t p,t q,ea,eb]

theorem narrow {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (xa : X a = 0)
    (xb : X b = diam (A : Set ℝ²)) (hd : dist a b = diam (A : Set ℝ²))
    {l W : ℝ} (hw : 0 ≤ W) (ys : ∀ p ∈ A, l ≤ Y p ∧ Y p ≤ l+W)
    (size : 1024 ≤ (A.card : ℝ)) (thin : 1024*W^2 ≤ A.card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra! bad
  let D := diam (A : Set ℝ²)
  change X b = D at xb
  change dist a b = D at hd
  have dn : 0 ≤ D := diam_nonneg
  have top (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have lower (p q) : |X p-X q| ≤ dist p q := by
    nlinarith only [xy p q, sq_abs (X p-X q), sq_nonneg (Y p-Y q),
      dist_nonneg (x:=p) (y:=q),abs_nonneg (X p-X q)]
  have xs (p) (hp : p ∈ A) : 0 ≤ X p ∧ X p ≤ 0+D := by
    have u := abs_le.mp ((lower p a).trans (top p hp a ha))
    have v := abs_le.mp ((lower p b).trans (top p hp b hb))
    constructor <;> linarith
  have long : 2*W^2+1 ≤ D/2 := by
    rcases le_max_iff.mp (rectangle s X Y xy dn hw xs ys) with h|h <;> linarith
  have pos : 0 < D := by linarith [sq_nonneg W]
  have projA (p) (hp : p ∈ A) (far : 2*W^2 ≤ X p) :
      X p ≤ dist p a ∧ dist p a < X p+1/4 := by
    have h : |X p-X a| = X p := by rw [xa,sub_zero,abs_of_nonneg (xs p hp).1]
    simpa only [h] using box_projection xy (ys p hp) (ys a ha) (by rwa [h])
  have projB (p) (hp : p ∈ A) (far : 2*W^2 ≤ D-X p) :
      D-X p ≤ dist p b ∧ dist p b < D-X p+1/4 := by
    have h : |X p-X b| = D-X p := by
      rw [abs_sub_comm,xb,abs_of_nonneg (by linarith [(xs p hp).2])]
    simpa only [h] using box_projection xy (ys p hp) (ys b hb) (by rwa [h])
  let left := fun p => X p ≤ D/2
  let L := A.filter left
  let R := A.filter (fun p => ¬left p)
  have lne : L.Nonempty := ⟨a,mem_filter.mpr ⟨ha,show X a ≤ D/2 by linarith⟩⟩
  have rne : R.Nonempty := ⟨b,mem_filter.mpr ⟨hb,show ¬X b ≤ D/2 by linarith⟩⟩
  obtain ⟨p,hp,pm⟩ := L.exists_max_image X lne
  obtain ⟨q,hq,qm⟩ := R.exists_min_image X rne
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  have pl : X p ≤ D/2 := (mem_filter.mp hp).2
  have qr : D/2 < X q := lt_of_not_ge (mem_filter.mp hq).2
  have xgap := strip_horizontal s xy hw ys size thin bad
  have lk (u) (hu : u ∈ L) := projB u (mem_filter.mp hu).1 (by linarith [pm u hu])
  have rk (u) (hu : u ∈ R) := projA u (mem_filter.mp hu).1 (by linarith [qm u hu])
  have lc := interval L (fun z => dist z b) (r:=1) one_pos (by
    intro u hu v hv ne
    have a1 := (mem_filter.mp hu).1
    have a2 := (mem_filter.mp hv).1
    apply s u b v b a1 hb a2 hb
    intro eq
    have h := xgap u a1 v a2 ne
    apply h.not_ge
    apply abs_le.mpr
    constructor <;> linarith [lk u hu,lk v hv])
    (D-X p) D (by linarith [(xs p hp').1]) (by
      intro u hu
      exact ⟨by linarith [lk u hu,pm u hu],top u (mem_filter.mp hu).1 b hb⟩)
  have rc := interval R (fun z => dist z a) (r:=1) one_pos (by
    intro u hu v hv ne
    have a1 := (mem_filter.mp hu).1
    have a2 := (mem_filter.mp hv).1
    apply s u a v a a1 ha a2 ha
    intro eq
    have h := xgap u a1 v a2 ne
    apply h.not_ge
    apply abs_le.mpr
    constructor <;> linarith [rk u hu,rk v hv])
    (X q) D (by linarith [(xs q hq').2]) (by
      intro u hu
      exact ⟨by linarith [rk u hu,qm u hu],top u (mem_filter.mp hu).1 a ha⟩)
  have mid : 1 ≤ X q-X p := by
    by_contra! h
    have sep := xgap q hq' p hp' (by intro he; rw [he] at qr; linarith)
    rw [abs_of_pos (by linarith : 0 < X q-X p)] at sep
    exact h.not_ge (strip_middle s xy ha hb xa xb hd pos hp' hq' sep
      (projA p hp' (by linarith)).2 (rk q hq).1 (lk p hp).1 (projB q hq' (by linarith)).2)
  have sum : (L.card : ℝ) + R.card = A.card := by
    exact_mod_cast (show L.card+R.card=A.card from card_filter_add_card_filter_not left)
  change D < (A.card : ℝ)-1 at bad
  linarith only [sum,lc,rc,mid,bad]

/-- The diameter conjecture for a set in a strip in an arbitrary orthonormal frame. -/
theorem strip_bound {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (hw : 0 ≤ W) (ys : ∀ p ∈ A, l ≤ Y p ∧ Y p ≤ l+W)
    (size : 1024 ≤ (A.card : ℝ)) (thin : W^2*4096 ≤ A.card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  let D := diam (A : Set ℝ²)
  have top (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have big : 1024 ≤ A.card := by exact_mod_cast size
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have pos : 0 < D := (dist_pos.mpr ne).trans_le (top u hu v hv)
  have prod : (A ×ˢ A).Nonempty := ⟨(u,v),mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨⟨a,b⟩,he,hm⟩ := (A ×ˢ A).exists_max_image (fun x => dist x.1 x.2) prod
  obtain ⟨ha,hb⟩ := mem_product.mp he
  have hd : dist a b = D := le_antisymm (top a ha b hb)
    (diam_le_of_forall_dist_le dist_nonneg (fun p hp q hq => hm (p,q) (mem_product.mpr ⟨hp,hq⟩)))
  let U := X b-X a
  let V := Y b-Y a
  have uv : D^2 = U^2+V^2 := by
    have h := xy b a
    rw [dist_comm b a,hd] at h
    exact h
  let F := fun p => ((X p-X a)*U+(Y p-Y a)*V)/D
  let G := fun p => ((Y p-Y a)*U-(X p-X a)*V)/D
  have fg (p q) : dist p q^2 = (F p-F q)^2+(G p-G q)^2 := by
    unfold F G
    rw [xy p q]
    field_simp
    rw [uv]
    ring
  have fa : F a = 0 := by simp [F]
  have fb : F b = D := by
    change (U*U+V*V)/D = D
    rw [div_eq_iff pos.ne']
    linarith only [uv]
  have hx (p) (hp : p ∈ A) (q) (hq : q ∈ A) : |X p-X q| ≤ D := by
    apply le_trans _ (top p hp q hq)
    nlinarith only [xy p q,sq_abs (X p-X q),sq_nonneg (Y p-Y q),
      abs_nonneg (X p-X q),dist_nonneg (x:=p) (y:=q)]
  have hy (p) (hp : p ∈ A) (q) (hq : q ∈ A) : |Y p-Y q| ≤ W := by
    apply abs_le.mpr
    constructor <;> linarith [(ys p hp).1,(ys p hp).2,(ys q hq).1,(ys q hq).2]
  obtain ⟨w,hw',low⟩ := A.exists_min_image G ⟨a,ha⟩
  have bounds (p) (hp : p ∈ A) : G w ≤ G p ∧ G p ≤ G w+2*W := by
    refine ⟨low p hp,?_⟩
    have c1 : |(Y p-Y w)*U| ≤ W*D := by
      rw [abs_mul]
      exact mul_le_mul (hy p hp w hw') (hx b hb a ha) (abs_nonneg _) hw
    have c2 : |(X p-X w)*V| ≤ D*W := by
      rw [abs_mul]
      exact mul_le_mul (hx p hp w hw') (hy b hb a ha) (abs_nonneg _) pos.le
    unfold G
    field_simp
    linarith only [(abs_le.mp c1).2,(abs_le.mp c2).1]
  exact narrow s F G fg ha hb fa fb hd (by positivity) bounds size (by linarith)

/-- A distant witness saves a fixed proportion on a two-spaced perpendicular line. -/
lemma vertical_count {P V : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (sub : V ⊆ P) (vert : ∀ p ∈ V, X p = 0)
    (gap : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → 2 ≤ |Y p-Y q|)
    {w : ℝ²} (hw : w ∈ P) {n : ℝ} (hn : 100000 ≤ n) (far : n/8 ≤ |X w|)
    (top : ∀ p ∈ P, ∀ q ∈ P, dist p q ≤ n) :
    (V.card : ℝ) ≤ 497*n/1000 := by
  classical
  let t := fun p => Y p-Y w
  let near := fun p => |t p| ≤ n/64
  let C := V.filter near
  let T := V.filter (fun p => ¬near p)
  have pos : 0 < n := by linarith
  have eq (p) (hp : p ∈ V) : dist p w^2 = |X w|^2+(t p)^2 := by
    rw [xy p w,vert p hp,zero_sub,neg_sq,sq_abs]
  have center (S : Finset ℝ²) (ss : S ⊆ C)
      (side : ∀ p ∈ S, ∀ q ∈ S, t p < 0 ↔ t q < 0) :
      (S.card : ℝ) ≤ n/1024+1 := by
    have ins (p) (hp : p ∈ S) := (mem_filter.mp (ss hp)).1
    have count := interval S (fun z => dist z w) (r:=1) one_pos (by
      intro p hp q hq ne
      have a := ins p hp
      have b := ins q hq
      apply s p w q w (sub a) hw (sub b) hw
      intro same
      have h : t p = t q := abs_inj (by
        have u := eq p a
        rw [same] at u
        linarith only [u,eq q b]) (side p hp q hq)
      have g := gap p a q b ne
      have yy : Y p = Y q := by unfold t at h; linarith only [h]
      rw [yy,sub_self,abs_zero] at g
      linarith)
      |X w| (|X w|+n/1024) (by linarith) (by
        intro p hp
        have u := eq p (ins p hp)
        have z : |t p| ≤ n/64 := (mem_filter.mp (ss hp)).2
        have nn := dist_nonneg (x:=p) (y:=w)
        have an := abs_nonneg (X w)
        constructor
        · nlinarith only [u,nn,an,sq_nonneg (t p)]
        · have ts : (t p)^2 ≤ (n/64)^2 := by
            nlinarith only [sq_abs (t p),pow_le_pow_left₀ (abs_nonneg _) z 2]
          have g := mul_le_mul_of_nonneg_left far pos.le
          nlinarith only [u,nn,an,pos,ts,g,sq_nonneg n])
    linarith only [count]
  let down := fun p => t p < 0
  have c1 := center (C.filter down) (filter_subset _ _)
    (fun p hp q hq => iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have c2 := center (C.filter (fun p => ¬down p)) (filter_subset _ _)
    (fun p hp q hq => iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have tails (p) (hp : p ∈ T) : n/64 < |t p| ∧ |t p| ≤ n := by
    obtain ⟨a,b⟩ := mem_filter.mp hp
    refine ⟨lt_of_not_ge b,le_trans ?_ (top p (sub a) w hw)⟩
    nlinarith only [eq p a,sq_nonneg |X w|,sq_abs (t p),abs_nonneg (t p),
      dist_nonneg (x:=p) (y:=w)]
  have diff (p) (hp : p ∈ T) (q) (hq : q ∈ T) (ne : p ≠ q) :
      2 ≤ |t p-t q| ∧ |t p-t q| ≤ n := by
    have a := (mem_filter.mp hp).1
    have b := (mem_filter.mp hq).1
    have h := xy p q
    rw [vert p a,vert q b,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    unfold t
    rw [sub_sub_sub_cancel_right]
    refine ⟨gap p a q b ne,le_trans ?_ (top p (sub a) q (sub b))⟩
    nlinarith only [h,sq_abs (Y p-Y q),abs_nonneg (Y p-Y q),
      dist_nonneg (x:=p) (y:=q)]
  let f := fun p => if t p < 0 then t p+n/128 else t p-n/128
  have bounds (p) (hp : p ∈ T) (q) (hq : q ∈ T) (ne : p ≠ q) :
      2 ≤ |f p-f q| ∧ |f p-f q| ≤ n-n/64 := by
    obtain ⟨ap,bp⟩ := tails p hp
    obtain ⟨aq,bq⟩ := tails q hq
    obtain ⟨e,g⟩ := diff p hp q hq ne
    unfold f
    split_ifs with i j k
    · rw [add_sub_add_right_eq_sub]
      rw [abs_of_neg i] at ap bp
      rw [abs_of_neg j] at aq bq
      exact ⟨e,abs_le.mpr (by constructor <;> linarith)⟩
    · rw [abs_of_neg i] at ap bp
      rw [abs_of_nonneg (le_of_not_gt j)] at aq bq
      rw [abs_of_neg (by linarith : t p+n/128-(t q-n/128) < 0)]
      rw [abs_of_neg (by linarith : t p-t q < 0)] at g
      constructor <;> linarith
    · rw [abs_of_nonneg (le_of_not_gt i)] at ap bp
      rw [abs_of_neg k] at aq bq
      rw [abs_of_pos (by linarith : 0 < t p-n/128-(t q+n/128))]
      rw [abs_of_pos (by linarith : 0 < t p-t q)] at g
      constructor <;> linarith
    · rw [sub_sub_sub_cancel_right]
      rw [abs_of_nonneg (le_of_not_gt i)] at ap bp
      rw [abs_of_nonneg (le_of_not_gt k)] at aq bq
      exact ⟨e,abs_le.mpr (by constructor <;> linarith)⟩
  have tc := pack T f (r:=2) (B:=n-n/64) (by norm_num) (by linarith)
    (fun p hp q hq ne => (bounds p hp q hq ne).1) (by
      intro p hp q hq
      by_cases ne : p = q
      · rw [ne,sub_self,abs_zero]; linarith
      exact (bounds p hp q hq ne).2)
  have sum : ((C.filter down).card : ℝ) + (C.filter (fun p => ¬down p)).card + T.card =
      V.card := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not, ← Nat.cast_add]
    exact_mod_cast card_filter_add_card_filter_not (s:=V) near
  linarith only [sum,tc,c1,c2,hn]

lemma centered_axes (a b : ℝ²) {r : ℝ} (hr : 0 < r) (ab : dist a b = r) :
    ∃ X Y : ℝ² → ℝ, X a = -r/2 ∧ X b = r/2 ∧ Y a = 0 ∧ Y b = 0 ∧
      ∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2 := by
  have eq := sqdist a b
  rw [ab] at eq
  refine ⟨fun p => ((p 0-a 0)*(b 0-a 0)+(p 1-a 1)*(b 1-a 1))/r-r/2,
    fun p => ((p 0-a 0)*(b 1-a 1)-(p 1-a 1)*(b 0-a 0))/r, ?_,?_,?_,?_,?_⟩
  · ring
  · field_simp; linarith
  · ring
  · ring
  intro p q
  rw [sqdist]
  field_simp
  linear_combination 4*((p 0-q 0)^2+(p 1-q 1)^2) * eq

/-- Quantitative replacement for equality in the triangle inequality. -/
lemma small_area {x y u v r d b n : ℝ}
    (h : r^2 = x^2+y^2) (h₁ : d^2 = u^2+v^2) (h₂ : b^2 = (u-x)^2+(v-y)^2)
    (hr : 1 ≤ r) (cap : r ≤ 11/10)
    (near : n^2*(r-1) ≤ 1/10000000000000)
    (pd : 0 ≤ d) (_pb : 0 ≤ b) (ld : d ≤ n) (lb : b ≤ n)
    (tri : |d-b| ≤ r) (sep : 1 ≤ |d-b|) : |x*v-y*u| ≤ 1/1000000 := by
  have heron : 4*(x*v-y*u)^2 = ((d+b)^2-r^2)*(r^2-(d-b)^2) := by
    have eq : 4*(x*v-y*u)^2 =
        4*d^2*r^2-(d^2+r^2-b^2)^2 := by rw [h,h₁,h₂]; ring
    rw [eq]; ring
  have t : 0 ≤ r^2-(d-b)^2 := by
    have g := (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ r)).mpr tri
    rw [sq_abs] at g; linarith
  have ub : (d-b)^2 ≥ 1 := by
    have s := (sq_le_sq₀ one_pos.le (abs_nonneg _)).mpr sep
    rw [sq_abs] at s; linarith
  have l : (d+b)^2-r^2 ≤ 4*n^2 := by
    nlinarith [sq_nonneg r]
  have a := mul_le_mul_of_nonneg_right l t
  have c := mul_le_mul_of_nonneg_left (show r^2-(d-b)^2 ≤ 3*(r-1) by nlinarith)
    (show 0 ≤ 4*n^2 by positivity)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/1000000)).mp
  rw [sq_abs]; linarith only [heron,a,c,near]

lemma area_gap {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {r n : ℝ} (hr : 1 ≤ r) (cap : r ≤ 11/10)
    (near : n^2*(r-1) ≤ 1/10000000000000)
    (top : ∀ p ∈ P, ∀ q ∈ P, dist p q ≤ n)
    {p q z : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (hz : z ∈ P) (pq : dist p q = r)
    (ne : dist z p ≠ dist z q) :
    |(X q-X p)*(Y z-Y p)-(Y q-Y p)*(X z-X p)| ≤ 1/1000000 := by
  have h := xy q p
  rw [dist_comm,pq] at h
  have h' : dist z q^2 = ((X z-X p)-(X q-X p))^2+((Y z-Y p)-(Y q-Y p))^2 := by
    rw [xy]; ring
  exact small_area h (xy z p) h' hr cap near dist_nonneg dist_nonneg (top z hz p hp)
    (top z hz q hq) (by rw [← pq]; simpa only [dist_comm p z,dist_comm q z] using abs_dist_sub_le p q z) (s z p z q hz hp hz hq ne)

lemma off_mid {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {p q z : ℝ²} (far : 4 ≤ |X z-X p|) (dx : 1/2 ≤ |X q-X p|)
    (tiny : |Y q-Y p| * |Y z-Y p| ≤ 1/10) (short : dist q p ≤ 11/10) :
    dist z p ≠ dist z q := by
  intro e
  have dot : 2*((X q-X p)*(X z-X p)+(Y q-Y p)*(Y z-Y p)) = dist q p^2 := by
    have h := xy z p
    rw [e,xy z q] at h
    rw [xy]; linarith
  have lo := mul_le_mul dx far (by norm_num) (abs_nonneg _)
  rw [← abs_mul] at lo tiny
  have sq := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 11/10)).mpr short
  rcases le_abs.mp lo with h|h <;> linarith [(abs_le.mp tiny).1,(abs_le.mp tiny).2,
    sq_nonneg (dist q p)]

lemma control_slope {X Y : ℝ² → ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {p q z : ℝ²} {n : ℝ} (hn : 100000 ≤ n) (far : n/8 ≤ |X z-X p|)
    (dx : 1/2 ≤ |X q-X p|) (short : dist q p ≤ 11/10)
    (yp : |Y p| ≤ 1/1000000) (yq : |Y q| ≤ 1/1000000) (yz : |Y z| ≤ 1/1000000)
    (area : dist z p ≠ dist z q →
      |(X q-X p)*(Y z-Y p)-(Y q-Y p)*(X z-X p)| ≤ 1/1000000) :
    |Y q-Y p| * n ≤ 1/1000 := by
  have f₁ : |Y z-Y p| ≤ 2/1000000 := by linarith [abs_sub (Y z) (Y p)]
  have f₂ : |Y q-Y p| ≤ 2/1000000 := by linarith [abs_sub (Y q) (Y p)]
  have low := area (off_mid xy (by linarith) dx
    (by linarith [mul_le_mul f₂ f₁ (abs_nonneg _) (by norm_num)]) short)
  have up : |X q-X p| ≤ 11/10 := by
    nlinarith [xy q p, sq_abs (X q-X p),dist_nonneg (x:=q) (y:=p),sq_nonneg (Y q-Y p)]
  have gain := mul_le_mul up f₁ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at gain
  have t := abs_sub_abs_le_abs_sub ((Y q-Y p)*(X z-X p)) ((X q-X p)*(Y z-Y p))
  rw [abs_sub_comm ((Y q-Y p)*(X z-X p)),abs_mul (Y q-Y p)] at t
  linarith [mul_le_mul_of_nonneg_left far (abs_nonneg (Y q-Y p))]

lemma high_obstruction {X Y : ℝ² → ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {p q v : ℝ²} {n : ℝ} (xp : 4 ≤ |X p|) (yp : |Y p| ≤ 1/1000000)
    (xv : X v = 0) (yv : 1/2 ≤ |Y v|) (bound : dist v p ≤ n)
    (dx : 1/2 ≤ |X q-X p|) (short : dist q p ≤ 11/10)
    (sl : |Y q-Y p| * n ≤ 1/1000)
    (area : dist v p ≠ dist v q →
      |(X q-X p)*(Y v-Y p)-(Y q-Y p)*(X v-X p)| ≤ 1/1000000) : False := by
  have x : |X v-X p| ≤ n := by
    nlinarith [xy v p,sq_abs (X v-X p),dist_nonneg (x:=v) (y:=p),sq_nonneg (Y v-Y p)]
  have y : |Y v-Y p| ≤ n := by
    nlinarith [xy v p,sq_abs (Y v-Y p),dist_nonneg (x:=v) (y:=p),sq_nonneg (X v-X p)]
  have far : 4 ≤ |X v-X p| := by simpa [xv] using xp
  have he := area (off_mid xy far dx
    (by linarith [mul_le_mul_of_nonneg_left y (abs_nonneg (Y q-Y p))]) short)
  have hh : 1/3 ≤ |Y v-Y p| := by linarith [abs_sub_abs_le_abs_sub (Y v) (Y p)]
  have g := mul_le_mul dx hh (by norm_num) (abs_nonneg _)
  have h := mul_le_mul_of_nonneg_left x (abs_nonneg (Y q-Y p))
  rw [← abs_mul] at g h
  linarith [abs_sub_abs_le_abs_sub ((X q-X p)*(Y v-Y p)) ((Y q-Y p)*(X v-X p))]

lemma cross_control {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P)
    {r n : ℝ} (ab : dist a b = r) (hr : 1 ≤ r) (cap : r ≤ 11/10)
    (xa : X a = -r/2) (xb : X b = r/2) (ya : Y a = 0) (yb : Y b = 0)
    (near : n^2*(r-1) ≤ 1/10000000000000)
    (top : ∀ p ∈ P, ∀ q ∈ P, dist p q ≤ n) :
    (∀ p ∈ P, X p ≠ 0 → |Y p| ≤ 1/1000000) ∧
    (∀ p ∈ P, X p = 0 → 3/4 ≤ |Y p|) ∧
    (∀ p ∈ P, ∀ q ∈ P, X p = 0 → X q = 0 → p ≠ q → 2 ≤ |Y p-Y q|) := by
  have low (p) (hp : p ∈ P) (zero : X p = 0) : 3/4 ≤ |Y p| := by
    have ne : p ≠ a := by rintro rfl; linarith
    have g := positive_gap s hp ha ne
    have h := xy p a
    rw [zero,xa,ya] at h
    nlinarith [sq_abs (Y p),abs_nonneg (Y p)]
  refine ⟨?_,low,?_⟩
  · intro p hp x
    have ne : dist p a ≠ dist p b := by
      intro e
      have h := xy p a
      rw [e,xy p b,xa,xb,ya,yb] at h
      exact (mul_ne_zero (by linarith : r ≠ 0) x) (by linarith)
    have h := area_gap s xy hr cap near top ha hb hp ab ne
    rw [xa,xb,ya,yb,sub_zero,sub_self,zero_mul,sub_zero,show r/2 - -r/2 = r by ring,
      abs_mul,abs_of_pos (by linarith : 0 < r)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans h
  intro p hp q hq xp xq ne
  have eq : dist p q = |Y p-Y q| := by
    have h := xy p q
    rw [xp,xq] at h
    nlinarith [dist_nonneg (x:=p) (y:=q),abs_nonneg (Y p-Y q),sq_abs (Y p-Y q)]
  have neq : dist p q ≠ r := by
    intro e
    have l := low p hp xp
    have u := low q hq xq
    have nn : dist a p ≠ dist a q := by
      intro f
      have h := xy a p
      rw [f,xy a q,ya,xp,xq] at h
      have g : Y p^2 = Y q^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with k|k
      · rw [k,sub_self,abs_zero] at eq; linarith
      rw [k,show -Y q-Y q=(-2)*Y q by ring,abs_mul,abs_neg,
        abs_of_pos (by norm_num : (0:ℝ)<2)] at eq
      linarith
    have z := area_gap s xy hr cap near top hp hq ha e nn
    rw [xq,xp,sub_self,zero_mul,zero_sub,abs_neg,abs_mul,abs_sub_comm,← eq,e,xa,
      sub_zero,neg_div,abs_neg,abs_of_pos (by linarith : 0 < r/2)] at z
    nlinarith
  have g := s p q a b hp hq ha hb (by rw [ab]; exact neq)
  rw [ab] at g
  rcases le_abs.mp g with l|l <;> linarith [positive_gap s hp hq ne]

lemma horizontal_spacing {P T : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P)
    {r n : ℝ} (ab : dist a b = r) (hr : 1 ≤ r) (cap : r ≤ 11/10)
    (near : n^2*(r-1) ≤ 1/10000000000000) (hn : 100000 ≤ n)
    (top : ∀ p ∈ P, ∀ q ∈ P, dist p q ≤ n)
    (sub : T ⊆ P) (flat : ∀ p ∈ T, |Y p| ≤ 1/1000000)
    (far : ∀ x : ℝ, ∃ z ∈ T, n/8 ≤ |X z-x|)
    {v : ℝ²} (hv : v ∈ P) (xv : X v = 0) (yv : 1/2 ≤ |Y v|)
    {p q : ℝ²} (hp : p ∈ T) (hq : q ∈ T) (ne : p ≠ q) (xp : 4 ≤ |X p|) :
    1999/1000 ≤ |X p-X q| := by
  have pd := positive_gap s (sub hp) (sub hq) ne
  have d : |Y p-Y q| ≤ 2/1000000 := by
    linarith [abs_sub (Y p) (Y q),flat p hp,flat q hq]
  have small : (Y p-Y q)^2 ≤ (2/1000000 : ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr d
  have dx : 1/2 ≤ |X q-X p| := by
    rw [abs_sub_comm]
    nlinarith only [pd,xy p q,small,abs_nonneg (X p-X q),sq_abs (X p-X q)]
  have neq : dist p q ≠ r := by
    intro e
    have short : dist q p ≤ 11/10 := by rw [dist_comm,e]; exact cap
    obtain ⟨z,hz,large⟩ := far (X p)
    have ar := fun w (hw : w ∈ P) => area_gap s xy hr cap near top (sub hp) (sub hq) hw e
    have sl := control_slope xy hn large dx short (flat p hp) (flat q hq) (flat z hz) (ar z (sub hz))
    exact high_obstruction xy xp (flat p hp) xv yv (top v hv p (sub hp)) dx short sl (ar v hv)
  have g := s p q a b (sub hp) (sub hq) ha hb (by rw [ab]; exact neq)
  rw [ab] at g
  have ge : 2 ≤ dist p q := by rcases le_abs.mp g with l|l <;> linarith
  nlinarith only [ge,small,xy p q,sq_abs (X p-X q),abs_nonneg (X p-X q)]

/- A near-unit segment suffices, with no restriction on the number of distances. -/
set_option maxHeartbeats 1200000 in
theorem almost_unit {P : Finset ℝ²} (s : DistancesSeparated P) (size : 100000 ≤ (P.card : ℝ))
    {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (near : (P.card : ℝ)^2*(dist a b-1) ≤ 1/10000000000000) :
    (P.card : ℝ)-1 ≤ diam (P : Set ℝ²) := by
  classical
  by_contra! bad
  let n := (P.card : ℝ)
  let r := dist a b
  have hn : 100000 ≤ n := size
  have hr : 1 ≤ r := positive_gap s ha hb ne
  have cap : r ≤ 11/10 := by
    change n^2*(r-1) ≤ _ at near
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n^2 by nlinarith)
      (show 0 ≤ r-1 by linarith)]
  have top : ∀ p ∈ P, ∀ q ∈ P, dist p q ≤ n := fun p hp q hq =>
    (dist_le_diam_of_mem P.finite_toSet.isBounded hp hq).trans (by unfold n; linarith)
  obtain ⟨X,Y,xa,xb,ya,yb,xy⟩ := centered_axes a b (by linarith : 0 < r) rfl
  obtain ⟨flat',high',vert'⟩ := cross_control s xy ha hb rfl hr cap xa xb ya yb near top
  let V := P.filter (fun p => X p = 0)
  let T := P.filter (fun p => X p ≠ 0)
  have sub : T ⊆ P := filter_subset _ _
  have subV : V ⊆ P := filter_subset _ _
  have sum : (V.card : ℝ)+T.card = n := by
    unfold n; exact_mod_cast (show V.card + T.card = P.card from
      card_filter_add_card_filter_not (fun p => X p = 0))
  have flat (p) (hp : p ∈ T) := flat' p (sub hp) (mem_filter.mp hp).2
  have vert (p) (hp : p ∈ V) : X p = 0 := (mem_filter.mp hp).2
  have vg (p) (hp : p ∈ V) (q) (hq : q ∈ V) :=
    vert' p (subV hp) q (subV hq) (vert p hp) (vert q hq)
  have space (p) (hp : p ∈ T) (q) (hq : q ∈ T) (e : p ≠ q) : 3/4 ≤ |X p-X q| := by
    have t : |Y p-Y q| ≤ 2/1000000 := by
      linarith [abs_sub (Y p) (Y q),flat p hp,flat q hq]
    have k := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr t
    rw [sq_abs] at k
    nlinarith only [k,positive_gap s (sub hp) (sub hq) e,xy p q,sq_abs (X p-X q),
      abs_nonneg (X p-X q)]
  have Vcount := pack V Y (r:=2) (B:=n) (by norm_num) (by linarith) vg (by
    intro p hp q hq
    nlinarith only [top p (subV hp) q (subV hq),xy p q,dist_nonneg (x:=p) (y:=q),
      abs_nonneg (Y p-Y q),sq_abs (Y p-Y q),sq_nonneg (X p-X q)])
  have far (x : ℝ) : ∃ z ∈ T, n/8 ≤ |X z-x| := by
    by_contra! h
    have small := interval T X (r:=3/4) (by norm_num) space (x-n/8) (x+n/8) (by linarith)
      (by
        intro p hp
        have u := abs_lt.mp (h p hp)
        constructor <;> linarith)
    linarith
  obtain ⟨w,hw,large⟩ := far 0
  rw [sub_zero] at large
  have sharp := vertical_count s xy subV vert vg (sub hw) hn large top
  obtain ⟨v,hv⟩ : V.Nonempty := by
    by_contra! h
    have thin : ∀ p ∈ P, -1 ≤ Y p ∧ Y p ≤ -1+2 := by
      intro p hp
      have neq : X p ≠ 0 := by
        intro he
        have vmem : p ∈ V := mem_filter.mpr ⟨hp,he⟩
        rw [h] at vmem
        exact notMem_empty p vmem
      have y := abs_le.mp (flat' p hp neq)
      constructor <;> linarith
    exact bad.not_ge (strip_bound s X Y xy (by norm_num : (0:ℝ) ≤ 2) thin
      (by linarith) (by linarith))
  let C := T.filter (fun p => |X p| < 4)
  let U := T.filter (fun p => ¬ |X p| < 4)
  have split : (C.card : ℝ)+U.card = T.card := by
    exact_mod_cast (show C.card + U.card = T.card from
      card_filter_add_card_filter_not (fun p => |X p| < 4))
  have cc := interval C X (r:=3/4) (by norm_num)
    (fun p hp q hq => space p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (-4) 4 (by norm_num) (by
      intro p hp
      exact abs_le.mp (mem_filter.mp hp).2.le)
  have uc := pack U X (r:=1999/1000) (B:=n) (by norm_num) (by linarith) (by
    intro p hp q hq e
    exact horizontal_spacing s xy ha hb rfl hr cap near hn top sub flat far (subV hv)
      (vert v hv) (by linarith [high' v (subV hv) (vert v hv)]) (mem_filter.mp hp).1
      (mem_filter.mp hq).1 e (le_of_not_gt (mem_filter.mp hp).2)) (by
        intro p hp q hq
        have bd := top p (sub (mem_filter.mp hp).1) q (sub (mem_filter.mp hq).1)
        nlinarith only [bd,xy p q,dist_nonneg (x:=p) (y:=q),
          abs_nonneg (X p-X q),sq_abs (X p-X q),sq_nonneg (Y p-Y q)])
  linarith only [sum,sharp,split,cc,uc,hn]

lemma walk_ball {α : Type*} [DecidableEq α] (A : Finset α) (X : α → ℝ)
    {G : ℝ} (pos : 0 ≤ G)
    (conn : ∀ U ⊆ A, U.Nonempty → U ≠ A → ∃ p ∈ U, ∃ q ∈ A, q ∉ U ∧ |X p-X q| ≤ G)
    {p : α} (hp : p ∈ A) (k : ℕ) (hk : k ≤ A.card) :
    k ≤ (A.filter (fun q => |X p-X q| ≤ k*G)).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let U := A.filter (fun q => |X p-X q| ≤ k*G)
    let V := A.filter (fun q => |X p-X q| ≤ ((k+1 : ℕ) : ℝ)*G)
    have sub : U ⊆ V := by
      intro z hz
      obtain ⟨h,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,by push_cast; linarith⟩
    by_cases eq : U=A
    · exact le_trans hk (card_le_card (show A ⊆ V by rw [← eq]; exact sub))
    have ne : U.Nonempty := ⟨p,mem_filter.mpr ⟨hp,by rw [sub_self,abs_zero]; positivity⟩⟩
    obtain ⟨u,hu,v,hv,out,step⟩ := conn U (filter_subset _ _) ne eq
    have nv : v ∈ V := by
      have dub := (mem_filter.mp hu).2
      apply mem_filter.mpr
      refine ⟨hv,?_⟩
      push_cast
      linarith only [abs_sub_le (X p) (X u) (X v),dub,step]
    have strict : U ⊂ V := ⟨sub,fun rev => out (rev nv)⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (card_lt_card strict))

lemma walk_span {α : Type*} [DecidableEq α] (A : Finset α) (X : α → ℝ)
    {G : ℝ} (pos : 0 ≤ G)
    (conn : ∀ U ⊆ A, U.Nonempty → U ≠ A → ∃ p ∈ U, ∃ q ∈ A, q ∉ U ∧ |X p-X q| ≤ G)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) : |X p-X q| ≤ (A.image X).card * G := by
  classical
  let B := A.image X
  have linked : ∀ T ⊆ B, T.Nonempty → T ≠ B →
      ∃ x ∈ T, ∃ y ∈ B, y ∉ T ∧ |id x-id y| ≤ G := by
    intro T sub ne nt
    let U := A.filter (fun z => X z ∈ T)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hx)
    have nu : U.Nonempty := ⟨a,mem_filter.mpr ⟨ha,hx⟩⟩
    have proper : U ≠ A := by
      intro eq
      apply nt
      apply Subset.antisymm sub
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (show z ∈ U by rw [eq]; exact hz)).2
    obtain ⟨u,hu,v,hv,nv,step⟩ := conn U (filter_subset _ _) nu proper
    exact ⟨X u,(mem_filter.mp hu).2,X v,mem_image_of_mem X hv,
      fun h => nv (mem_filter.mpr ⟨hv,h⟩),step⟩
  have cap := walk_ball B id pos linked (mem_image_of_mem X hp) B.card le_rfl
  have eq := eq_of_subset_of_card_le (filter_subset _ _) cap
  exact (mem_filter.mp (eq.symm ▸ (show X q ∈ B from mem_image_of_mem X hq) :
    X q ∈ B.filter (fun z => |id (X p)-id z| ≤ B.card*G))).2

/-- A horizontally short slab meeting two vertically distant rows has at most
two points per row. A witness on one of those rows sees each row at a single radius. -/
lemma sparse_slab {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {L : ℝ} (hL : 0 ≤ L) (span : ∀ p ∈ A, ∀ q ∈ A, |X p-X q| ≤ L)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (far : 2*L^2+1 ≤ |Y p-Y q|) :
    A.card ≤ 2*(A.image Y).card := by
  classical
  have witness (y : ℝ) : ∃ w ∈ A, L^2 < |y-Y w| := by
    by_cases h : L^2 < |y-Y p|
    · exact ⟨p,hp,h⟩
    refine ⟨q,hq,?_⟩
    have t := abs_sub_le (Y p) y (Y q)
    rw [abs_sub_comm (Y p) y] at t
    linarith
  choose w hw farw using witness
  have bounds (y : ℝ) (a : ℝ²) (ha : a ∈ A) (ey : Y a = y) :
      |y-Y (w y)| ≤ dist a (w y) ∧ dist a (w y) < |y-Y (w y)|+1 := by
    have eq := xy a (w y)
    rw [ey, ← sq_abs (y-Y (w y))] at eq
    have ux : (X a-X (w y))^2 ≤ L^2 := by
      exact sq_le_sq.mpr ((span a ha (w y) (hw y)).trans_eq (abs_of_nonneg hL).symm)
    have h0 := dist_nonneg (x:=a) (y:=w y)
    have h1 := abs_nonneg (y-Y (w y))
    constructor
    · nlinarith only [eq,h0,h1,sq_nonneg (X a-X (w y))]
    · nlinarith only [eq,h0,h1,ux,farw y]
  let code := fun a => (Y a, decide (X a-X (w (Y a)) < 0))
  have into : Set.MapsTo code (A : Set ℝ²) (↑(A.image Y ×ˢ (univ : Finset Bool))) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
  have inj : Set.InjOn code (A : Set ℝ²) := by
    intro a ha b hb eq
    unfold code at eq
    simp only [Prod.mk.injEq,decide_eq_decide] at eq
    obtain ⟨ey,side⟩ := eq
    rw [ey] at side
    have da := bounds (Y b) a ha ey
    have db := bounds (Y b) b hb rfl
    have de : dist a (w (Y b)) = dist b (w (Y b)) := by
      by_contra ne
      have gap := s a _ b _ ha (hw (Y b)) hb (hw (Y b)) ne
      exact (not_lt.mpr gap) (abs_lt.mpr (by constructor <;> linarith))
    have eq1 := xy a (w (Y b))
    rw [de, xy b (w (Y b)), ey] at eq1
    have ex : X a = X b :=
      sub_left_inj.mp (abs_inj (add_right_cancel eq1).symm side)
    exact dist_eq_zero.mp (by
      have e := xy a b
      rw [ex,ey,sub_self,sub_self] at e
      nlinarith only [e])
  simpa [mul_comm] using card_le_card_of_injOn code into inj

lemma interval_chain {α : Type*} [DecidableEq α] (A : Finset α) (X : α → ℝ) {G : ℝ}
    (_pos : 0 ≤ G)
    (no_gap : ∀ p ∈ A, ∀ q ∈ A, X p + G < X q →
      ∃ r ∈ A, X p < X r ∧ X r < X q) :
    ∀ U ⊆ A, U.Nonempty → U ≠ A → ∃ p ∈ U, ∃ q ∈ A, q ∉ U ∧ |X p-X q| ≤ G := by
  classical
  intro U sub un ne
  have out : (A \ U).Nonempty := by
    by_contra! e
    exact ne (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp e))
  obtain ⟨⟨p,q⟩,h,minim⟩ := (U ×ˢ (A \ U)).exists_min_image
    (fun pq => |X pq.1-X pq.2|) (un.product out)
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨qa,qu⟩ := mem_sdiff.mp hq
  refine ⟨p,hp,q,qa,qu,?_⟩
  by_contra! big
  have imp (r) (hr : r ∈ A) (hp' : |X p-X r| < |X p-X q|) (hq' : |X r-X q| < |X p-X q|) :
      False := by
    by_cases m : r ∈ U
    · exact hq'.not_ge (minim (r,q) (mem_product.mpr ⟨m,hq⟩))
    exact hp'.not_ge (minim (p,r) (mem_product.mpr ⟨hp,mem_sdiff.mpr ⟨hr,m⟩⟩))
  rcases lt_or_ge (X p) (X q) with le|le
  · rw [abs_of_neg (by linarith : X p-X q < 0)] at big
    obtain ⟨r,hr,ha,hb⟩ := no_gap p (sub hp) q qa (by linarith)
    apply imp r hr <;> rw [abs_of_neg (by linarith : X p-X q < 0)] <;>
      apply abs_lt.mpr <;> constructor <;> linarith
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at big
  obtain ⟨r,hr,ha,hb⟩ := no_gap q qa p (sub hp) (by linarith)
  apply imp r hr <;> rw [abs_of_nonneg (sub_nonneg.mpr le)] <;>
    apply abs_lt.mpr <;> constructor <;> linarith

lemma split_interval {α : Type*} (A : Finset α) (X : α → ℝ)
    {l u K : ℝ} (pos : 0 ≤ K) (x : ∀ p ∈ A, l ≤ X p ∧ X p ≤ u)
    (small : ∀ S ⊂ A, ∀ a b : ℝ, a ≤ b → (∀ p ∈ S, a ≤ X p ∧ X p ≤ b) →
      (S.card : ℝ) ≤ b-a+K)
    (fail : u-l < (A.card : ℝ)) :
    ∀ p ∈ A, ∀ q ∈ A, X p + 2*K < X q → ∃ r ∈ A, X p < X r ∧ X r < X q := by
  classical
  intro p hp q hq gap
  by_contra! h
  by_cases g : X p < X q
  · let L := A.filter (fun t => X t ≤ X p)
    let R := A.filter (fun t => ¬ X t ≤ X p)
    have ls : L ⊂ A := ⟨filter_subset _ _,fun sub => g.not_ge (mem_filter.mp (sub hq)).2⟩
    have rs : R ⊂ A := ⟨filter_subset _ _,fun sub => (mem_filter.mp (sub hp)).2 le_rfl⟩
    have nl := small L ls l (X p) (x p hp).1 (by
      intro t ht
      exact ⟨(x t (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
    have nr := small R rs (X q) u (x q hq).2 (by
      intro t ht
      obtain ⟨ht',e⟩ := mem_filter.mp ht
      exact ⟨h t ht' (lt_of_not_ge e),(x t ht').2⟩)
    have c : (L.card : ℝ)+R.card = A.card := by
      exact_mod_cast (show L.card+R.card=A.card from card_filter_add_card_filter_not
        (fun t => X t ≤ X p))
    linarith
  exact g (by linarith)

lemma row_width {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (rows : (A.image Y).card ≤ m) (size : 2*m+1 ≤ A.card)
    {K : ℝ} (pos : 0 ≤ K)
    (no_gap : ∀ p ∈ A, ∀ q ∈ A, X p + 2*K < X q →
      ∃ r ∈ A, X p < X r ∧ X r < X q)
    (p) (hp : p ∈ A) (q) (hq : q ∈ A) :
    |Y p-Y q| ≤ m*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1) := by
  classical
  let k := 2*m+1
  let G := 2*K
  let L := 2*(k : ℝ)*G
  have pp : 0 ≤ G := by unfold G; positivity
  have posL : 0 ≤ L := by unfold L; positivity
  have conn := interval_chain A X pp no_gap
  have edge (u) (hu : u ∈ A) (v) (hv : v ∈ A) (near : |X u-X v| ≤ G) :
      |Y u-Y v| ≤ 2*L^2+1 := by
    let B := A.filter (fun z => |X u-X z| ≤ k*G)
    have sub : B ⊆ A := filter_subset _ _
    have count : k ≤ B.card := walk_ball A X pp conn hu k size
    have bu : u ∈ B := mem_filter.mpr ⟨hu,by rw [sub_self,abs_zero]; positivity⟩
    have bv : v ∈ B := mem_filter.mpr ⟨hv,near.trans
      (le_mul_of_one_le_left pp (by exact_mod_cast (show 1 ≤ k by unfold k; omega)))⟩
    have small : ∀ a ∈ B, ∀ b ∈ B, |X a-X b| ≤ L := by
      intro a ha b hb
      have tri := abs_sub_le (X a) (X u) (X b)
      rw [abs_sub_comm (X a) (X u)] at tri
      unfold L
      linarith [(mem_filter.mp ha).2,(mem_filter.mp hb).2]
    have sb : DistancesSeparated B := fun a b c d ha hb hc hd =>
      s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
    by_contra! far
    have thin := sparse_slab sb xy posL small bu bv far.le
    have comp := (card_le_card (image_mono (f:=Y) sub)).trans rows
    unfold k at count; omega
  have pc : 0 ≤ 2*L^2+1 := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rows) pc)
  apply walk_span A Y pc _ hp hq
  intro U sub ne proper
  obtain ⟨a,ha,b,hb,nb,e⟩ := conn U sub ne proper
  exact ⟨a,ha,b,hb,nb,edge a (sub ha) b hb e⟩

/-- If the full collection of rows has a large vertical span, any subset
using all rows either has few points or has horizontal span at least its cardinality. -/
lemma row_induct {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (rows : (P.image Y).card ≤ m) {K : ℝ} (hk : 2*(m : ℝ) ≤ K)
    (small : ∀ S ⊆ P, (S.image Y).card < m → ∀ a b : ℝ, a ≤ b →
      (∀ p ∈ S, a ≤ X p ∧ X p ≤ b) → (S.card : ℝ) ≤ b-a+K)
    {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P)
    (big : m*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1) < |Y p-Y q|)
    (A) (sub : A ⊆ P) (l u : ℝ) (hl : l ≤ u) (rangeX : ∀ a ∈ A, l ≤ X a ∧ X a ≤ u) :
    (A.card : ℝ) ≤ u-l+K ∧ ((A.image Y).card = m → 2*m+1 ≤ A.card → (A.card : ℝ) ≤ u-l) := by
  classical
  have pos : 0 ≤ K := le_trans (by positivity) hk
  induction A using Finset.strongInductionOn generalizing l u with
  | _ A ih =>
    have incl := image_mono (f:=Y) sub
    rcases lt_or_eq_of_le ((card_le_card incl).trans rows) with less|eq
    · exact ⟨small A sub less l u hl rangeX, fun e => False.elim (less.ne e)⟩
    by_cases sz : 2*m+1 ≤ A.card
    · have bound : (A.card : ℝ) ≤ u-l := by
        by_contra! fail
        have chain := split_interval A X pos rangeX (fun B ss a b le inside =>
          (ih B ss (ss.1.trans sub) a b le inside).1) fail
        have same := eq_of_subset_of_card_le incl (show (P.image Y).card ≤ (A.image Y).card
          by omega)
        have hmem (w) (hw : w ∈ P) : Y w ∈ A.image Y := same.symm ▸ mem_image_of_mem Y hw
        obtain ⟨a,ha,ea⟩ := mem_image.mp (hmem p hp)
        obtain ⟨b,hb,eb⟩ := mem_image.mp (hmem q hq)
        have sa : DistancesSeparated A := fun i j k t hi hj he ht =>
          s i j k t (sub hi) (sub hj) (sub he) (sub ht)
        have lim := row_width sa xy eq.le sz pos chain a ha b hb
        rw [ea,eb] at lim
        exact big.not_ge lim
      exact ⟨by linarith, fun _ _ => bound⟩
    have ct : (A.card : ℝ) ≤ 2*m := by exact_mod_cast (show A.card ≤ 2*m by omega)
    exact ⟨by linarith,fun _ h => False.elim (sz h)⟩

lemma flat_span {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {W : ℝ} (pw : 0 ≤ W)
    (small : ∀ p ∈ P, ∀ q ∈ P, |Y p-Y q| ≤ W)
    {l u : ℝ} (hl : l ≤ u) (rangeX : ∀ p ∈ P, l ≤ X p ∧ X p ≤ u)
    (large : 1024 ≤ (P.card : ℝ)) (thin : W^2*4096 ≤ P.card) :
    (P.card : ℝ)-1 ≤ diam (P : Set ℝ²) ∧ (P.card : ℝ) ≤ u-l+W+1 := by
  have ne : P.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < P.card by linarith))
  obtain ⟨v,hv,minim⟩ := P.exists_min_image Y ne
  have good := strip_bound s X Y xy (l:=Y v) pw (fun p hp =>
    ⟨minim p hp,by linarith [(abs_le.mp (small p hp v hv)).2]⟩) large thin
  have bd : diam (P : Set ℝ²) ≤ u-l+W := by
    apply diam_le_of_forall_dist_le (by linarith)
    intro p hp q hq
    have hor : |X p-X q| ≤ u-l := by
      obtain ⟨a,b⟩ := rangeX p hp
      obtain ⟨c,d⟩ := rangeX q hq
      apply abs_le.mpr; constructor <;> linarith
    have vert := small p hp q hq
    have h := (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hor
    have v' := (sq_le_sq₀ (abs_nonneg _) pw).mpr vert
    rw [sq_abs] at h v'
    nlinarith only [h,v',xy p q,dist_nonneg (x:=p) (y:=q),pw,hl,
      mul_nonneg (sub_nonneg.mpr hl) pw]
  exact ⟨good,by linarith⟩

/- The sharp bound eventually holds on every fixed number of parallel lines.
We also control the horizontal span with an additive constant depending only
on the number of lines, which is required for the induction. -/
set_option maxHeartbeats 1300000 in
theorem parallel_rows (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ P : Finset ℝ², DistancesSeparated P → ∀ X Y : ℝ² → ℝ,
      (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      (P.image Y).card ≤ m →
      (∀ l u : ℝ, l ≤ u → (∀ p ∈ P, l ≤ X p ∧ X p ≤ u) → (P.card : ℝ) ≤ u-l+K) ∧
      (K < P.card → (P.card : ℝ)-1 ≤ diam (P : Set ℝ²)) := by
  classical
  induction m with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro P s X Y xy rows
    have e : P = ∅ := by simpa using rows
    subst P
    simp only [card_empty,Nat.cast_zero]
    exact ⟨fun l u le _ => by linarith, fun h => by linarith⟩
  | succ k ih =>
    obtain ⟨H,ph,ih⟩ := ih
    let m := k+1
    let K := H+2*(m : ℝ)
    let W := (m : ℝ)*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1)
    have hk : 2*(m : ℝ) ≤ K := by unfold K; linarith
    have hk' : H ≤ K := by unfold K; simp
    have pw : 0 ≤ W := by unfold W; positivity
    let R := K+1024+W+W^2*4096
    have r₁ : K ≤ R := by unfold R; nlinarith [sq_nonneg W]
    have r₂ : W+1 ≤ R := by unfold R; nlinarith [sq_nonneg W]
    have r₃ : 1024 ≤ R := by unfold R; nlinarith [sq_nonneg W]
    have r₄ : W^2*4096 ≤ R := by unfold R; linarith
    refine ⟨R,by linarith,?_⟩
    intro P s X Y xy rows
    change (P.image Y).card ≤ m at rows
    by_cases narrow' : ∀ p ∈ P, ∀ q ∈ P, |Y p-Y q| ≤ W
    · constructor
      · intro l u le x
        rcases le_or_gt (P.card : ℝ) R with sz|sz
        · linarith
        have h := (flat_span s xy pw narrow' le x (r₃.trans sz.le) (r₄.trans sz.le)).2
        linarith
      · intro sz
        have np : P.Nonempty := card_pos.mp (by
          exact_mod_cast (show (0:ℝ) < P.card by linarith))
        obtain ⟨p,hp,lo⟩ := P.exists_min_image X np
        obtain ⟨q,hq,hi⟩ := P.exists_max_image X np
        exact (flat_span s xy pw narrow' (lo q hq) (fun a ha => ⟨lo a ha,hi a ha⟩)
          (r₃.trans sz.le) (r₄.trans sz.le)).1
    push Not at narrow'
    obtain ⟨p,hp,q,hq,far⟩ := narrow'
    have lower : ∀ S ⊆ P, (S.image Y).card < m → ∀ a b : ℝ, a ≤ b →
        (∀ z ∈ S, a ≤ X z ∧ X z ≤ b) → (S.card : ℝ) ≤ b-a+K := by
      intro S sub few a b le x
      have sep : DistancesSeparated S := fun i j t d hi hj ht hd =>
        s i j t d (sub hi) (sub hj) (sub ht) (sub hd)
      have h := (ih S sep X Y xy (Nat.le_of_lt_succ few)).1 a b le x
      linarith
    have steps := row_induct s xy rows hk lower hp hq far P (Subset.refl P)
    constructor
    · intro l u le x; exact ((steps l u le x).1.trans (by linarith))
    intro sz
    rcases lt_or_eq_of_le rows with less|eq
    · exact (ih P s X Y xy (Nat.le_of_lt_succ less)).2 (by linarith)
    have size : 2*m+1 ≤ P.card := by
      have h : 2*m < P.card := by exact_mod_cast (show 2*(m : ℝ) < P.card by linarith)
      omega
    let D := diam (P : Set ℝ²)
    obtain ⟨a,ha,minim⟩ := P.exists_min_image X ⟨p,hp⟩
    have lim := steps (X a) (X a+D) (le_add_of_nonneg_right diam_nonneg) (by
      intro z hz
      have d : dist z a ≤ D := dist_le_diam_of_mem P.finite_toSet.isBounded hz ha
      have u : |X z-X a| ≤ dist z a := by
        nlinarith only [xy z a,sq_abs (X z-X a),dist_nonneg (x:=z) (y:=a),
          abs_nonneg (X z-X a),sq_nonneg (Y z-Y a)]
      exact ⟨minim z hz,by linarith [(abs_le.mp u).2]⟩)
    change _ ≤ D
    linarith [(lim.2 eq size)]

lemma hyper_unique {x y u v d e : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (_hu : 0 ≤ u)
    (hv : 0 ≤ v) (hd : 0 < d) (he : 0 < e) (hne : x^2 - y^2 ≠ 0)
    (eq : x^2 - y^2 = u^2 - v^2)
    (a : (x+d)^2 - (y+e)^2 = x^2 - y^2)
    (b : (u+d)^2 - (v+e)^2 = u^2 - v^2) : x = u := by
  by_contra h
  have sub : d * (x-u) = e * (y-v) := by linarith
  have sm : e * (x+u) = d * (y+v) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination e * eq - (y+v) * sub
  have prod : (d-e) * ((d+e) * (y+v+e)) = 0 := by
    linear_combination (e/2) * a + (e/2) * b - d * sm
  have de := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (by positivity))
  subst e
  have xy : x = y := by
    apply mul_left_cancel₀ hd.ne'
    linarith
  exact hne (by rw [xy, sub_self])

/-- On the hyperbola u²-v²=c, a positive step in both coordinates
determines its starting point. Other points are separated in u+v. -/
lemma curve_count (F B : Finset ℝ) (u v : ℝ → ℝ) {c n T : ℝ}
    (hc : c ≠ 0) (hn : 0 ≤ n) (pt : 0 < T)
    (h : ∀ x ∈ F, 0 ≤ u x ∧ u x ≤ n ∧ 0 ≤ v x ∧ v x ≤ n ∧ (u x)^2 - (v x)^2 = c)
    (inc : ∀ x ∈ F, ∀ y ∈ F, x < y → u x < u y ∧ v x < v y ∧
      (u y-u x ≤ T → u y-u x ∈ B) ∧ (v y-v x ≤ T → v y-v x ∈ B)) :
    T*F.card ≤ 2*n + T*(1+(B.card : ℝ)^2) := by
  classical
  let R := fun x => ∃ y ∈ F, x < y ∧ u y-u x ≤ T ∧ v y-v x ≤ T
  let D := F.filter R
  let G := F.filter (fun x => ¬R x)
  have sum : (D.card : ℝ)+G.card = F.card := by
    exact_mod_cast (show D.card+G.card=F.card from card_filter_add_card_filter_not R)
  have close (x) (hx : x ∈ D) : ∃ d e : ℝ, (d,e) ∈ B ×ˢ B ∧ 0 < d ∧ 0 < e ∧
      (u x+d)^2-(v x+e)^2 = c := by
    obtain ⟨hx',y,hy,lt,l,r⟩ := mem_filter.mp hx
    obtain ⟨hu,hv,mu,mv⟩ := inc x hx' y hy lt
    refine ⟨u y-u x,v y-v x,mem_product.mpr ⟨mu l,mv r⟩,sub_pos.mpr hu,sub_pos.mpr hv,?_⟩
    simpa using (h y hy).2.2.2.2
  choose! d e he using close
  have Dcard : D.card ≤ (B ×ˢ B).card := by
    apply card_le_card_of_injOn (fun x => (d x,e x)) (fun x hx => (he x hx).1)
    intro x hx y hy same
    have dx := congrArg Prod.fst same
    have dy := congrArg Prod.snd same
    change d x = d y at dx
    change e x = e y at dy
    obtain ⟨_,hd,hp,fx⟩ := he x hx
    obtain ⟨_,_,_,fy⟩ := he y hy
    rw [← dx,← dy] at fy
    have xf := (mem_filter.mp (show x ∈ D from hx)).1
    have yf := (mem_filter.mp (show y ∈ D from hy)).1
    obtain ⟨a,_,b,_,f⟩ := h x xf
    obtain ⟨a',_,b',_,g⟩ := h y yf
    have eq := hyper_unique a b a' b' hd hp (f.trans_ne hc) (f.trans g.symm)
      (fx.trans f.symm) (fy.trans g.symm)
    exact le_antisymm (le_of_not_gt (fun h' => (inc y yf x xf h').1.ne eq.symm))
      (le_of_not_gt (fun h' => (inc x xf y yf h').1.ne eq))
  have dc : (D.card : ℝ) ≤ (B.card : ℝ)^2 := by
    rw [card_product] at Dcard
    rw [sq]; exact_mod_cast Dcard
  have apart (x) (hx : x ∈ G) (y) (hy : y ∈ G) (lt : x < y) :
      T ≤ u y+v y-(u x+v x) := by
    obtain ⟨hs,nr⟩ := mem_filter.mp hx
    have hy' := (mem_filter.mp hy).1
    obtain ⟨a,b,_⟩ := inc x hs y hy' lt
    by_contra! no
    exact nr ⟨y,hy',lt,by linarith,by linarith⟩
  have gc := interval G (fun x => u x+v x) pt (by
    intro x hx y hy ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact le_abs.mpr (Or.inr (by linarith [apart x hx y hy lt]))
    exact le_abs.mpr (Or.inl (apart y hy x hx gt)))
    0 (2*n) (by linarith) (by
      intro x hx
      obtain ⟨l,r,k,m,_⟩ := h x (mem_filter.mp hx).1
      constructor <;> linarith)
  rw [← sum]
  linarith [mul_le_mul_of_nonneg_left dc pt.le]

/-- On one side of the perpendicular foot, increasing radii force increasing
horizontal distances. Their increments are realized distances on the line. -/
lemma match_step {S : Finset ℝ²} {X Y : ℝ² → ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0) {T : ℝ} {B : Finset ℝ}
    (mem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q ≤ T → dist p q ∈ B)
    {p a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    (lt : dist p a < dist p b) (side : X p-X a < 0 ↔ X p-X b < 0) :
    |X p-X a| < |X p-X b| ∧
    (|X p-X b| - |X p-X a| ≤ T → |X p-X b| - |X p-X a| ∈ B) := by
  have inc := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr lt
  rw [xy,xy,line a ha,line b hb] at inc
  have step : |X p-X a| < |X p-X b| := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    linarith only [inc]
  have eq : |X p-X b| - |X p-X a| = dist a b := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr step.le) dist_nonneg).mp
    rw [xy,line a ha,line b hb]
    by_cases h : X p-X a < 0
    · rw [abs_of_neg h,abs_of_neg (side.mp h)]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h),abs_of_nonneg (le_of_not_gt (mt side.mpr h))]
      ring
  refine ⟨step,?_⟩
  rw [eq]
  exact mem a ha b hb (fun e => lt.ne (by rw [e]))

/-- Common pinned radii to a line, split by the two sides of each perpendicular foot. -/
lemma match_count {A S : Finset ℝ²} (sub : S ⊆ A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0) {n T : ℝ} (hn : 0 ≤ n) (pt : 0 < T)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n) {B : Finset ℝ}
    (mem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q ≤ T → dist p q ∈ B)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (ne : (Y p)^2 ≠ (Y q)^2) :
    T*((S.image (dist p) ∩ S.image (dist q)).card : ℝ) ≤ 4*(2*n + T*(1+(B.card : ℝ)^2)) := by
  classical
  let F := S.image (dist p) ∩ S.image (dist q)
  have lp (x) (hx : x ∈ F) : ∃ a ∈ S, dist p a = x :=
    mem_image.mp (mem_inter.mp hx).1
  have lq (x) (hx : x ∈ F) : ∃ b ∈ S, dist q b = x :=
    mem_image.mp (mem_inter.mp hx).2
  choose! a ha da using lp
  choose! b hb db using lq
  let u := fun x => |X p-X (a x)|
  let v := fun x => |X q-X (b x)|
  let code := fun x => (decide (X p-X (a x) < 0),decide (X q-X (b x) < 0))
  let G := fun i => F.filter (fun x => code x = i)
  have single (i : Bool × Bool) :
      T*((G i).card : ℝ) ≤ 2*n + T*(1+(B.card : ℝ)^2) := by
    refine curve_count (G i) B u v (sub_ne_zero.mpr ne.symm) hn pt ?_ ?_
    · intro x hx
      have fx := (mem_filter.mp hx).1
      have ea := xy p (a x)
      have eb := xy q (b x)
      rw [line _ (ha x fx),sub_zero,da x fx] at ea
      rw [line _ (hb x fx),sub_zero,db x fx] at eb
      have xn : x ≤ n := (da x fx).symm.trans_le (top p hp _ (sub (ha x fx)))
      have xn' : x ≤ n := (db x fx).symm.trans_le (top q hq _ (sub (hb x fx)))
      unfold u v
      refine ⟨abs_nonneg _,?_,abs_nonneg _,?_,?_⟩
      · apply (sq_le_sq₀ (abs_nonneg _) hn).mp
        rw [sq_abs]
        nlinarith only [ea,xn,hn,sq_nonneg (Y p),show 0 ≤ x by rw [← da x fx]; exact dist_nonneg]
      · apply (sq_le_sq₀ (abs_nonneg _) hn).mp
        rw [sq_abs]
        nlinarith only [eb,xn',hn,sq_nonneg (Y q),show 0 ≤ x by rw [← db x fx]; exact dist_nonneg]
      · rw [sq_abs,sq_abs]
        linarith only [ea,eb]
    · intro x hx y hy lt
      obtain ⟨fx,cx⟩ := mem_filter.mp hx
      obtain ⟨fy,cy⟩ := mem_filter.mp hy
      have eq := cx.trans cy.symm
      unfold code at eq
      simp only [Prod.mk.injEq,decide_eq_decide] at eq
      have l := match_step xy line mem (ha x fx) (ha y fy) (p:=p)
        (by rw [da x fx,da y fy]; exact lt) eq.1
      have r := match_step xy line mem (hb x fx) (hb y fy) (p:=q)
        (by rw [db x fx,db y fy]; exact lt) eq.2
      exact ⟨l.1,r.1,l.2,r.2⟩
  have sumF : F.card = ∑ i : Bool × Bool, (G i).card :=
    card_eq_sum_card_fiberwise (f:=code) (s:=F) (t:=univ) (fun x _ => mem_univ _)
  change T*(F.card : ℝ) ≤ _
  rw [sumF,Nat.cast_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Bool × Bool, (2*n + T*(1+(B.card : ℝ)^2)) := sum_le_sum (fun i _ => single i)
    _ = _ := by norm_num; ring

lemma list_count {α : Type*} (P : Finset α) (L : α → Finset ℝ) (F : Finset ℝ)
    {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (bound : (F.card : ℝ) ≤ n)
    (sub : ∀ p ∈ P, L p ⊆ F) (large : ∀ p ∈ P, n ≤ t*(L p).card)
    (small : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*t^2*((L p ∩ L q).card : ℝ) ≤ n) :
    (P.card : ℝ) ≤ 2*t^2 := by
  classical
  let f := fun (p : α) (z : ℝ) => if z ∈ L p then (1 : ℝ) else 0
  let w := fun z => ∑ p ∈ P, f p z
  have count (S : Finset ℝ) (hs : S ⊆ F) :
      (∑ z ∈ F, if z ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  have low : (P.card : ℝ)*n ≤ t * ∑ z ∈ F, w z := by
    unfold w
    rw [sum_comm,mul_sum]
    have h := sum_le_sum (s:=P) (f:=fun _ => n) (g:=fun p => t * ∑ z ∈ F, f p z)
      (fun p hp => by
        unfold f
        rw [count (L p) (sub p hp)]
        exact large p hp)
    simpa only [sum_const,nsmul_eq_mul] using h
  have cross (p) (hp : p ∈ P) (q) (hq : q ∈ P) :
      2*t^2 * (∑ z ∈ F, f p z * f q z) ≤ n + if p=q then 2*t^2*n else 0 := by
    have he : (∑ z ∈ F, f p z * f q z) = ((L p ∩ L q).card : ℝ) := by
      rw [← count (L p ∩ L q) ((inter_subset_left).trans (sub p hp))]
      apply sum_congr rfl
      intro z _
      simp only [f,mem_inter]
      split_ifs <;> simp_all only [and_self, and_true, and_false,
        mul_zero,mul_one,not_true_eq_false]
    rw [he]
    by_cases eq : p=q
    · subst q
      rw [if_pos rfl, inter_self]
      have cp : ((L p).card : ℝ) ≤ n :=
        (Nat.cast_le.mpr (card_le_card (sub p hp))).trans bound
      exact le_trans (mul_le_mul_of_nonneg_left cp (by positivity : 0 ≤ 2*t^2))
        (le_add_of_nonneg_left hn.le)
    rw [if_neg eq,add_zero]
    exact small p hp q hq eq
  have expansion : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ∑ z ∈ F, f p z * f q z := by
    simp only [w,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have up : 2*t^2 * (∑ z ∈ F, w z ^ 2) ≤ (P.card : ℝ)*(P.card*n+2*t^2*n) := by
    rw [expansion,mul_sum]
    have per (p) (hp : p ∈ P) :
        2*t^2 * (∑ q ∈ P, ∑ z ∈ F, f p z * f q z) ≤ P.card*n+2*t^2*n := by
      rw [mul_sum]
      have h := sum_le_sum (cross p hp)
      simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hp] using h
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum per
  have cs : (∑ z ∈ F, w z)^2 ≤ n * ∑ z ∈ F, w z^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=F) (f:=w)).trans
      (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))
  by_cases h : P.card = 0
  · rw [h,Nat.cast_zero]; positivity
  have pm : (0:ℝ) < P.card := by exact_mod_cast (Nat.pos_of_ne_zero h)
  have h1 := pow_le_pow_left₀ (show 0 ≤ (P.card : ℝ)*n by positivity) low 2
  have h2 := mul_le_mul_of_nonneg_left cs (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left up hn.le
  apply le_of_mul_le_mul_left _ (show 0 < (P.card : ℝ)*n^2 by positivity)
  linarith only [h1,h2,h3]

lemma line_list {S : Finset ℝ²} {X Y : ℝ² → ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0) (p : ℝ²) :
    S.card ≤ 2*(S.image (dist p)).card := by
  classical
  apply card_le_mul_card_image_of_maps_to (fun z hz => mem_image_of_mem (dist p) hz)
  intro r _
  let F := S.filter (fun z => dist p z = r)
  have eq (u) (hu : u ∈ F) (v) (hv : v ∈ F) (side : X p-X u < 0 ↔ X p-X v < 0) :
      u = v := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    obtain ⟨c,d⟩ := mem_filter.mp hv
    have u1 := xy p u
    have v1 := xy p v
    rw [b,line u a] at u1
    rw [d,line v c] at v1
    have h : X p-X u = X p-X v := abs_inj (by linarith only [u1,v1]) side
    have he := xy u v
    rw [line u a,line v c,show X u = X v by linarith only [h]] at he
    exact dist_eq_zero.mp (by nlinarith only [he])
  let neg := fun z => X p-X z < 0
  have a : (F.filter neg).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    eq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      (iff_of_true (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have b : (F.filter (fun z => ¬neg z)).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    eq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      (iff_of_false (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have sum := card_filter_add_card_filter_not (s:=F) neg
  change F.card ≤ 2
  omega

lemma row_frame {S : Finset ℝ²} (col : Collinear ℝ (S : Set ℝ²)) (hs : 1 < S.card) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ w ∈ S, Y w = 0 := by
  obtain ⟨z,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  have vn : v ≠ 0 := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hs
    obtain ⟨t,ht⟩ := hv x hx
    obtain ⟨u,hu⟩ := hv y hy
    intro vz
    exact ne (by rw [ht,hu,vz,smul_zero,smul_zero])
  have en : ‖v‖^2 = v 0^2+v 1^2 := by simpa using sqdist v 0
  have pos := norm_pos_iff.mpr vn
  refine ⟨fun p => ((p 0-z 0)*v 0+(p 1-z 1)*v 1)/‖v‖,
    fun p => ((p 0-z 0)*v 1-(p 1-z 1)*v 0)/‖v‖,?_,?_⟩
  · intro p q
    rw [sqdist]
    field_simp
    rw [en]; ring
  · intro w hw
    obtain ⟨t,eq⟩ := hv w hw
    rw [eq,vadd_eq_add]
    apply div_eq_zero_iff.mpr; left; simp; ring

/-- If the projected line holds a fraction at least 2/t of the points,
the whole configuration uses at most 4t² rows, once n dominates a polynomial in t. -/
lemma rich_rows {A S : Finset ℝ²} (s : DistancesSeparated A) (sub : S ⊆ A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0)
    {t n : ℝ} (ht : 1 ≤ t) (hn : 0 < n)
    (sz : 32*t^2*(1+(32*t^2)^2) ≤ n) (big : 2*n ≤ t*S.card)
    (bad : diam (A : Set ℝ²) < n-1) : ((A.image Y).card : ℝ) ≤ 4*t^2 := by
  classical
  let D := diam (A : Set ℝ²)
  let F := (A ×ˢ A).image (fun x => dist x.1 x.2)
  let T := 32*t^2
  let B := F.filter (fun z => 1 ≤ z ∧ z ≤ T)
  have pt : 0 < T := by unfold T; nlinarith
  have top (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have dn : 0 ≤ D := diam_nonneg
  change D < n-1 at bad
  have fd (x) (hx : x ∈ F) : ∃ p ∈ A, ∃ q ∈ A, x = dist p q := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
    exact ⟨p,(mem_product.mp hpq).1,q,(mem_product.mp hpq).2,rfl⟩
  have fs (x) (hx : x ∈ F) (y) (hy : y ∈ F) (ne : x ≠ y) : 1 ≤ |x-y| := by
    obtain ⟨p,hp,q,hq,rfl⟩ := fd x hx
    obtain ⟨i,hi,j,hj,rfl⟩ := fd y hy
    exact s p q i j hp hq hi hj ne
  have fc : (F.card : ℝ) ≤ n := by
    have g := interval F id one_pos fs 0 D (by linarith) (by
      intro z hz
      obtain ⟨p,hp,q,hq,rfl⟩ := fd z hz
      exact ⟨dist_nonneg,top p hp q hq⟩)
    linarith
  have bc : (B.card : ℝ) ≤ T := by
    have g := interval B id one_pos (fun p hp q hq => fs p (mem_filter.mp hp).1
      q (mem_filter.mp hq).1) 1 T (by linarith) (fun z hz => (mem_filter.mp hz).2)
    linarith
  have mem (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ∈ F :=
    mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
  have bm (p) (hp : p ∈ S) (q) (hq : q ∈ S) (ne : p ≠ q) (lo : dist p q ≤ T) :
      dist p q ∈ B := mem_filter.mpr
    ⟨mem p (sub hp) q (sub hq),positive_gap s (sub hp) (sub hq) ne,lo⟩
  let Z := (A.image Y).image (fun y => y^2)
  have pick (z) (hz : z ∈ Z) : ∃ p ∈ A, (Y p)^2 = z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact ⟨p,hp,rfl⟩
  choose! f hf ef using pick
  let L := fun z => S.image (dist (f z))
  have count : (Z.card : ℝ) ≤ 2*t^2 := by
    apply list_count Z L F hn ht fc
    · intro z hz d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      exact mem _ (hf z hz) _ (sub hp)
    · intro z hz
      have h : (S.card : ℝ) ≤ 2*(L z).card := by exact_mod_cast line_list xy line (f z)
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t)]
    intro z hz w hw ne
    have g := match_count sub xy line hn.le pt (fun p hp q hq =>
      (top p hp q hq).trans (show D ≤ n by linarith)) bm (hf z hz) (hf w hw)
      (by rw [ef z hz,ef w hw]; exact ne)
    have u := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity : 0 ≤ (B.card : ℝ)) pt.le).mpr bc) pt.le
    change T*(1+T^2) ≤ n at sz
    change T*((L z ∩ L w).card : ℝ) ≤ _ at g
    unfold T at g u sz
    linarith only [hn,g,u,sz]
  have sizes : (A.image Y).card ≤ 2*Z.card := by
    apply card_le_mul_card_image (f:=fun y : ℝ => y^2)
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    apply le_trans _ (card_le_two (a:=p) (b:= -p))
    apply card_le_card
    intro y hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hy).2 with h|h <;> simp [h]
  have zc : ((A.image Y).card : ℝ) ≤ 2*Z.card := by exact_mod_cast sizes
  linarith only [zc,count]

/-- No positive limiting proportion of the points of a counterexample can be collinear. -/
theorem positive_proportion (c : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A →
      diam (A : Set ℝ²) < (n : ℝ)-1 →
      ∀ S ⊆ A, Collinear ℝ (S : Set ℝ²) → c*S.card < n := by
  classical
  let t : ℝ := 2*c
  have ht : 1 ≤ t := by
    have h : (1:ℝ) ≤ c := by exact_mod_cast hc
    unfold t; linarith
  let m := 4*(2*c)^2
  obtain ⟨K,pk,hK⟩ := parallel_rows m
  obtain ⟨N,Nhigh⟩ := exists_nat_gt (max K (32*t^2*(1+(32*t^2)^2)))
  filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_gt_atTop c] with n hn cn
  intro A hA s bad S sub col
  have lim := Nhigh.trans_le (Nat.cast_le (α:=ℝ) |>.mpr hn)
  obtain ⟨kl,ll⟩ := max_lt_iff.mp lim
  by_contra! big
  have ns : 1 < S.card := by
    by_contra! one
    exact cn.not_ge (big.trans (by simpa using Nat.mul_le_mul_left c one))
  obtain ⟨X,Y,xy,line⟩ := row_frame col ns
  have huge : 2*(n : ℝ) ≤ t*S.card := by
    have b : (n : ℝ) ≤ (c : ℝ)*S.card := by exact_mod_cast big
    unfold t; linarith
  have bd := rich_rows s sub xy line ht (by linarith : 0 < (n : ℝ)) ll.le huge bad
  have mc : (A.image Y).card ≤ m := by
    unfold t at bd
    unfold m
    exact_mod_cast bd
  have sharp := (hK A s X Y xy mc).2 (by rw [hA]; exact kl)
  rw [hA] at sharp
  exact bad.not_ge sharp

/-- The square root of twice the greatest distance on a row bounds vertical gaps. -/
lemma grid_axis {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2) :
    ∃ R : ℝ² → ℝ, ∀ p ∈ A, 0 ≤ R p ∧
      (∀ q ∈ A, Y q = Y p → 2*|X p-X q| ≤ R p^2) ∧
      (∃ q ∈ A, Y q = Y p ∧ R p^2 = 2*|X p-X q|) ∧
      (∀ q ∈ A, X q = X p → p ≠ q → R p ≤ |Y p-Y q|) := by
  classical
  have ex (p) (hp : p ∈ A) : ∃ q ∈ A, Y q = Y p ∧
      ∀ z ∈ A, Y z = Y p → |X p-X z| ≤ |X p-X q| := by
    let T := A.filter (fun z => Y z = Y p)
    obtain ⟨q,hq,hm⟩ := T.exists_max_image (fun z => |X p-X z|)
      ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,
      fun z hz h => hm z (mem_filter.mpr ⟨hz,h⟩)⟩
  choose! f hf using ex
  refine ⟨fun p => Real.sqrt (2*|X p-X (f p)|),?_⟩
  intro p hp
  obtain ⟨ha,hb,hc⟩ := hf p hp
  have eq := Real.sq_sqrt (show 0 ≤ 2*|X p-X (f p)| by positivity)
  refine ⟨Real.sqrt_nonneg _,fun q hq h => by linarith only [eq,hc q hq h],
    ⟨f p,ha,hb,eq⟩,?_⟩
  intro q hq hx ne
  have h := xy p (f p)
  rw [hb] at h
  have d : dist p (f p) = |X p-X (f p)| := by
    nlinarith only [h,sq_abs (X p-X (f p)),abs_nonneg (X p-X (f p)),
      dist_nonneg (x:=p) (y:=f p)]
  have hh : dist q (f p)^2 = dist p (f p)^2 + (Y p-Y q)^2 := by
    rw [xy q (f p),xy p (f p),hx,hb]
    ring
  have hpq := xy p q
  rw [hx] at hpq
  have lt : dist p (f p) < dist q (f p) := by
    nlinarith only [hh,hpq,positive_gap s hp hq ne,
      dist_nonneg (x:=q) (y:=f p),dist_nonneg (x:=p) (y:=f p)]
  have step := s q (f p) p (f p) hq ha hp ha (ne_of_gt lt)
  rw [abs_of_pos (sub_pos.mpr lt)] at step
  apply Real.sqrt_le_iff.mpr
  refine ⟨abs_nonneg _,?_⟩
  rw [sq_abs,← d]
  nlinarith only [hh,step,dist_nonneg (x:=p) (y:=f p),
    sq_nonneg (dist q (f p)-dist p (f p)-1)]

lemma grid_ray (T : Finset ℝ²) (R w : ℝ² → ℝ) {a b c : ℝ}
    (lo : a ≤ b) (pos : 0 ≤ c)
    (inside : ∀ p ∈ T, a ≤ R p ∧ R p ≤ b)
    (cap : ∀ p ∈ T, w p ≤ 2)
    (step : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → R q ≤ R p → w p ≤ c*(R p-R q)) :
    ∑ p ∈ T, w p ≤ 2+c*(b-a) := by
  classical
  induction T using Finset.strongInductionOn generalizing b with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with emp|ne
    · rw [emp,sum_empty]
      exact add_nonneg (by norm_num) (mul_nonneg pos (sub_nonneg.mpr lo))
    obtain ⟨p,hp,hpmin⟩ := T.exists_max_image R ne
    rw [← add_sum_erase T w hp]
    rcases (T.erase p).eq_empty_or_nonempty with emp|ne'
    · rw [emp,sum_empty,add_zero]
      exact (cap p hp).trans (le_add_of_nonneg_right (mul_nonneg pos (sub_nonneg.mpr lo)))
    obtain ⟨q,hq,hqmin⟩ := (T.erase p).exists_max_image R ne'
    have cc := ih (T.erase p) (erase_ssubset hp) (b:=R q) (inside q (mem_of_mem_erase hq)).1
      (fun u hu => ⟨(inside u (mem_of_mem_erase hu)).1,hqmin u hu⟩)
      (fun u hu => cap u (mem_of_mem_erase hu)) (fun u hu v hv =>
        step u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    have st := step p hp q (mem_of_mem_erase hq) (Ne.symm (mem_erase.mp hq).1)
      (hpmin q (mem_of_mem_erase hq))
    have wa := mul_le_mul_of_nonneg_left (inside p hp).2 pos
    linarith only [cc,st,wa]

lemma grid_weight {a b t w : ℝ}  (tb : 0 ≤ b) (d : b < a)
    (ht : 0 < t) (hu : 2*w ≤ a^2-b^2) :
    (if a=0 then 2 else min 2 (t*w/a)) ≤ t*(a-b) := by
  have h : 0 < a := tb.trans_lt d
  rw [if_neg h.ne']
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ h,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  nlinarith only [hu,sq_nonneg (a-b)]

lemma grid_total (R U : ℝ² → ℝ) (A : Finset ℝ²) {t : ℝ} (ht : 0 < t)
    (hr : ∀ p ∈ A, 0 ≤ R p) (hu : ∀ p ∈ A, 0 ≤ U p) :
    2*(A.card : ℝ) ≤
      (∑ p ∈ A, if R p = 0 then 2 else min 2 (t*U p/R p)) +
      (∑ p ∈ A, if U p = 0 then 2 else min 2 (t⁻¹*R p/U p)) := by
  rw [← sum_add_distrib]
  have point (p) (hp : p ∈ A) : 2 ≤
      (if R p = 0 then 2 else min 2 (t*U p/R p)) +
      (if U p = 0 then 2 else min 2 (t⁻¹*R p/U p)) := by
    have a := hr p hp
    have b := hu p hp
    split_ifs with h g k
    · norm_num
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
    have ra : 0 < R p := lt_of_le_of_ne a (Ne.symm h)
    have ua : 0 < U p := lt_of_le_of_ne b (Ne.symm k)
    by_cases l : 2 ≤ t*U p/R p
    · rw [min_eq_left l]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right (le_of_not_ge l)]
    by_cases u : 2 ≤ t⁻¹*R p/U p
    · rw [min_eq_left u]
      exact le_add_of_nonneg_left (by positivity)
    rw [min_eq_right (le_of_not_ge u)]
    field_simp
    nlinarith only [sq_nonneg (t*U p-R p)]
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum point

lemma grid_sum {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {R U : ℝ² → ℝ}
    (hr : ∀ p ∈ A, 0 ≤ R p ∧
      (∀ q ∈ A, Y q = Y p → 2*|X p-X q| ≤ R p^2) ∧
      (∃ q ∈ A, Y q = Y p ∧ R p^2 = 2*|X p-X q|) ∧
      (∀ q ∈ A, X q = X p → p ≠ q → R p ≤ |Y p-Y q|))
    (hu : ∀ p ∈ A, ∀ q ∈ A, Y q = Y p → p ≠ q → U p ≤ |X p-X q|)
    {t : ℝ} (ht : 0 < t) :
    (∑ p ∈ A, if R p = 0 then 2 else min 2 (t*U p/R p)) ≤
      (A.image Y).card * (4 + 2*t*(Real.sqrt 2-1)*Real.sqrt (diam (A : Set ℝ²))) := by
  classical
  let D := diam (A : Set ℝ²)
  let w := fun p => if R p=0 then 2 else min 2 (t*U p/R p)
  have row (y) (hy : y ∈ A.image Y) :
      (∑ p ∈ A.filter (fun p => Y p=y), w p) ≤ 4+2*t*(Real.sqrt 2-1)*Real.sqrt D := by
    let T := A.filter (fun p => Y p = y)
    have sub : T ⊆ A := filter_subset _ _
    have yy (p) (hp : p ∈ T) : Y p = y := (mem_filter.mp hp).2
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hy
    have ne : T.Nonempty := ⟨z,mem_filter.mpr ⟨hz,hz'⟩⟩
    obtain ⟨a,ha,low⟩ := T.exists_min_image X ne
    obtain ⟨b,hb,high⟩ := T.exists_max_image X ne
    have eq (p) (hp : p ∈ T) (q) (hq : q ∈ T) : |X p-X q| = dist p q := by
      have h := xy p q
      rw [yy p hp,yy q hq] at h
      nlinarith only [h,sq_abs (X p-X q),abs_nonneg (X p-X q),
        dist_nonneg (x:=p) (y:=q)]
    let L := X b-X a
    have lp : 0 ≤ L := sub_nonneg.mpr (low b hb)
    have ld : L ≤ D := by
      have h := eq b hb a ha
      rw [abs_of_nonneg lp] at h
      exact h.trans_le (dist_le_diam_of_mem A.finite_toSet.isBounded (sub hb) (sub ha))
    have reach (p) (hp : p ∈ T) :
        R p^2 = 2*max (X p-X a) (X b-X p) := by
      obtain ⟨_,ge,⟨q,hq,hq',h⟩,_⟩ := hr p (sub hp)
      have aq := ge a (sub ha) ((yy a ha).trans (yy p hp).symm)
      have bq := ge b (sub hb) ((yy b hb).trans (yy p hp).symm)
      rw [abs_of_nonneg (sub_nonneg.mpr (low p hp))] at aq
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (high p hp))] at bq
      have mq : q ∈ T := mem_filter.mpr ⟨hq,hq'.trans (yy p hp)⟩
      have bound : |X p-X q| ≤ max (X p-X a) (X b-X p) := by
        apply abs_le.mpr
        constructor
        · linarith only [high q mq, le_max_right (X p-X a) (X b-X p)]
        · linarith only [low q mq, le_max_left (X p-X a) (X b-X p)]
      rcases le_total (X p-X a) (X b-X p) with l|l
      · rw [max_eq_right l] at bound ⊢; linarith only [bound,bq,h]
      · rw [max_eq_left l] at bound ⊢; linarith only [bound,aq,h]
    let neg := fun p => X p-X a ≤ X b-X p
    have half (S : Finset ℝ²) (ss : S ⊆ T)
        (side : ∀ p ∈ S, ∀ q ∈ S, neg p ↔ neg q) :
        (∑ p ∈ S, w p) ≤ 2+t*(Real.sqrt (2*L)-Real.sqrt L) := by
      apply grid_ray S R w (Real.sqrt_le_sqrt (by linarith only [lp])) ht.le
      · intro p hp
        have h := reach p (ss hp)
        have l := low p (ss hp)
        have r := high p (ss hp)
        have u : L ≤ R p^2 ∧ R p^2 ≤ 2*L := by
          unfold L
          rcases le_total (X p-X a) (X b-X p) with i|i
          · rw [max_eq_right i] at h; constructor <;> linarith only [h,l,r,i]
          rw [max_eq_left i] at h; constructor <;> linarith only [h,l,r,i]
        exact ⟨Real.sqrt_le_iff.mpr ⟨(hr p (sub (ss hp))).1,u.1⟩,
          (Real.le_sqrt (hr p (sub (ss hp))).1 (by positivity)).mpr u.2⟩
      · intro p _
        unfold w
        split_ifs
        · exact le_rfl
        exact min_le_left _ _
      intro p hp q hq npq rqp
      have pT := ss hp
      have qT := ss hq
      have d := (positive_gap s (sub pT) (sub qT) npq).trans_eq (eq p pT q qT).symm
      have e := reach p pT
      have f := reach q qT
      have rq := (hr q (sub qT)).1
      have red := pow_le_pow_left₀ rq rqp 2
      have id : R p^2-R q^2 = 2*|X p-X q| := by
        by_cases i : neg p
        · have j := (side p hp q hq).mp i
          rw [max_eq_right i] at e
          rw [max_eq_right j] at f
          rw [abs_of_nonpos (by linarith only [e,f,red] : X p-X q ≤ 0)]
          linarith only [e,f]
        have j := mt (side p hp q hq).mpr i
        rw [max_eq_left (le_of_not_ge i)] at e
        rw [max_eq_left (le_of_not_ge j)] at f
        rw [abs_of_nonneg (by linarith only [e,f,red] : 0 ≤ X p-X q)]
        linarith only [e,f]
      have lt : R q < R p := lt_of_le_of_ne rqp (fun z => by rw [z] at id; linarith only [d,id])
      apply grid_weight rq lt ht
      have z := hu p (sub pT) q (sub qT) ((yy q qT).trans (yy p pT).symm) npq
      linarith only [z,id]
    have ll := half (T.filter neg) (filter_subset _ _) (fun p hp q hq =>
      iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2)
    have rr := half (T.filter (fun p => ¬neg p)) (filter_subset _ _) (fun p hp q hq =>
      iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2)
    change (∑ p ∈ T, w p) ≤ _
    rw [← sum_filter_add_sum_filter_not T neg w]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at ll rr
    have rt : 1 ≤ Real.sqrt 2 := by
      apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      norm_num
    have lim := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ld)
      (mul_nonneg ht.le (sub_nonneg.mpr rt))
    linarith only [ll,rr,lim]
  have h := sum_le_sum row
  rw [sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem Y hp),sum_const,nsmul_eq_mul] at h
  exact h

lemma grid_balance {n m k D : ℝ} (hm : 0 < m) (hk : 0 < k)
    (estimate : ∀ t : ℝ, 0 < t → 2*n ≤ m*(4+2*t*(Real.sqrt 2-1)*Real.sqrt D) +
      k*(4+2*t⁻¹*(Real.sqrt 2-1)*Real.sqrt D)) :
    n ≤ 2*(k+m)+2*(Real.sqrt 2-1)*Real.sqrt (k*m*D) := by
  let t := Real.sqrt (k*m) / m
  have pos : 0 < t := by unfold t; positivity
  have eq : t*m = Real.sqrt (k*m) := div_mul_cancel₀ _ hm.ne'
  have eq' : t⁻¹*k = Real.sqrt (k*m) := by
    rw [inv_mul_eq_div, div_eq_iff pos.ne']
    unfold t
    rw [← mul_div_assoc,← sq,Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ hm.ne']
  have a := congrArg (fun x => x*(Real.sqrt 2-1)*Real.sqrt D) eq
  have b := congrArg (fun x => x*(Real.sqrt 2-1)*Real.sqrt D) eq'
  rw [Real.sqrt_mul (by positivity : 0 ≤ k*m)]
  linarith only [a,b,estimate t pos]

/-- Occupancy bound for arbitrary real rows and columns in an orthonormal frame. -/
theorem grid_bound {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2) :
    (A.card : ℝ) ≤ 2*(((A.image X).card : ℝ)+(A.image Y).card) +
      2*(Real.sqrt 2-1)*Real.sqrt (((A.image X).card : ℝ)*(A.image Y).card*diam (A : Set ℝ²)) := by
  classical
  rcases A.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  have yx (p q) : dist p q ^ 2 = (Y p-Y q)^2+(X p-X q)^2 := by
    rw [xy p q,add_comm]
  obtain ⟨R,hr⟩ := grid_axis s X Y xy
  obtain ⟨U,hu⟩ := grid_axis s Y X yx
  apply grid_balance (by exact_mod_cast card_pos.mpr (ne.image Y))
    (by exact_mod_cast card_pos.mpr (ne.image X))
  intro t ht
  have l := grid_sum s X Y xy hr (U:=U) (fun p hp => (hu p hp).2.2.2) ht
  have r := grid_sum s Y X yx hu (U:=R) (fun p hp => (hr p hp).2.2.2) (inv_pos.mpr ht)
  exact (grid_total R U A ht (fun p hp => (hr p hp).1)
    (fun p hp => (hu p hp).1)).trans (add_le_add l r)

lemma grid_occupancy {n k m D : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ D)
    (dense : 7*k*m ≤ 10*n) (few : 300*(k+m) ≤ n)
    (h : n ≤ 2*(k+m)+2*(Real.sqrt 2-1)*Real.sqrt (k*m*D)) :
    n-1 ≤ D := by
  by_contra! bad
  have coeff : 2*(Real.sqrt 2-1) ≤ 83/100 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2 : ℝ)]
  have est := mul_le_mul_of_nonneg_right coeff (Real.sqrt_nonneg (k*m*D))
  have a : 149*n ≤ (249/2)*Real.sqrt (k*m*D) := by linarith only [est,h,few]
  have b : k*m*D ≤ (10/7)*n^2 := by
    linarith only [mul_le_mul_of_nonneg_right dense hd,
      mul_le_mul_of_nonneg_left (show D ≤ n by linarith) hn]
  have c := pow_le_pow_left₀ (show 0 ≤ 149*n by positivity) a 2
  rw [mul_pow,mul_pow] at c
  have pos : 0 < n^2 := by
    have : 0 < n := by linarith
    positivity
  linarith only [b,c,Real.sq_sqrt (show 0 ≤ k*m*D by
    by_contra! neg
    rw [Real.sqrt_eq_zero_of_nonpos neg.le] at a
    linarith),pos]

theorem grid_sharp {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (dense : 7*(A.image X).card*(A.image Y).card ≤ 10*A.card)
    (few : 300*((A.image X).card+(A.image Y).card) ≤ A.card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  exact grid_occupancy (Nat.cast_nonneg _) diam_nonneg
    (by exact_mod_cast dense) (by exact_mod_cast few) (grid_bound s X Y xy)

/-- An asymptotic consequence for orthogonal grids, including highly skewed aspect ratios. -/
theorem occupied_grid :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      7*(A.image X).card*(A.image Y).card ≤ 10*n →
      (n : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  obtain ⟨K,pk,rows⟩ := parallel_rows 1000
  obtain ⟨N,hN⟩ := exists_nat_gt K
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro A hc s X Y xy high
  subst n
  have size : K < A.card := hN.trans_le (Nat.cast_le.mpr hn)
  rcases le_or_gt (A.image Y).card 1000 with few|many
  · exact (rows A s X Y xy few).2 size
  rcases le_or_gt (A.image X).card 1000 with small|large
  · exact (rows A s Y X (by intro p q; rw [xy,add_comm]) small).2 size
  apply grid_sharp s X Y xy high
  have xx : 1000*(A.image X).card ≤ (A.image X).card*(A.image Y).card := by
    rw [mul_comm 1000]; exact Nat.mul_le_mul_left _ many.le
  have yy : 1000*(A.image Y).card ≤ (A.image X).card*(A.image Y).card :=
    Nat.mul_le_mul_right _ large.le
  rw [mul_assoc 7] at high
  omega

/-- One column in a short interval. The pin may lie outside the interval. -/
lemma column_pin {A S : Finset ℝ²} (s : DistancesSeparated A) (sub : S ⊆ A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {w : ℝ²} (hw : w ∈ A) {x T W H : ℝ} (pt : 0 ≤ T) (pw : 0 ≤ W) (ph : 0 < H)
    (col : ∀ p ∈ S, X p = x) (far : H ≤ |x-X w|)
    (thin : ∀ p ∈ S, ∀ q ∈ S, |Y p-Y q| ≤ T)
    (span : ∀ p ∈ S, |Y p-Y w| ≤ W) :
    (S.card : ℝ) ≤ 2+2*(T*W/H) := by
  classical
  let f := fun p => dist p w
  have lower (p) (hp : p ∈ S) : H ≤ f p := by
    have e := xy p w
    rw [col p hp,← sq_abs (x-X w)] at e
    apply far.trans
    unfold f
    nlinarith only [dist_nonneg (x:=p) (y:=w),e,sq_nonneg (Y p-Y w)]
  have upper (p) (hp : p ∈ S) (q) (hq : q ∈ S) : f p - f q ≤ T*W/H := by
    rw [le_div_iff₀ ph]
    rcases le_or_gt (f p) (f q) with u|u
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) ph.le) (by positivity)
    have e := xy p w
    have d := xy q w
    rw [col p hp] at e
    rw [col q hq] at d
    have l : |Y p-Y w+(Y q-Y w)| ≤ 2*W :=
      (abs_add_le _ _).trans (by linarith [span p hp,span q hq])
    have b := mul_le_mul (thin p hp q hq) l (abs_nonneg _) pt
    rw [← abs_mul] at b
    have a := (le_abs_self _).trans b
    have t := mul_le_mul_of_nonneg_left (add_le_add (lower p hp) (lower q hq))
      (sub_nonneg.mpr u.le)
    unfold f at t ⊢
    nlinarith only [t,e,d,a]
  have list := pack (S.image f) id zero_lt_one (show 0 ≤ T*W/H by positivity)
    (by
      intro p hp q hq ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact s i w j w (sub hi) hw (sub hj) hw ne)
    (by
      intro p hp q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact abs_sub_le_iff.mpr ⟨upper i hi j hj,upper j hj i hi⟩)
  have few (d : ℝ) (_ : d ∈ S.image f) : (S.filter (fun p => f p = d)).card ≤ 2 := by
    let B := S.filter (fun p => f p = d)
    let g := fun p => decide (Y p-Y w < 0)
    have inj : Set.InjOn g (B : Set ℝ²) := by
      intro p hp q hq eq
      obtain ⟨hp,ep⟩ := mem_filter.mp hp
      obtain ⟨hq,eq'⟩ := mem_filter.mp hq
      have e : dist p w = dist q w := ep.trans eq'.symm
      have a := xy p w
      rw [e,xy q w,col p hp,col q hq] at a
      have yy : Y p = Y q := sub_left_inj.mp
        (abs_inj (add_left_cancel a).symm (by simpa [g] using eq))
      apply dist_eq_zero.mp
      have z := xy p q
      rw [col p hp,col q hq,yy,sub_self,sub_self] at z
      nlinarith only [z]
    simpa using card_le_card_of_injOn (s:=B) (t:=(univ : Finset Bool)) g
      (by intro p _; exact mem_univ _) inj
  have cnt : (S.card : ℝ) ≤ 2*((S.image f).card : ℝ) := by
    exact_mod_cast card_le_mul_card_image_of_maps_to (fun _ h => mem_image_of_mem f h) 2 few
  linarith

lemma count_bins {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β)
    (f : α → β) (maps : ∀ p ∈ S, f p ∈ B) {M : ℝ}
    (cnt : ∀ i ∈ B, ((S.filter (fun p => f p = i)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ B.card*M := by
  have h := sum_le_sum cnt
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise maps,sum_const,nsmul_eq_mul] at h
  exact h

lemma column_slice {A S : Finset ℝ²} (s : DistancesSeparated A) (sub : S ⊆ A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {T W H L : ℝ} (pt : 0 ≤ T) (pw : 0 ≤ W) (ph : 0 < H) (pl : 0 < L)
    (sep : ∀ p ∈ A, ∀ q ∈ A, X p ≠ X q → H ≤ |X p-X q|)
    (reach : ∀ p ∈ A, ∃ w ∈ A, L ≤ |X p-X w|)
    (thin : ∀ p ∈ S, ∀ q ∈ S, |Y p-Y q| ≤ T)
    (span : ∀ p ∈ A, ∀ q ∈ A, |Y p-Y q| ≤ W) :
    (S.card : ℝ) ≤ 2+2*(T*W/L)+(A.image X).card*(2+2*(T*T/H)) := by
  classical
  have a : 0 ≤ 2+2*(T*W/L) := by positivity
  have b : 0 ≤ ((A.image X).card : ℝ)*(2+2*(T*T/H)) := by positivity
  rcases S.eq_empty_or_nonempty with emp|ne
  · rw [emp,card_empty,Nat.cast_zero]
    exact add_nonneg a b
  obtain ⟨p,hp⟩ := ne
  by_cases one : ∀ q ∈ S, X q = X p
  · obtain ⟨w,hw,far⟩ := reach p (sub hp)
    exact (column_pin s sub xy hw pt pw pl one far thin
      (fun q hq => span q (sub hq) w hw)).trans (le_add_of_nonneg_right b)
  push Not at one
  obtain ⟨q,hq,diff⟩ := one
  apply le_trans _ (le_add_of_nonneg_left a)
  apply count_bins S (A.image X) X (fun z hz => mem_image_of_mem X (sub hz))
  intro i hi
  rcases (S.filter (fun z => X z = i)).eq_empty_or_nonempty with emp|ne
  · rw [emp,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨z,hz⟩ := ne
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  obtain ⟨w,hw,d⟩ : ∃ w ∈ S, X z ≠ X w := by
    by_cases h : X z = X p
    · exact ⟨q,hq,h ▸ Ne.symm diff⟩
    exact ⟨p,hp,h⟩
  exact column_pin s ((filter_subset _ S).trans sub) xy (sub hw) pt pt ph
    (fun v hv => (mem_filter.mp hv).2) (by rw [← ez]; exact sep z (sub hz) w (sub hw) d)
    (fun v hv u hu => thin v (mem_filter.mp hv).1 u (mem_filter.mp hu).1)
    (fun v hv => thin v (mem_filter.mp hv).1 w hw)

/-- Horizontal slices control the occupancy of separated columns even if the
vertical coordinates in different columns have no values in common. -/
theorem column_bound {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {T W H L b : ℝ} (pt : 0 < T) (pw : 0 ≤ W) (ph : 0 < H) (pl : 0 < L)
    (sep : ∀ p ∈ A, ∀ q ∈ A, X p ≠ X q → H ≤ |X p-X q|)
    (reach : ∀ p ∈ A, ∃ w ∈ A, L ≤ |X p-X w|)
    (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W) :
    (A.card : ℝ) ≤ (W/T+1)*(2+2*(T*W/L)+(A.image X).card*(2+2*(T*T/H))) := by
  classical
  let f := fun p => ⌊(Y p-b)/T⌋₊
  let B := range (⌊W/T⌋₊+1)
  have mem (p) (hp : p ∈ A) : f p ∈ B :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(ys p hp).2]) pt.le)))
  have span (p) (hp : p ∈ A) (q) (hq : q ∈ A) : |Y p-Y q| ≤ W := by
    have u := ys p hp
    have v := ys q hq
    exact abs_le.mpr (by constructor <;> linarith)
  have size : (B.card : ℝ) ≤ W/T+1 := by
    unfold B
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  apply le_trans _ (mul_le_mul_of_nonneg_right size (by positivity))
  apply count_bins A B f mem
  intro i _
  apply column_slice s (filter_subset _ A) xy pt.le pw ph pl sep reach _ span
  have rng (p) (hp : p ∈ A.filter (fun p => f p = i)) :
      (i : ℝ)*T ≤ Y p-b ∧ Y p-b < (i+1)*T := by
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact ⟨(le_div_iff₀ pt).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (ys p h).1) pt.le)),
      (div_lt_iff₀ pt).mp (Nat.lt_floor_add_one _)⟩
  intro p hp q hq
  have u := rng p hp
  have v := rng q hq
  exact abs_le.mpr (by constructor <;> linarith)

/-- In k columns with spacing at least H, the quadratic term improves to
20 W² / (k H). There is no matching or spacing assumption along a column. -/
theorem separated_columns {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {W H b : ℝ} (pw : 0 < W) (ph : 0 < H)
    (sep : ∀ p ∈ A, ∀ q ∈ A, X p ≠ X q → H ≤ |X p-X q|)
    (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W)
    (large : 2 ≤ ((A.image X).card : ℝ)) :
    let k := ((A.image X).card : ℝ)
    (A.card : ℝ) ≤ 8*k^3 + 20*W^2/(k*H) := by
  classical
  let k := ((A.image X).card : ℝ)
  change 2 ≤ k at large
  have pk : 0 < k := by linarith
  have reach (p) (hp : p ∈ A) : ∃ w ∈ A, k*H/4 ≤ |X p-X w| := by
    by_contra! bad
    obtain ⟨w,hw,hwmax⟩ := A.exists_max_image (fun q => |X p-X q|) ⟨p,hp⟩
    have cnt := pack (A.image X) id ph (show 0 ≤ 2*|X p-X w| by positivity)
      (by
        intro x hx y hy ne
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        exact sep u hu v hv ne)
      (by
        intro x hx y hy
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        have h := abs_sub_le (X u) (X p) (X v)
        rw [abs_sub_comm (X u) (X p)] at h
        exact h.trans (by rw [two_mul]; exact add_le_add (hwmax u hu) (hwmax v hv)))
    change H*k ≤ _ at cnt
    nlinarith only [cnt,bad w hw,mul_le_mul_of_nonneg_right large ph.le]
  have bound := column_bound s X Y xy (show 0 < W/k^2 by positivity)
    pw.le ph (by positivity) sep reach ys
  rw [show W/(W/k^2) = k^2 by field_simp] at bound
  have k2 : 1 ≤ k^2 := by nlinarith
  have a : k^2+1 ≤ 2*k^2 := by linarith
  refine bound.trans ((mul_le_mul_of_nonneg_right a (by positivity)).trans ?_)
  change 2*k^2*(2+2*(W/k^2*W/(k*H/4))+k*(2+2*(W/k^2*(W/k^2)/H))) ≤
    8*k^3 + 20*W^2/(k*H)
  calc
    _ = 4*k^2+4*k^3 + 20*W^2/(k*H) := by field_simp; ring
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right large (sq_nonneg k),
        sq_nonneg k]

/-- The short projected pair can always be found near many other points,
uniformly in the projection and in the chosen local population. -/
theorem projected_cluster {P : Finset ℝ²} (X : ℝ² → ℝ)
    (lip : ∀ p q, |X p-X q| ≤ dist p q)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (k : ℕ) (pos : 1 ≤ k) (size : k ≤ P.card) :
    ∃ B ⊆ P, k ≤ B.card ∧ (∀ p ∈ B, ∀ q ∈ B, |X p-X q| ≤ 4*(k : ℝ)^2) ∧
      ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ |X p-X q| < 1 := by
  classical
  by_contra! none
  have count (A : Finset ℝ²) (sub : A ⊆ P) (l u : ℝ) (le : l ≤ u)
      (x : ∀ p ∈ A, l ≤ X p ∧ X p ≤ u) :
      (A.card : ℝ) ≤ u-l+k ∧ (k ≤ A.card → (A.card : ℝ) ≤ u-l+1) := by
    induction A using Finset.strongInductionOn generalizing l u with
    | _ A ih =>
      by_cases sz : k ≤ A.card
      · suffices bound : (A.card : ℝ) ≤ u-l+1 by
          exact ⟨by linarith [show 1 ≤ (k : ℝ) by exact_mod_cast pos], fun _ => bound⟩
        by_contra! fail
        have nk : 1 ≤ (k : ℝ) := by exact_mod_cast pos
        have pp : 0 ≤ 2*(k : ℝ) := by positivity
        have conn := interval_chain A X pp (split_interval A X (K:=(k : ℝ))
          (by positivity) x (fun S ss a b h r => (ih S ss (ss.1.trans sub) a b h r).1)
          (by linarith))
        have sep (p) (hp : p ∈ A) (q) (hq : q ∈ A) (ne : p ≠ q) : 1 ≤ |X p-X q| := by
          by_contra! gap
          let B := A.filter (fun z => |X p-X z| ≤ (k : ℝ)*(2*k))
          have num : k ≤ B.card := walk_ball A X pp conn hp k sz
          have small (a) (ha : a ∈ B) (b) (hb : b ∈ B) :
              |X a-X b| ≤ 4*(k : ℝ)^2 := by
            have tri := abs_sub_le (X a) (X p) (X b)
            rw [abs_sub_comm (X a) (X p)] at tri
            linarith only [tri,(mem_filter.mp ha).2,(mem_filter.mp hb).2]
          have bp : p ∈ B := mem_filter.mpr ⟨hp,by rw [sub_self,abs_zero]; positivity⟩
          have bq : q ∈ B := mem_filter.mpr ⟨hq,by nlinarith⟩
          exact gap.not_ge (none B ((filter_subset _ A).trans sub) num small p bp q bq ne)
        linarith [interval A X zero_lt_one sep l u (by linarith) x]
      · have lt : (A.card : ℝ) < k := by exact_mod_cast Nat.lt_of_not_ge sz
        exact ⟨by linarith,fun h => False.elim (sz h)⟩
  obtain ⟨a,ha,low⟩ := P.exists_min_image X (card_pos.mp (pos.trans size))
  let D := diam (P : Set ℝ²)
  have lim := count P (Subset.refl P) (X a) (X a+D) (le_add_of_nonneg_right diam_nonneg)
    (by
      intro z hz
      have d : dist z a ≤ D := dist_le_diam_of_mem P.finite_toSet.isBounded hz ha
      exact ⟨low z hz,by linarith [(abs_le.mp (lip z a)).2]⟩)
  change D < _ at bad
  linarith [(lim.2 size)]

/-- Any number of parallel rows, with at most two occupied locally in projection. -/
theorem local_rows {P : Finset ℝ²} (s : DistancesSeparated P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (size : 5 ≤ P.card)
    (gap : ∀ p ∈ P, ∀ q ∈ P, Y p ≠ Y q → 20001 ≤ |Y p-Y q|)
    (few : ∀ B ⊆ P, (∀ p ∈ B, ∀ q ∈ B, |X p-X q| ≤ 100) → (B.image Y).card ≤ 2) :
    (P.card : ℝ)-1 ≤ diam (P : Set ℝ²) := by
  classical
  by_contra! bad
  have lip (p q) : |X p-X q| ≤ dist p q := by
    nlinarith only [xy p q,sq_abs (X p-X q),sq_nonneg (Y p-Y q),
      abs_nonneg (X p-X q),dist_nonneg (x:=p) (y:=q)]
  obtain ⟨B,sub,num,small,p,hp,q,hq,ne,h⟩ := projected_cluster X lip bad 5 (by decide) size
  norm_num at small
  have diff : Y p ≠ Y q := by
    intro e
    have t := xy p q
    rw [e,sub_self,← sq_abs (X p-X q)] at t
    nlinarith only [t,positive_gap s (sub hp) (sub hq) ne,h,abs_nonneg (X p-X q)]
  have sb : DistancesSeparated B := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  have cap := sparse_slab sb xy (by norm_num : (0:ℝ) ≤ 100) small hp hq
    (by linarith [gap p (sub hp) q (sub hq) diff])
  have bound := few B sub small
  omega


/-- A dense family of lists over a linear-size alphabet has a list
with substantial overlaps with a positive fraction of all the others. -/
lemma popular_lists {α β : Type*} [DecidableEq β] (P : Finset α) (L : α → Finset β)
    (F : Finset β) {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    (ne : P.Nonempty) (bound : (F.card : ℝ) ≤ t*n)
    (sub : ∀ p ∈ P, L p ⊆ F) (large : ∀ p ∈ P, n ≤ t*(L p).card)
    (cap : ∀ p ∈ P, ((L p).card : ℝ) ≤ n) :
    ∃ p ∈ P, ∃ U ⊆ P, (P.card : ℝ) ≤ 2*t^3*U.card ∧
      ∀ q ∈ U, n ≤ 2*t^3*((L p ∩ L q).card : ℝ) := by
  classical
  have pt : 0 < t := by linarith
  have pm : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr ne
  let f := fun (p : α) (z : β) => if z ∈ L p then (1 : ℝ) else 0
  let w := fun z => ∑ p ∈ P, f p z
  have count (S : Finset β) (hs : S ⊆ F) :
      (∑ z ∈ F, if z ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  have low : (P.card : ℝ)*n ≤ t * ∑ z ∈ F, w z := by
    unfold w
    rw [sum_comm,mul_sum]
    have h := sum_le_sum (s:=P) (f:=fun _ => n) (g:=fun p => t * ∑ z ∈ F, f p z)
      (fun p hp => by
        unfold f
        rw [count (L p) (sub p hp)]
        exact large p hp)
    simpa only [sum_const,nsmul_eq_mul] using h
  have eq : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ((L p ∩ L q).card : ℝ) := by
    have expn : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ∑ z ∈ F, f p z * f q z := by
      simp only [w,sq,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [expn]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q _ => ?_
    rw [← count (L p ∩ L q) ((inter_subset_left).trans (sub p hp))]
    apply sum_congr rfl
    intro z _
    simp only [f,mem_inter]
    split_ifs <;> simp_all only [and_self, and_true, and_false,
      mul_zero,mul_one,not_true_eq_false]
  have cs := (sq_sum_le_card_mul_sum_sq (s:=F) (f:=w)).trans
    (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))
  by_contra! no
  have per (p) (hp : p ∈ P) :
      2*t^3 * (∑ q ∈ P, ((L p ∩ L q).card : ℝ)) < P.card*(2*n) := by
    let B := fun q => n ≤ 2*t^3*((L p ∩ L q).card : ℝ)
    let U := P.filter B
    have few : 2*t^3*(U.card : ℝ) < P.card := by
      by_contra! many
      obtain ⟨q,hq,bad⟩ := no p hp U (filter_subset _ _) many
      exact bad.not_ge (mem_filter.mp hq).2
    have perq (q) (hq : q ∈ P) :
        2*t^3*((L p ∩ L q).card : ℝ) ≤ n + if B q then 2*t^3*n else 0 := by
      split_ifs with u
      · have h : ((L p ∩ L q).card : ℝ) ≤ n :=
          (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (cap p hp)
        exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t^3)).trans
          (le_add_of_nonneg_left hn.le)
      · rw [add_zero]; exact (lt_of_not_ge u).le
    have sum := sum_le_sum perq
    rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
    unfold U at few
    linarith only [sum,mul_lt_mul_of_pos_right few hn]
  have up := sum_lt_sum_of_nonempty ne per
  rw [← mul_sum,← eq,sum_const,nsmul_eq_mul] at up
  have a := pow_le_pow_left₀ (show 0 ≤ (P.card : ℝ)*n by positivity) low 2
  linarith only [a,mul_le_mul_of_nonneg_left cs (sq_nonneg t),mul_lt_mul_of_pos_right up hn]

/-- Dot product and oriented area determine the image relative to a nonzero base. -/
lemma base_rotation {x y u v : ℝ} (h : 0 < x^2+y^2) (eq : u^2+v^2=x^2+y^2) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ u=c*x-s*y ∧ v=s*x+c*y ∧
      ∀ X Y U V : ℝ, X^2+Y^2=U^2+V^2 → (X-x)^2+(Y-y)^2=(U-u)^2+(V-v)^2 →
      (x*Y-y*X<0 ↔ u*V-v*U<0) → U=c*X-s*Y ∧ V=s*X+c*Y := by
  let c := (x*u+y*v)/(x^2+y^2)
  let s := (x*v-y*u)/(x^2+y^2)
  have hc : c^2+s^2=1 := by
    unfold c s
    field_simp
    linear_combination (x^2+y^2)*eq
  have hu : u=c*x-s*y := by unfold c s; field_simp; ring
  have hv : v=s*x+c*y := by unfold c s; field_simp; ring
  refine ⟨c,s,hc,hu,hv,?_⟩
  intro X Y U V da db sign
  have dot : x*X+y*Y=u*U+v*V := by linarith only [eq,da,db]
  have det : x*Y-y*X=u*V-v*U := by
    apply abs_inj _ sign
    calc
      _ = (x^2+y^2)*(X^2+Y^2)-(x*X+y*Y)^2 := by ring
      _ = _ := by rw [← eq,da,dot]; ring
  constructor
  · unfold c s
    field_simp
    linear_combination -u*dot+v*det-U*eq
  · unfold c s
    field_simp
    linear_combination -v*dot-u*det-V*eq

/-- A signed pair of distances to a directed base identifies a unique
point. Collinear witnesses use the nonnegative sign. -/
lemma rigid_code (p q : ℝ² × ℝ²) (d : 0 < dist p.1 p.2)
    (base : dist q.1 q.2 = dist p.1 p.2)
    (code : (ℝ² × ℝ²) → ℝ² → ℝ × ℝ × Bool)
    (spec : ∀ e z, code e z =
      (dist z e.1,dist z e.2,decide ((e.2 0-e.1 0)*(z 1-e.1 1)-(e.2 1-e.1 1)*(z 0-e.1 0)<0))) :
    ∃ g : ℝ² → ℝ², g p.1=q.1 ∧ g p.2=q.2 ∧
      (∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z, g z 0 = c*z 0-s*z 1+a ∧ g z 1 = s*z 0+c*z 1+b) ∧
      ∀ z w, code p z=code q w → g z=w := by
  have e := congrArg (fun x : ℝ => x^2) base
  change dist q.1 q.2^2 = dist p.1 p.2^2 at e
  rw [dist_comm,dist_comm p.1,sqdist,sqdist] at e
  have pos : 0 < (p.2 0-p.1 0)^2+(p.2 1-p.1 1)^2 := by
    rw [← sqdist,dist_comm]; positivity
  obtain ⟨c,s,hc,hu,hv,act⟩ := base_rotation pos e
  let g := fun z : ℝ² => !₂[c*(z 0-p.1 0)-s*(z 1-p.1 1)+q.1 0,
    s*(z 0-p.1 0)+c*(z 1-p.1 1)+q.1 1]
  have apply_g (z w : ℝ²)
      (a : w 0-q.1 0=c*(z 0-p.1 0)-s*(z 1-p.1 1))
      (b : w 1-q.1 1=s*(z 0-p.1 0)+c*(z 1-p.1 1)) : g z=w := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (eq_sub_iff_add_eq.mp a.symm)
    · exact (eq_sub_iff_add_eq.mp b.symm)
  refine ⟨g,apply_g _ _ (by ring) (by ring),apply_g _ _ hu hv,?_,?_⟩
  · refine ⟨c,s,q.1 0-c*p.1 0+s*p.1 1,q.1 1-s*p.1 0-c*p.1 1,hc,?_⟩
    intro z
    constructor
    · change c*(z 0-p.1 0)-s*(z 1-p.1 1)+q.1 0 = _
      ring
    · change s*(z 0-p.1 0)+c*(z 1-p.1 1)+q.1 1 = _
      ring
  intro z w same
  rw [spec,spec] at same
  simp only [Prod.mk.injEq,decide_eq_decide] at same
  have a := congrArg (fun x : ℝ => x^2) same.1
  have b := congrArg (fun x : ℝ => x^2) same.2.1
  rw [sqdist,sqdist] at a b
  have pair := act (z 0-p.1 0) (z 1-p.1 1) (w 0-q.1 0) (w 1-q.1 1) a
    (by linarith only [b]) same.2.2
  exact apply_g _ _ pair.1 pair.2

lemma distance_records {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    ∃ F : Finset ℝ, F.card ≤ P.card ∧ (∀ x ∈ P, ∀ y ∈ P, dist x y ∈ F) ∧
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 1 ≤ |u-v| := by
  classical
  let F := (P ×ˢ P).image (fun e => dist e.1 e.2)
  have sep (u) (hu : u ∈ F) (v) (hv : v ∈ F) (h : u ≠ v) : 1 ≤ |u-v| := by
    obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨z,w⟩,b,rfl⟩ := mem_image.mp hv
    exact s x y z w (mem_product.mp a).1 (mem_product.mp a).2
      (mem_product.mp b).1 (mem_product.mp b).2 h
  refine ⟨F,?_,fun x hx y hy => mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,sep⟩
  have cnt := interval F id zero_lt_one sep 0 (diam (P : Set ℝ²))
    (by linarith [show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]) (by
      intro u hu
      obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp hu
      exact ⟨dist_nonneg,dist_le_diam_of_mem P.finite_toSet.isBounded
        (mem_product.mp a).1 (mem_product.mp a).2⟩)
  exact_mod_cast (show (F.card : ℝ) ≤ P.card by linarith)

lemma many_bases {P A B : Finset ℝ²} {F : Finset ℝ}
    (sa : A ⊆ P) (sb : B ⊆ P)
    (bound : F.card ≤ P.card) (allF : ∀ x ∈ P, ∀ y ∈ P, dist x y ∈ F)
    (n : 0 < P.card) {t : ℕ} (a : P.card ≤ t*A.card) (b : P.card ≤ t*B.card) :
    ∃ U ⊆ A ×ˢ B, ∃ d : ℝ, (∀ e ∈ U, dist e.1 e.2 = d) ∧ P.card ≤ t^2 * U.card := by
  classical
  let E := A ×ˢ B
  let f := fun e : ℝ² × ℝ² => dist e.1 e.2
  have maps (e) (he : e ∈ E) : f e ∈ F :=
    allF _ (sa (mem_product.mp he).1) _ (sb (mem_product.mp he).2)
  obtain ⟨p,hp⟩ := card_pos.mp n
  obtain ⟨d,_,maxi⟩ := F.exists_max_image (fun d => (E.filter (fun e => f e=d)).card)
    ⟨_,allF p hp p hp⟩
  let U := E.filter (fun e => f e=d)
  have cnt : E.card ≤ U.card*F.card := card_le_mul_card_image_of_maps_to maps _ maxi
  refine ⟨U,filter_subset _ _,d,fun e he => (mem_filter.mp he).2,?_⟩
  apply Nat.le_of_mul_le_mul_right _ n
  calc
    _ ≤ t*A.card*(t*B.card) := Nat.mul_le_mul a b
    _ = t^2*E.card := by unfold E; rw [card_product]; ring
    _ ≤ t^2*(U.card*P.card) := Nat.mul_le_mul_left _ (cnt.trans (Nat.mul_le_mul_left _ bound))
    _ = _ := by ring

lemma triangle_book {F : Finset ℝ} (sep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 1 ≤ |u-v|)
    (d : ℝ) (K : ℕ) :
    ∃ T : Finset (ℝ × ℝ × Bool), T.card ≤ 2*(K+1)*F.card ∧
      ∀ u ∈ F, ∀ v ∈ F, d ≤ u+v → u+v ≤ d+K → ∀ b : Bool, (u,v,b) ∈ T := by
  classical
  let T := (F ×ˢ (F ×ˢ (univ : Finset Bool))).filter
    (fun z => d ≤ z.1+z.2.1 ∧ z.1+z.2.1 ≤ d+K)
  refine ⟨T,?_,fun u hu v hv l r b => mem_filter.mpr
    ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_univ b⟩⟩,l,r⟩⟩
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst)
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  intro u _
  let S := F.filter (fun v => d ≤ u+v ∧ u+v ≤ d+K)
  have num : S.card ≤ K+1 := by
    have cnt := interval S id zero_lt_one (fun v hv w hw =>
      sep v (mem_filter.mp hv).1 w (mem_filter.mp hw).1) (d-u) (d+K-u)
      (by linarith [(Nat.cast_nonneg (α:=ℝ) K)]) (by
        intro v hv
        have a := (mem_filter.mp hv).2
        change _ ≤ v ∧ v ≤ _
        constructor <;> linarith)
    exact_mod_cast (show (S.card : ℝ) ≤ (K : ℝ)+1 by linarith)
  let B := T.filter (fun z => z.1 = u)
  have sub : B ⊆ {u} ×ˢ (S ×ˢ (univ : Finset Bool)) := by
    rintro ⟨x,y,i⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    change x=u at e
    subst x
    obtain ⟨mem,a⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp (mem_product.mp mem).2).1,a⟩,mem_univ _⟩⟩
  apply (card_le_card sub).trans
  simpa [card_product,mul_comm] using Nat.mul_le_mul_left 2 num

/-- Three separated boxes suffice. For every target base in U a different
direct rigid motion maps the same source base to that target, and matches
a positive proportion of the points of C to C. K bounds the triangle excess. -/
theorem rich_motions {P A B C : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (sa : A ⊆ P) (sb : B ⊆ P) (sc : C ⊆ P)
    {K t : ℕ} (ht : 2*(K+1) ≤ t)
    (ha : P.card ≤ t*A.card) (hb : P.card ≤ t*B.card) (hc : P.card ≤ t*C.card)
    (apart : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (excess : ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C,
      dist z a + dist z b ≤ dist a b + K) :
    ∃ p ∈ A ×ˢ B, ∃ U ⊆ A ×ˢ B, P.card ≤ 2*t^5*U.card ∧
      ∃ G : (ℝ² × ℝ²) → ℝ² → ℝ², Set.InjOn G (U : Set (ℝ² × ℝ²)) ∧ ∀ q ∈ U,
        G q p.1=q.1 ∧ G q p.2=q.2 ∧
        (∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z, G q z 0=c*z 0-s*z 1+a ∧ G q z 1=s*z 0+c*z 1+b) ∧
        P.card ≤ 2*t^3*(C.filter (fun z => G q z ∈ C)).card := by
  classical
  have hn : 0 < (P.card : ℝ) := by linarith [show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  have pos : 0 < P.card := by exact_mod_cast hn
  obtain ⟨F,bound,allF,sep⟩ := distance_records s bad
  obtain ⟨E,sub,d,base,large⟩ := many_bases sa sb bound allF pos ha hb
  have ne : E.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at large; omega)
  let code := fun (e : ℝ² × ℝ²) (z : ℝ²) =>
    (dist z e.1,dist z e.2,decide ((e.2 0-e.1 0)*(z 1-e.1 1)-(e.2 1-e.1 1)*(z 0-e.1 0)<0))
  let L := fun e => C.image (code e)
  obtain ⟨T,small,member⟩ := triangle_book sep d K
  have tb : (T.card : ℝ) ≤ (t : ℝ)*P.card :=
    by exact_mod_cast small.trans (Nat.mul_le_mul ht bound)
  have ls (e) (he : e ∈ E) : L e ⊆ T := by
    obtain ⟨a,b⟩ := mem_product.mp (sub he)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    apply member _ (allF _ (sc hz) _ (sa a)) _ (allF _ (sc hz) _ (sb b))
    · rw [← base e he,dist_comm z e.1]; exact dist_triangle _ _ _
    · rw [← base e he]; exact excess _ a _ b z hz
  have ep (e) (he : e ∈ E) : 0 < dist e.1 e.2 :=
    dist_pos.mpr (apart _ (mem_product.mp (sub he)).1 _ (mem_product.mp (sub he)).2)
  have lc (e) (he : e ∈ E) : (L e).card = C.card := by
    obtain ⟨g,_,_,_,act⟩ := rigid_code e e (ep e he) rfl code (fun _ _ => rfl)
    exact card_image_of_injOn (fun z _ w _ same => (act z z rfl).symm.trans (act z w same))
  obtain ⟨p,hp,U,subU,num,hits⟩ := popular_lists E L T hn
    (by exact_mod_cast (show 1 ≤ t by omega)) ne tb ls
    (fun e he => by rw [lc e he]; exact_mod_cast hc)
    (fun e he => by rw [lc e he]; exact_mod_cast card_le_card sc)
  have move (q) (hq : q ∈ U) := rigid_code p q (ep p hp)
    ((base q (subU hq)).trans (base p hp).symm) code (fun _ _ => rfl)
  choose! G first second rigid act using move
  refine ⟨p,sub hp,U,subU.trans sub,?_,G,?_,?_⟩
  · have c : E.card ≤ 2*t^3*U.card := by exact_mod_cast num
    apply large.trans
    exact (Nat.mul_le_mul_left _ c).trans_eq (by ring)
  · intro q hq z hz eq
    exact Prod.ext (by rw [← first q hq,← first z hz,eq])
      (by rw [← second q hq,← second z hz,eq])
  intro q hq
  refine ⟨first q hq,second q hq,rigid q hq,?_⟩
  let V := C.filter (fun z => G q z ∈ C)
  have inc : L p ∩ L q ⊆ V.image (code p) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp u
    obtain ⟨y,hy,h⟩ := mem_image.mp v
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [act q hq z y h.symm]; exact hy⟩,rfl⟩
  exact (show P.card ≤ 2*t^3*(L p ∩ L q).card by exact_mod_cast hits q hq).trans
    (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_image_le))

/-- A cut leaving k points on one side and losing at most 2k on the other. -/
lemma sparse_cut {α : Type*} (S : Finset α) (X : α → ℝ) {G : ℝ}
    {k : ℕ} (positive : 1 ≤ k) (size : k ≤ S.card)
    (windows : ∀ l : ℝ, (S.filter (fun p => l ≤ X p ∧ X p ≤ l+G)).card ≤ k) :
    ∃ A ⊆ S, ∃ B ⊆ S, k ≤ A.card ∧ S.card ≤ B.card+2*k ∧
      ∀ a ∈ A, ∀ b ∈ B, X a+G < X b := by
  classical
  let pref := fun (p : α) => S.filter (fun z => X z ≤ X p)
  let good := S.filter (fun p => k ≤ (pref p).card)
  obtain ⟨u,hu,um⟩ := S.exists_max_image X (card_pos.mp (positive.trans size))
  have ok : u ∈ good := mem_filter.mpr ⟨hu,size.trans (card_le_card (fun z hz =>
    mem_filter.mpr ⟨hz,um z hz⟩))⟩
  obtain ⟨p,hp,low⟩ := good.exists_min_image X ⟨u,ok⟩
  let L := S.filter (fun z => X z < X p)
  have few : L.card < k := by
    by_contra! many
    obtain ⟨q,hq,hqm⟩ := L.exists_max_image X (card_pos.mp (positive.trans many))
    have inc : L ⊆ pref q := fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hqm z hz⟩
    exact (mem_filter.mp hq).2.not_ge (low q (mem_filter.mpr
      ⟨(mem_filter.mp hq).1,many.trans (card_le_card inc)⟩))
  let B := S.filter (fun z => ¬ X z ≤ X p+G)
  refine ⟨pref p,filter_subset _ _,B,filter_subset _ _,(mem_filter.mp hp).2,?_,?_⟩
  · have inc : S.filter (fun z => X z ≤ X p+G) ⊆
        L ∪ S.filter (fun z => X p ≤ X z ∧ X z ≤ X p+G) := by
      intro z hz
      obtain ⟨hz,le⟩ := mem_filter.mp hz
      rcases lt_or_ge (X z) (X p) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h,le⟩)
    have lim := (card_le_card inc).trans (card_union_le _ _)
    have sum := card_filter_add_card_filter_not (s:=S) (fun z => X z ≤ X p+G)
    have w := windows (X p)
    unfold B
    omega
  intro a ha b hb
  exact lt_of_le_of_lt (add_le_add_left (mem_filter.mp ha).2 G)
    (lt_of_not_ge (mem_filter.mp hb).2)

lemma height_slice {α : Type*} (S : Finset α) (Y : α → ℝ) {l W : ℝ}
    (pw : 0 < W) (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ U ⊆ S, S.card ≤ 2*j*U.card ∧ ∃ u : ℝ, ∀ p ∈ U, u ≤ Y p ∧ Y p ≤ u+W/j := by
  classical
  have pj : 0 < (j : ℝ) := by exact_mod_cast hj
  let T := W/(j : ℝ)
  have pt : 0 < T := by unfold T; positivity
  let f := fun z => ⌊(Y z-l)/T⌋₊
  have mem (p) (hp : p ∈ S) : f p ∈ range (j+1) := by
    have le : (Y p-l)/T ≤ (j : ℝ) := by
      rw [div_le_iff₀ pt,show (j:ℝ)*T = W by unfold T; field_simp]
      linarith [(ys p hp).2]
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.floor_mono le).trans_eq (Nat.floor_natCast _))
  obtain ⟨i,hi,m⟩ := (range (j+1)).exists_max_image (fun i => (S.filter (fun z => f z = i)).card)
    ⟨0,mem_range.mpr (by omega)⟩
  let U := S.filter (fun z => f z = i)
  have cnt : S.card ≤ U.card*(range (j+1)).card := card_le_mul_card_image_of_maps_to mem _ m
  rw [card_range,mul_comm] at cnt
  refine ⟨U,filter_subset _ _,cnt.trans (Nat.mul_le_mul_right _ (by omega)),l+(i:ℝ)*T,?_⟩
  intro p hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  rw [← e]
  have low : (f p : ℝ)*T ≤ Y p-l := (le_div_iff₀ pt).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr (ys p h).1) pt.le))
  have high : Y p-l < (f p+1 : ℝ)*T := (div_lt_iff₀ pt).mp (Nat.lt_floor_add_one _)
  change _ ≤ _ ∧ _ ≤ _ + T
  constructor <;> linarith

/-- In a sufficiently narrow strip containing U one can extract three
large groups with horizontal separation greater than twice the squared width. -/
lemma strip_groups {U : Finset ℝ²} (s : DistancesSeparated U)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (pw : 0 ≤ W) (ys : ∀ p ∈ U, l ≤ Y p ∧ Y p ≤ l+W)
    (thin : 1000*W^2+50 ≤ U.card) :
    ∃ A ⊆ U, ∃ B ⊆ U, ∃ C ⊆ U, U.card ≤ 10*A.card ∧ U.card ≤ 10*B.card ∧
      U.card ≤ 10*C.card ∧ (∀ a ∈ A, ∀ b ∈ B, a ≠ b) ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C, dist z a + dist z b ≤ dist a b + 1 := by
  classical
  let k := U.card / 5
  have N : 50 ≤ U.card := by exact_mod_cast (show 50 ≤ (U.card : ℝ) by nlinarith)
  have m : 1 ≤ k := by unfold k; omega
  let G := 2*W^2+1
  have pg : 0 < G := by unfold G; positivity
  have windows (S) (sub : S ⊆ U) (a : ℝ) :
      (S.filter (fun p => a ≤ X p ∧ X p ≤ a+G)).card ≤ k := by
    let V := S.filter (fun p => a ≤ X p ∧ X p ≤ a+G)
    have incl : V ⊆ U := (filter_subset _ _).trans sub
    have vs : DistancesSeparated V := fun i j p q hi hj hp hq =>
      s i j p q (incl hi) (incl hj) (incl hp) (incl hq)
    have cnt := rectangle vs X Y xy pg.le pw (l:=a)
      (fun _ hp => (mem_filter.mp hp).2) (fun z hz => ys z (incl hz))
    have h : 5*(V.card : ℝ) ≤ U.card := by
      unfold G at cnt
      rcases max_choice (4*(2*W^2+1)+2) (100*W^2+2) with e|e <;> rw [e] at cnt <;> nlinarith
    exact Nat.le_div_iff_mul_le (by decide : 0 < 5) |>.mpr
      (by rw [mul_comm]; exact_mod_cast h)
  obtain ⟨A,sa,D,sd,al,dl,ad⟩ := sparse_cut U X m (by unfold k; omega) (windows U (Subset.refl U))
  obtain ⟨C,cd,B,bd,cl,bl,cb⟩ := sparse_cut D X m (by unfold k at *; omega) (windows D sd)
  have sa' := cd.trans sd
  have sb := bd.trans sd
  refine ⟨A,sa,B,sb,C,sa',?_,?_,?_,?_,?_⟩
  · unfold k at al; omega
  · unfold k at dl bl; omega
  · unfold k at cl; omega
  · intro a ha b hb e
    have h := ad a ha b (bd hb)
    rw [e] at h
    linarith
  intro a ha b hb z hz
  have left := ad a ha z (cd hz)
  have right := cb z hz b hb
  have za : 2*W^2 ≤ X z-X a := by unfold G at left; linarith
  have bz : 2*W^2 ≤ X b-X z := by unfold G at right; linarith
  have ab : 2*W^2 ≤ X b-X a := by unfold G at left right; linarith
  have proj (u) (hu : u ∈ U) (v) (hv : v ∈ U) (gap : 2*W^2 ≤ X v-X u) :
      X v-X u ≤ dist v u ∧ dist v u < X v-X u+1/4 := by
    have nn : 0 ≤ X v-X u := by nlinarith
    have eq := abs_of_nonneg nn
    have h := box_projection xy (ys v hv) (ys u hu) (by rw [eq]; exact gap)
    rwa [eq] at h
  rw [dist_comm z b,dist_comm a b]
  linarith only [(proj a (sa ha) z (sa' hz) za).2,(proj z (sa' hz) b (sb hb) bz).2,
    (proj a (sa ha) b (sb hb) ab).1]

/-- An arbitrary positive proportion in a square-root strip forces
linearly many direct isometries with linearly many matches. Both lower
bounds are explicit and no external linear diameter theorem is used. -/
theorem strip_motions {P S : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (sub : S ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (pw : 0 < W) (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W)
    (t j : ℕ) (ht : 1 ≤ t) (hj : 1 ≤ j) (many : P.card ≤ t*S.card)
    (width : 4000*(t:ℝ)*W^2 ≤ (j:ℝ)*P.card) (size : 200*t*j ≤ P.card) :
    ∃ V : Finset (ℝ² → ℝ²), P.card ≤ 2*(20*t*j)^5*V.card ∧ ∀ g ∈ V,
      (∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z, g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b) ∧
      P.card ≤ 2*(20*t*j)^3*(S.filter (fun z => g z ∈ S)).card := by
  classical
  obtain ⟨U,inc,num,b,band⟩ := height_slice S Y pw ys j hj
  have h : P.card ≤ 2*t*j*U.card :=
    (many.trans (Nat.mul_le_mul_left _ num)).trans_eq (by ring)
  have tj : 1 ≤ t*j := by simpa using Nat.mul_le_mul ht hj
  have un : 100 ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t*j by positivity)
    exact le_trans (le_of_eq (by ring)) (size.trans h)
  have pt : 0 < (t:ℝ) := by exact_mod_cast ht
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have thin : 1000*(W/j)^2+50 ≤ U.card := by
    have h1 : (P.card : ℝ) ≤ 2*t*j*U.card := by exact_mod_cast h
    have m : 2000*(W/j)^2 ≤ U.card := by
      rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ (show 0 < 2*(t:ℝ) by positivity)
      linarith only [width,mul_le_mul_of_nonneg_left h1 pj.le]
    linarith [show 100 ≤ (U.card:ℝ) by exact_mod_cast un]
  have iu := inc.trans sub
  have su : DistancesSeparated U := fun i k p q hi hk hp hq =>
    s i k p q (iu hi) (iu hk) (iu hp) (iu hq)
  obtain ⟨A,sa,B,sb,C,sc,a,c,d,apart,ex⟩ :=
    strip_groups su X Y xy (by positivity) band thin
  have big (m : ℕ) (u : U.card ≤ 10*m) : P.card ≤ 20*t*j*m :=
    (h.trans (Nat.mul_le_mul_left _ u)).trans_eq (by ring)
  have mult : 2*(1+1) ≤ 20*t*j := by rw [mul_assoc]; omega
  obtain ⟨p,_,D,_,lim,G,inj,acts⟩ :=
    rich_motions s bad (sa.trans iu) (sb.trans iu) (sc.trans iu) mult
      (big _ a) (big _ c) (big _ d) apart (by simpa using ex)
  refine ⟨D.image G,by rw [card_image_of_injOn inj]; exact lim,?_⟩
  intro g hg
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
  obtain ⟨_,_,rg,ct⟩ := acts q hq
  refine ⟨rg,ct.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro z hz
  obtain ⟨v,w⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨inc (sc v),inc (sc w)⟩

lemma orient {P : Finset ℝ²} {u v : ℝ²} (hu : u ∈ P) (hv : v ∈ P)
    (hne : u ≠ v) (s : DistancesSeparated P) (hn : 1024 ≤ P.card)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    ∃ A ∈ P, ∃ B ∈ P, dist A B = dist u v ∧
      ∃ S ⊆ P, P.card ≤ 16*S.card ∧ ∀ p ∈ S, 0 < dist p A ∧ dist p A < dist p B := by
  classical
  let L := P.filter (fun p => dist p u = dist p v)
  have sub : L ⊆ P := filter_subset _ _
  have cl : Collinear ℝ (L : Set ℝ²) :=
    Collinear.subset (fun _ hp => (mem_filter.mp hp).2) (bisector_line u v hne)
  have few : 6*L.card+2 < 5*P.card := by
    by_contra! h
    exact bad.not_ge (dense_line sub s cl h)
  let T := ((P \ L).erase u).erase v
  have many : P.card ≤ 8*T.card := by
    have add := card_sdiff_add_card_eq_card sub
    unfold T
    simp only [card_erase_eq_ite]
    split_ifs <;> omega
  have facts (p) (hp : p ∈ T) : p ∈ P ∧ 0 < dist p u ∧ 0 < dist p v ∧ dist p u ≠ dist p v := by
    obtain ⟨nv,h⟩ := mem_erase.mp hp
    obtain ⟨nu,h'⟩ := mem_erase.mp h
    obtain ⟨hm,hl⟩ := mem_sdiff.mp h'
    exact ⟨hm,dist_pos.mpr nu,dist_pos.mpr nv, fun e => hl (mem_filter.mpr ⟨hm,e⟩)⟩
  let R := fun p => dist p u < dist p v
  have split := card_filter_add_card_filter_not (s:=T) R
  by_cases h : P.card ≤ 16*(T.filter R).card
  · refine ⟨u,hu,v,hv,rfl,T.filter R,fun p hp => (facts p (mem_filter.mp hp).1).1,h,?_⟩
    intro p hp
    exact ⟨(facts p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩
  · refine ⟨v,hv,u,hu,dist_comm _ _,T.filter (fun p => ¬R p),
      fun p hp => (facts p (mem_filter.mp hp).1).1,by omega,?_⟩
    intro p hp
    obtain ⟨ht,hno⟩ := mem_filter.mp hp
    obtain ⟨_,_,pv,ne⟩ := facts p ht
    exact ⟨pv,lt_of_le_of_ne (le_of_not_gt hno) ne.symm⟩

lemma same_side {α : Type*} (S : Finset α) (Y : α → ℝ) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ∀ p ∈ T, ∀ q ∈ T, (Y p < 0 ↔ Y q < 0) := by
  classical
  let R := fun p => Y p < 0
  have split := card_filter_add_card_filter_not (s:=S) R
  by_cases h : S.card ≤ 2*(S.filter R).card
  · refine ⟨S.filter R,filter_subset _ _,h,?_⟩
    exact fun p hp q hq => iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2
  exact ⟨S.filter (fun p => ¬ R p),filter_subset _ _,by omega,fun p hp q hq =>
    iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2⟩

/-- Cartesian coordinates scaled by the base length, positive away from B. -/
lemma chart (A B : ℝ²) {r : ℝ} (hr : dist A B = r) :
    ∃ X Y : ℝ² → ℝ,
      (∀ p q, r^2*dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
      (∀ p, (X p)^2+(Y p)^2 = r^2*dist p A^2) ∧
      ∀ p, 2*X p = dist p B^2-dist p A^2-r^2 := by
  have he := sqdist A B
  rw [hr] at he
  refine ⟨fun p => (p 0-A 0)*(A 0-B 0)+(p 1-A 1)*(A 1-B 1),
    fun p => (p 0-A 0)*(A 1-B 1)-(p 1-A 1)*(A 0-B 0),?_,?_,?_⟩
  · intro p q
    rw [sqdist,he]; ring
  · intro p
    rw [sqdist,he]; ring
  · intro p
    rw [sqdist,sqdist,he]; ring


/-- A rank certificate for any finite unit-separated positive spectrum. -/
lemma ordered_ranks (F : Finset ℝ) {a D : ℝ}
    (bounds : ∀ x ∈ F, 1 + a ≤ x ∧ x ≤ D)
    (sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y|) :
    ∃ J : ℝ → ℕ, ∃ E : ℝ → ℝ,
      (∀ x ∈ F, x = J x + E x ∧ a ≤ E x ∧ E x ≤ D - F.card) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≤ y → E x ≤ E y) ∧
      ∀ x ∈ F, ∀ y ∈ F, x < y → J x < J y := by
  classical
  let I := fun x => F.filter (· ≤ x)
  let J := fun x => (I x).card
  let E := fun x => x - (J x : ℝ)
  have count (S : Finset ℝ) (hs : S ⊆ F) (x u : ℝ) (hx : x ∈ F) (hu : x ≤ u)
      (h : ∀ z ∈ S, x < z ∧ z ≤ u) : (S.card : ℝ) ≤ u-x := by
    have c := interval S id (r:=1) one_pos
      (fun z hz w hw => sep z (hs hz) w (hs hw)) (x+1) u (by linarith) (by
        intro z hz
        obtain ⟨lt,le⟩ := h z hz
        have d := sep z (hs hz) x hx lt.ne'
        rw [abs_of_pos (sub_pos.mpr lt)] at d
        exact ⟨by dsimp; linarith, le⟩)
    linarith
  have pair (x y : ℝ) (hx : x ∈ F) (hy : y ∈ F) (h : x ≤ y) :
      (J y : ℝ) - J x ≤ y-x := by
    have sub : I x ⊆ I y := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ x).trans h⟩
    have c := count (I y \ I x)
      (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).1) x y hx h (by
        intro z hz
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
        obtain ⟨hz',le⟩ := mem_filter.mp hin
        exact ⟨lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hz',he⟩)),le⟩)
    have eq : ((I y \ I x).card : ℝ) + J x = J y := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith
  refine ⟨J,E,?_,?_,?_⟩
  · intro x hx
    have c := interval (I x) id (r:=1) one_pos
      (fun z hz w hw => sep z (mem_filter.mp hz).1 w (mem_filter.mp hw).1)
      (1+a) x (by linarith [(bounds x hx).1]) (by
        intro z hz
        exact ⟨(bounds z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    have d := count (F \ I x) sdiff_subset x D hx (bounds x hx).2 (by
      intro z hz
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
      exact ⟨lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hin,he⟩)),(bounds z hin).2⟩)
    have eq : ((F \ I x).card : ℝ) + (I x).card = F.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show I x ⊆ F from filter_subset _ _)
    dsimp [E,J]
    exact ⟨by ring, by linarith, by linarith⟩
  · intro x hx y hy h
    dsimp only [E]
    linarith [pair x y hx hy h]
  · intro x hx y hy h
    have inc : I x ⊆ I y := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ x).trans h.le⟩
    exact card_lt_card ⟨inc,fun rev => h.not_ge
      ((mem_filter.mp (rev (show y ∈ I y from mem_filter.mpr ⟨hy,le_rfl⟩))).2)⟩

lemma bucket {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β) (nb : B.Nonempty)
    (f : α → β) (mem : ∀ p ∈ S, f p ∈ B) :
    ∃ T ⊆ S, S.card ≤ B.card*T.card ∧ ∃ b ∈ B, ∀ p ∈ T, f p = b := by
  classical
  obtain ⟨b,hb,m⟩ := B.exists_max_image (fun z => (S.filter (fun p => f p=z)).card) nb
  refine ⟨_,filter_subset _ S,?_,b,hb,fun p hp => (mem_filter.mp hp).2⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to mem _ m

lemma residue_spacing {x y h : ℕ} (eq : x%h = y%h) (lt : x < y) : x+h ≤ y := by
  have a := Nat.mod_add_div x h
  have b := Nat.mod_add_div y h
  have u : x/h < y/h := by
    by_contra! bad
    have := Nat.mul_le_mul_left h bad
    omega
  have := Nat.mul_le_mul_left h u
  rw [Nat.mul_succ] at this
  omega

/-- The excess jumps on a disjoint collection of rank intervals are summable.
Keep a large family on which each jump is at most a constant divided by n. -/
lemma small_steps {α : Type*} (T : Finset α) (lo hi : α → ℝ) {n H M : ℝ}
    (ph : 1 ≤ H) (pm : 1 ≤ M) (bn : 4*M ≤ n) (many : n ≤ M*T.card)
    (span : ∀ p ∈ T, 0 ≤ lo p ∧ lo p ≤ H)
    (disjoint : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → hi p ≤ lo q ∨ hi q ≤ lo p) :
    ∃ U ⊆ T, n ≤ 2*M*U.card ∧ ∀ p ∈ U, n*(hi p-lo p) ≤ 4*M*H := by
  classical
  have pn : 0 < n := by linarith
  have mm : 0 < M := by linarith
  have hh : 0 < H := by linarith
  let G := fun p => n*(hi p-lo p) ≤ 4*M*H
  let B := T.filter (fun p => ¬ G p)
  have bad (p) (hp : p ∈ B) : 4*M*H < n*(hi p-lo p) := lt_of_not_ge (mem_filter.mp hp).2
  have bound := interval B (fun p => n*lo p) (r:=4*M*H) (by positivity) (by
    intro p hp q hq ne
    rcases disjoint p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne with l|l
    · exact le_abs.mpr (Or.inr (by linarith only [bad p hp,mul_le_mul_of_nonneg_left l pn.le]))
    · exact le_abs.mpr (Or.inl (by linarith only [bad q hq,mul_le_mul_of_nonneg_left l pn.le])))
    0 (n*H) (by positivity) (by
      intro p hp
      have l := span p (mem_filter.mp hp).1
      exact ⟨mul_nonneg pn.le l.1,mul_le_mul_of_nonneg_left l.2 pn.le⟩)
  have lim : 2*M*B.card ≤ n := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [bound,mul_le_mul_of_nonneg_right bn hh.le]
  refine ⟨T.filter G,filter_subset _ _,?_,fun p hp => (mem_filter.mp hp).2⟩
  have add : ((T.filter G).card : ℝ)+B.card=T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=T) G
  linarith only [lim,many,congrArg (fun x : ℝ => M*x) add]

lemma ray_width {x y t c r d b n K : ℝ}
    (pr : 1 ≤ r) (pd : 0 ≤ d) (dn : d ≤ n)
    (tt : 0 ≤ t) (gap : t ≤ b-d) (small : b-d ≤ r)
    (error : n*(b-d-t) ≤ K)
    (circle : x^2+y^2 = r^2*d^2) (proj : 2*x = b^2-d^2-r^2)
    (axis : t^2+c^2=r^2) (side : 0 ≤ y*c) :
    ((t*y-c*x)/r^2)^2 ≤ 4*n*(K+r^2) := by
  have pos : 0 < r := by linarith
  have nn : 0 ≤ n := pd.trans dn
  have kk : 0 ≤ K := le_trans
    (mul_nonneg nn (sub_nonneg.mpr gap)) error
  have tr : t ≤ r := gap.trans small
  have dx : |x-t*d| ≤ K+r^2 := by
    have a := mul_nonneg pd (sub_nonneg.mpr gap)
    have h := mul_le_mul_of_nonneg_right dn (sub_nonneg.mpr gap)
    have eq := pow_le_pow_left₀ (tt.trans gap) small 2
    apply abs_le.mpr
    constructor <;> linarith only [proj,sq_nonneg (b-d),sq_nonneg r,kk,a,h,error,eq]
  have xl : |x| ≤ r*n := by
    have h := mul_le_mul_of_nonneg_left dn pos.le
    refine le_trans ?_ h
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg pos.le pd),sq_abs,mul_pow]
    linarith only [circle,sq_nonneg y]
  have tl : |t*d| ≤ r*n := by
    rw [abs_of_nonneg (mul_nonneg tt pd)]
    exact mul_le_mul tr dn pd pos.le
  have u : |x-t*d| ≤ 2*(r*n) := (abs_sub _ _).trans (by linarith only [xl,tl])
  have v : |x+t*d| ≤ 2*(r*n) := (abs_add_le _ _).trans (by linarith only [xl,tl])
  have xerr : (x-t*d)^2 ≤ (K+r^2)*(2*(r*n)) := by
    rw [← sq_abs,sq]
    exact mul_le_mul dx u (abs_nonneg _) (by positivity)
  have yerr : (y-c*d)^2 ≤ (K+r^2)*(2*(r*n)) := by
    have h := mul_le_mul dx v (abs_nonneg _) (by positivity : 0 ≤ K+r^2)
    rw [← abs_mul] at h
    have a : (x-t*d)*(x+t*d) = (c*d)^2-y^2 := by linear_combination circle-d^2*axis
    rw [a] at h
    have le : |y-c*d| ≤ |y+c*d| := by
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
      linarith only [mul_nonneg side pd]
    calc
      _ = |y-c*d| * |y-c*d| := by rw [← sq,sq_abs]
      _ ≤ |y-c*d| * |y+c*d| := mul_le_mul_of_nonneg_left le (abs_nonneg _)
      _ = |(c*d)^2-y^2| := by rw [← abs_mul, ← abs_neg ((c*d)^2-y^2)]; congr 1; ring
      _ ≤ _ := h
  rw [div_pow,div_le_iff₀ (by positivity)]
  have id : (t*y-c*x)^2+(t*(x-t*d)+c*(y-c*d))^2 =
      r^2*((x-t*d)^2+(y-c*d)^2) := by
    linear_combination ((x-t*d)^2+(y-c*d)^2)*axis
  have rle := mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith)
    (show 0 ≤ 4*n*(K+r^2)*r^2 by positivity)
  linarith only [id,sq_nonneg (t*(x-t*d)+c*(y-c*d)),rle,
    mul_le_mul_of_nonneg_left (add_le_add xerr yerr) (sq_nonneg r)]

/-- Pigeonhole the rank jump and the residue of its starting rank.
Distinct intervals in this class can touch but cannot overlap in their interiors. -/
lemma rank_group {α : Type*} (S : Finset α) (d b : α → ℝ)
    {J : ℝ → ℕ} {E : ℝ → ℝ} {F : Finset ℝ} {H : ℕ} {n r : ℝ}
    (pos : 1 ≤ H) (small : r < H)
    (large : 1024*(H : ℝ)^2 ≤ n) (count : n ≤ 32*S.card)
    (rank : ∀ x ∈ F, x = J x + E x ∧ 0 ≤ E x ∧ E x ≤ H)
    (mono : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → E x ≤ E y)
    (strict : ∀ x ∈ F, ∀ y ∈ F, x < y → J x < J y)
    (rows : ∀ p ∈ S, d p ∈ F ∧ b p ∈ F ∧ d p < b p ∧ b p-d p ≤ r)
    (pair : ∀ p ∈ S, ∀ q ∈ S, d p = d q → b p = b q → p=q) :
    ∃ U ⊆ S, n ≤ 64*(H : ℝ)^2*U.card ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ r ∧ ∀ p ∈ U, t ≤ b p-d p ∧
        n*(b p-d p-t) ≤ 128*(H : ℝ)^3 := by
  classical
  have ph : 1 ≤ (H : ℝ) := by exact_mod_cast pos
  let f := fun p => (J (b p)-J (d p), J (d p)%H)
  have data (p) (hp : p ∈ S) :
      J (d p) < J (b p) ∧ ((J (b p)-J (d p) : ℕ) : ℝ) ≤ b p-d p := by
    obtain ⟨a,c,l,_⟩ := rows p hp
    have h := strict _ a _ c l
    rw [Nat.cast_sub h.le]
    exact ⟨h,by linarith only [(rank _ a).1,(rank _ c).1,mono _ a _ c l.le]⟩
  have mem (p) (hp : p ∈ S) : f p ∈ range H ×ˢ range H := by
    have h := (data p hp).2.trans_lt ((rows p hp).2.2.2.trans_lt small)
    exact mem_product.mpr ⟨mem_range.mpr (by exact_mod_cast h),
      mem_range.mpr (Nat.mod_lt _ pos)⟩
  have ne : (range H ×ˢ range H).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr pos,mem_range.mpr pos⟩⟩
  obtain ⟨T,sub,many,⟨i,j⟩,tag,lab⟩ := bucket S _ ne f mem
  rw [card_product,card_range] at many
  have atT (p) (hp : p ∈ T) : J (b p) = J (d p)+i ∧ J (d p)%H = j := by
    have h := lab p hp
    unfold f at h
    rw [Prod.mk.injEq] at h
    have t := (data p (sub hp)).1
    omega
  have inj (x) (hx : x ∈ F) (y) (hy : y ∈ F) (e : J x=J y) : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((strict x hx y hy h).ne e)
    · exact h
    exact False.elim ((strict y hy x hx h).ne e.symm)
  have ordered (p) (hp : p ∈ T) (q) (hq : q ∈ T) (lt : J (d p) < J (d q)) :
      E (b p) ≤ E (d q) := by
    have step := residue_spacing ((atT p hp).2.trans (atT q hq).2.symm) lt
    have bp := (rows p (sub hp)).2.1
    have dq := (rows q (sub hq)).1
    apply mono _ bp _ dq
    by_contra! flip
    have bad := strict _ dq _ bp flip
    have hi := mem_range.mp (mem_product.mp tag).1
    have l := (atT p hp).1
    omega
  have num : n ≤ (32*(H : ℝ)^2)*T.card := by
    have c : (S.card : ℝ) ≤ H*H*(T.card : ℝ) := by exact_mod_cast many
    linarith only [c,count]
  have mm : 1 ≤ 32*(H : ℝ)^2 := by nlinarith
  obtain ⟨U,ut,size,ok⟩ := small_steps T (fun p => E (d p)) (fun p => E (b p))
    ph mm (by linarith only [large,sq_nonneg (H : ℝ)]) num
    (fun p hp => (rank _ (rows p (sub hp)).1).2) (by
      intro p hp q hq ne'
      rcases lt_trichotomy (J (d p)) (J (d q)) with h|h|h
      · exact Or.inl (ordered p hp q hq h)
      · have p1 := rows p (sub hp)
        have q1 := rows q (sub hq)
        have e := inj _ p1.1 _ q1.1 h
        have e' := inj _ p1.2.1 _ q1.2.1 (by rw [(atT _ hp).1,(atT _ hq).1,h])
        exact False.elim (ne' (pair p (sub hp) q (sub hq) e e'))
      exact Or.inr (ordered q hq p hp h))
  have bound (p) (hp : p ∈ U) : (i : ℝ) ≤ b p-d p := by
    have h := (data p (sub (ut hp))).2
    rwa [(atT p (ut hp)).1,Nat.add_sub_cancel_left] at h
  have un : U.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero] at size
    nlinarith
  obtain ⟨z,hz⟩ := un
  refine ⟨U,ut.trans sub,by linarith only [size],i,Nat.cast_nonneg _,
    (bound _ hz).trans (rows z (sub (ut hz))).2.2.2,?_⟩
  intro p hp
  have a := rows p (sub (ut hp))
  have e : b p-d p-i = E (b p)-E (d p) := by
    have h := (rank _ a.2.1).1
    rw [(atT _ (ut hp)).1,Nat.cast_add] at h
    linarith only [h,(rank _ a.1).1]
  exact ⟨bound _ hp,by rw [e]; linarith only [ok p hp]⟩

lemma band_from_ray {S : Finset ℝ²} {A B : ℝ²} {n H t r : ℝ}
    (pr : 1 ≤ r) (small : r < H) (pn : 0 < n) (tt : 0 ≤ t) (tr : t ≤ r)
    (X Y : ℝ² → ℝ)
    (metric : ∀ p q, r^2*dist p q^2 = (X p-X q)^2+(Y p-Y q)^2)
    (circ : ∀ p, (X p)^2+(Y p)^2 = r^2*dist p A^2)
    (proj : ∀ p, 2*X p = dist p B^2-dist p A^2-r^2)
    (side : ∀ p ∈ S, ∀ q ∈ S, (Y p < 0 ↔ Y q < 0))
    (rows : ∀ p ∈ S, dist p A ≤ n ∧ dist p B-dist p A ≤ r ∧
      t ≤ dist p B-dist p A ∧ n*(dist p B-dist p A-t) ≤ 128*H^3) :
    ∃ X' Y' : ℝ² → ℝ, (∀ p q, dist p q^2 = (X' p-X' q)^2+(Y' p-Y' q)^2) ∧
      ∃ l W : ℝ, 0 < W ∧ W^2 ≤ 2064*H^3*n ∧ ∀ p ∈ S, l ≤ Y' p ∧ Y' p ≤ l+W := by
  have rr : 0 < r := by linarith
  have hh := rr.trans small
  let u := Real.sqrt (r^2-t^2)
  have uu : u^2=r^2-t^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ tt tr 2))
  have pu : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨c,axis,sign⟩ : ∃ c : ℝ, t^2+c^2=r^2 ∧ ∀ p ∈ S, 0 ≤ Y p*c := by
    by_cases h : ∃ q ∈ S, Y q < 0
    · obtain ⟨q,hq,l⟩ := h
      exact ⟨-u, by rw [neg_sq,uu]; ring,fun p hp =>
        mul_nonneg_of_nonpos_of_nonpos ((side p hp q hq).mpr l).le (by linarith)⟩
    push Not at h
    exact ⟨u,by rw [uu]; ring,fun p hp => mul_nonneg (h _ hp) pu⟩
  let w := Real.sqrt (516*H^3*n)
  have ww : w^2=516*H^3*n := Real.sq_sqrt (by positivity)
  have pw : 0 < w := by unfold w; positivity
  refine ⟨fun p => (t*X p+c*Y p)/r^2, fun p => (t*Y p-c*X p)/r^2,?_,
    -w,2*w,by positivity,by rw [mul_pow,ww]; linarith,?_⟩
  · intro p q
    rw [div_sub_div_same,div_sub_div_same,div_pow,div_pow,← add_div,eq_div_iff (by positivity)]
    calc
      _ = (t^2+c^2)*((X p-X q)^2+(Y p-Y q)^2) := by rw [axis,← metric]; ring
      _ = _ := by ring
  intro p hp
  obtain ⟨dn,up,lo,err⟩ := rows p hp
  have e := ray_width pr dist_nonneg dn tt lo up err (circ p) (proj p) axis (sign p hp)
  have r3 : r^2 ≤ H^3 := (pow_le_pow_left₀ rr.le small.le 2).trans
    (pow_le_pow_right₀ (pr.trans small.le) (by decide))
  have b : |(t*Y p-c*X p)/r^2| ≤ w := by
    rw [← sq_le_sq₀ (abs_nonneg _) pw.le,sq_abs,ww]
    linarith only [e,mul_le_mul_of_nonneg_left r3 pn.le]
  rw [show -w+2*w=w by ring]
  exact abs_le.mp b

/-- A spectrum missing at most H-1 ranks forces a large strip subset.
The bound holds pointwise, including when H varies with the set. -/
theorem deficit_strip {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {H : ℕ} (pos : 1 ≤ H) (size : 1024*H^2 ≤ P.card)
    (hk : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H) :
    ∃ U ⊆ P, P.card ≤ 64*H^2*U.card ∧
      ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
      ∃ l W : ℝ, 0 < W ∧ W^2 ≤ 2064*(H : ℝ)^3*P.card ∧
        ∀ p ∈ U, l ≤ Y p ∧ Y p ≤ l+W := by
  classical
  have base : 1024 ≤ P.card := le_trans
    (Nat.le_mul_of_pos_right _ (pow_pos pos 2)) size
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let F := (finite_spectrum P).toFinset
  have spec {x y : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (neq : x ≠ y) : dist x y ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,neq,rfl⟩
  have neF : F.Nonempty := ⟨_,spec hp hq ne⟩
  have m := F.min'_mem neF
  rw [Set.Finite.mem_toFinset] at m
  obtain ⟨u,hu,v,hv,uv,eq⟩ := m
  let r := dist u v
  let n := (P.card : ℝ)
  let D := diam (P : Set ℝ²)
  have pr : 1 ≤ r := positive_gap s hu hv uv
  have pn : 0 < n := by unfold n; exact_mod_cast (show 0 < P.card by omega)
  have loss : D - F.card < (H : ℝ)-1 := by
    rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
    change P.card ≤ F.card + H at hk
    have c : n ≤ F.card + (H : ℝ) := by unfold n; exact_mod_cast hk
    change D < n-1 at bad
    linarith only [bad,c]
  have bounds : ∀ x ∈ F, 1+(r-1) ≤ x ∧ x ≤ D := by
    intro x hx
    have mn := F.min'_le x hx
    rw [eq] at mn
    refine ⟨by unfold r; linarith only [mn],?_⟩
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨a,ha,b,hb,_,rfl⟩ := hx
    exact dist_le_diam_of_mem P.finite_toSet.isBounded ha hb
  have sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y| := by
    intro x hx y hy neq
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨a,ha,b,hb,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s a b i j ha hb hi hj neq
  obtain ⟨J,E,rank,mono,strict⟩ := ordered_ranks F bounds sep
  have small : r < H := by
    obtain ⟨_,e,f⟩ := rank _ (spec hu hv uv)
    linarith only [e,f,loss]
  obtain ⟨A,hA,B,hB,hAB,S,subS,manyS,closer⟩ := orient hu hv uv s base bad
  obtain ⟨X,Y,metric,circ,proj⟩ := chart A B (show dist A B=r from hAB)
  obtain ⟨V,subV,manyV,side⟩ := same_side S Y
  have sub : V ⊆ P := subV.trans subS
  let d := fun x => dist x A
  let b := fun x => dist x B
  have rows (x) (hx : x ∈ V) :
      d x ∈ F ∧ b x ∈ F ∧ d x < b x ∧ b x-d x ≤ r := by
    obtain ⟨pd,lt⟩ := closer x (subV hx)
    refine ⟨spec (sub hx) hA (dist_pos.mp pd),spec (sub hx) hB (dist_pos.mp (pd.trans lt)),lt,?_⟩
    have h := dist_triangle x A B
    rw [hAB] at h
    unfold b d r
    linarith only [h]
  have pair (x) (hx : x ∈ V) (y) (hy : y ∈ V) (a : d x = d y) (c : b x = b y) : x=y := by
    unfold d at a
    unfold b at c
    have h := proj x
    rw [a,c] at h
    have ex : X x=X y := by linarith only [h,proj y]
    have hh := circ x
    rw [ex,a] at hh
    have ey := abs_inj (show (Y x)^2=(Y y)^2 by linarith only [hh,circ y]) (side x hx y hy)
    have zero := metric x y
    rw [ex,ey,sub_self,sub_self] at zero
    by_contra neq
    have rr : 0 < r := by linarith only [pr]
    have dd := dist_pos.mpr neq
    exact (show 0 < r^2*dist x y^2 by positivity).ne' (by simpa using zero)
  have count : n ≤ 32*V.card := by
    unfold n
    exact_mod_cast (show P.card ≤ 32*V.card by omega)
  have large : 1024*(H : ℝ)^2 ≤ n := by unfold n; exact_mod_cast size
  obtain ⟨U,inc,num,t,tt,tr,good⟩ := rank_group V d b pos small large count (J:=J) (E:=E)
    (F:=F) (fun x hx => by
      obtain ⟨a,e,f⟩ := rank x hx
      exact ⟨a,by linarith only [pr,e],by linarith only [loss,f]⟩) mono strict rows pair
  refine ⟨U,inc.trans sub,by unfold n at num; exact_mod_cast num,?_⟩
  apply band_from_ray pr small pn tt tr X Y metric circ proj
    (fun x hx y hy => side x (inc hx) y (inc hy))
  intro x hx
  have le := (bounds _ (rows x (inc hx)).1).2
  change D < n-1 at bad
  exact ⟨le.trans (by linarith only [bad]),(rows _ (inc hx)).2.2.2,good _ hx⟩

/-- Explicit rich direct motions from the spectrum alone. -/
theorem deficit_motions {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {H : ℕ} (pos : 1 ≤ H) (size : 12800000000000*H^7 ≤ P.card)
    (hk : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H) :
    ∃ V : Finset (ℝ² → ℝ²), P.card ≤ 2*(1280000000000*H^7)^5*V.card ∧ ∀ g ∈ V,
      (∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z, g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b) ∧
      P.card ≤ 2*(1280000000000*H^7)^3*(P.filter (fun z => g z ∈ P)).card := by
  classical
  have low : 1024*H^2 ≤ P.card := (Nat.mul_le_mul
    (by decide : 1024 ≤ 12800000000000) (Nat.pow_le_pow_right pos (by decide : 2 ≤ 7))).trans size
  obtain ⟨U,inc,num,X,Y,xy,l,W,pw,wd,ys⟩ := deficit_strip s bad pos low hk
  have hn : 0 < H := pos
  obtain ⟨V,m,acts⟩ := strip_motions s bad inc X Y xy pw ys (64*H^2) (1000000000*H^5)
    (by exact Nat.succ_le_of_lt (by positivity)) (by exact Nat.succ_le_of_lt (by positivity)) num (by
      push_cast
      have e := mul_le_mul_of_nonneg_left wd (show 0 ≤ (H : ℝ)^2 by positivity)
      linarith only [e,show 0 ≤ (H : ℝ)^5*P.card by positivity])
    (le_trans (le_of_eq (by ring)) size)
  have eq : 20*(64*H^2)*(1000000000*H^5) = 1280000000000*H^7 := by ring
  rw [←eq]
  refine ⟨V,m,?_⟩
  intro g hg
  obtain ⟨rg,ct⟩ := acts g hg
  refine ⟨rg,ct.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro z hz
  obtain ⟨v,w⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨inc v,inc w⟩

/-- Unit separation applies to the four endpoints, including coincident ones. -/
lemma close_edges {P : Finset ℝ²} (s : DistancesSeparated P)
    {p q a b : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    (small : dist (q-p) (b-a) < 1) :
    dist p q = dist a b ∧ dist p a = dist q b ∧
    (p 0+q 0-(a 0+b 0))*((q-p) 0-(b-a) 0) +
    (p 1+q 1-(a 1+b 1))*((q-p) 1-(b-a) 1) = 0 := by
  have rule {x y z w : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P)
      (sm : ‖(y-x)-(w-z)‖ < 1) : dist x y=dist z w := by
    by_contra ne
    have e := s x y z w hx hy hz hw ne
    rw [dist_comm x y,dist_comm z w,dist_eq_norm,dist_eq_norm] at e
    exact sm.not_ge (e.trans (abs_norm_sub_norm_le _ _))
  rw [dist_eq_norm] at small
  have h := rule hp ha hq hb (by rw [show a-p-(b-q)=q-p-(b-a) by abel]; exact small)
  refine ⟨rule hp hq ha hb small,h,?_⟩
  have hh := congrArg (fun x : ℝ => x^2) h
  rw [sqdist,sqdist] at hh
  simp only [PiLp.sub_apply]
  linear_combination -hh

lemma nonzero_coords {a b : ℝ²} (ne : a ≠ b) :
    a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
  by_contra! h
  apply ne
  ext i
  fin_cases i
  · exact h.1
  exact h.2

lemma chord_normal {a b : ℝ²} {u v : ℝ}
    (ne : a ≠ b) (rad : (a 0)^2+(a 1)^2=(b 0)^2+(b 1)^2)
    (orth : u*(a 0-b 0)+v*(a 1-b 1)=0) :
    u*(a 1+b 1)-v*(a 0+b 0)=0 := by
  rcases nonzero_coords ne with e|e
  · apply (mul_eq_zero.mp (show (a 0-b 0)*(u*(a 1+b 1)-v*(a 0+b 0))=0 by
      linear_combination (a 1+b 1)*orth-v*rad)).resolve_left (sub_ne_zero.mpr e)
  apply (mul_eq_zero.mp (show (a 1-b 1)*(u*(a 1+b 1)-v*(a 0+b 0))=0 by
    linear_combination u*rad-(a 0+b 0)*orth)).resolve_left (sub_ne_zero.mpr e)

lemma three_directions {a b c : ℝ²} {u v : ℝ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rad : (a 0)^2+(a 1)^2=(c 0)^2+(c 1)^2)
    (rad' : (b 0)^2+(b 1)^2=(c 0)^2+(c 1)^2)
    (h : u*(a 0-c 0)+v*(a 1-c 1)=0)
    (k : u*(b 0-c 0)+v*(b 1-c 1)=0) : u=0 ∧ v=0 := by
  have e : u*(a 1-b 1)-v*(a 0-b 0)=0 := by
    linarith only [chord_normal ac rad h,chord_normal bc rad' k]
  have f : u*(a 0-b 0)+v*(a 1-b 1)=0 := by linarith only [h,k]
  have z : (a 0-b 0)^2+(a 1-b 1)^2 ≠ 0 := by
    rw [← sqdist]
    exact pow_ne_zero _ (dist_ne_zero.mpr ab)
  constructor
  · exact (mul_eq_zero.mp (show ((a 0-b 0)^2+(a 1-b 1)^2)*u=0 by
      linear_combination (a 0-b 0)*f+(a 1-b 1)*e)).resolve_left z
  exact (mul_eq_zero.mp (show ((a 0-b 0)^2+(a 1-b 1)^2)*v=0 by
    linear_combination (a 1-b 1)*f-(a 0-b 0)*e)).resolve_left z

lemma spin_coeff {x y : ℝ} {a b : ℝ²} (ab : a ≠ b)
    (h : x*(a 0-b 0)+y*(a 1-b 1)=0) :
    ∃ t : ℝ, x= -t*(a 1-b 1) ∧ y=t*(a 0-b 0) := by
  rcases nonzero_coords ab with e|e
  · have h0 := sub_ne_zero.mpr e
    refine ⟨y/(a 0-b 0),?_,by field_simp⟩
    field_simp
    linarith only [h]
  have h1 := sub_ne_zero.mpr e
  refine ⟨-x/(a 1-b 1),by field_simp,?_⟩
  field_simp
  linarith only [h]

/-- Three distinct directions determine the same quarter-turn formula even
when a direction occurs at several indices. X and Y are doubled midpoints. -/
lemma midpoint_frame {ι : Type*} (V : ι → ℝ²) (X Y : ι → ℝ)
    (rad : ∀ i j, (V i 0)^2+(V i 1)^2=(V j 0)^2+(V j 1)^2)
    (dot : ∀ i j, (X i-X j)*(V i 0-V j 0)+(Y i-Y j)*(V i 1-V j 1)=0)
    {a b c : ι} (ab : V a ≠ V b) (ac : V a ≠ V c) (bc : V b ≠ V c) :
    ∃ x y t : ℝ, ∀ i, X i=x-t*V i 1 ∧ Y i=y+t*V i 0 := by
  obtain ⟨t,e,f⟩ := spin_coeff ab (dot a b)
  let x := X a+t*V a 1
  let y := Y a-t*V a 0
  let fits := fun i => X i=x-t*V i 1 ∧ Y i=y+t*V i 0
  have ha : fits a := by unfold fits x y; constructor <;> ring
  have hb : fits b := by unfold fits x y; constructor <;> linarith only [e,f]
  have step (i j) (h : fits j) :
      (X i-(x-t*V i 1))*(V j 0-V i 0)+(Y i-(y+t*V i 0))*(V j 1-V i 1)=0 := by
    have u := dot i j
    rw [h.1,h.2] at u
    linear_combination -u
  have complete (i j k) (hj : fits j) (hk : fits k) (jk : V j ≠ V k)
      (ji : V j ≠ V i) (ki : V k ≠ V i) : fits i := by
    have p := three_directions jk ji ki (rad j i) (rad k i) (step i j hj) (step i k hk)
    exact ⟨sub_eq_zero.mp p.1,sub_eq_zero.mp p.2⟩
  have hc := complete c a b ha hb ab ac bc
  refine ⟨x,y,t,?_⟩
  intro i
  by_cases h : V a=V i
  · exact complete i b c hb hc bc (h ▸ ab.symm) (h ▸ ac.symm)
  by_cases k : V b=V i
  · exact complete i a c ha hc ac h (k ▸ bc.symm)
  exact complete i a b ha hb ab h k

lemma endpoints_radius {p q : ℝ²} {x y t : ℝ}
    (hx : p 0+q 0=x-t*(q-p) 1) (hy : p 1+q 1=y+t*(q-p) 0) :
    dist p (!₂[x/2,y/2] : ℝ²)^2 = (1+t^2)*dist p q^2/4 ∧
    dist q (!₂[x/2,y/2] : ℝ²)^2 = (1+t^2)*dist p q^2/4 := by
  simp only [PiLp.sub_apply] at hx hy
  have ex : x=p 0+q 0+t*(q 1-p 1) := by linarith only [hx]
  have ey : y=p 1+q 1-t*(q 0-p 0) := by linarith only [hy]
  rw [sqdist,sqdist,sqdist]
  change (p 0-x/2)^2+(p 1-y/2)^2=_ ∧ (q 0-x/2)^2+(q 1-y/2)^2=_
  rw [ex,ey]
  constructor <;> ring

/-- Complete classification for nonempty indexed families of directed
segments of displacement diameter less than one. The middle alternative
puts all doubled midpoints on one line. The last gives a common circle
and a common quarter-turn coefficient. -/
theorem displacement_cluster {P : Finset ℝ²} (s : DistancesSeparated P)
    {ι : Type*} (a : ι) (p q : ι → ℝ²)
    (hp : ∀ i, p i ∈ P) (hq : ∀ i, q i ∈ P)
    (small : ∀ i j, dist (q i-p i) (q j-p j) < 1) :
    (∀ i, q i-p i=q a-p a) ∨
    (∃ b : ι, q b-p b ≠ q a-p a ∧
      (∀ i, q i-p i=q a-p a ∨ q i-p i=q b-p b) ∧
      ∃ u v d : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ i,
        u*(p i 0+q i 0)+v*(p i 1+q i 1)=d) ∨
    (∃ o : ℝ², ∃ t R : ℝ, 0 < R ∧ ∀ i,
      p i 0+q i 0=2*o 0-t*(q i-p i) 1 ∧ p i 1+q i 1=2*o 1+t*(q i-p i) 0 ∧
      dist (p i) o=R ∧ dist (q i) o=R) := by
  let V := fun i => q i-p i
  let X := fun i => p i 0+q i 0
  let Y := fun i => p i 1+q i 1
  have edges (i j) := close_edges s (hp i) (hq i) (hp j) (hq j) (small i j)
  have eq (i j) : dist (p i) (q i)=dist (p j) (q j) := (edges i j).1
  have dot (i j) : (X i-X j)*(V i 0-V j 0)+(Y i-Y j)*(V i 1-V j 1)=0 :=
    (edges i j).2.2
  have rad (i j) : (V i 0)^2+(V i 1)^2=(V j 0)^2+(V j 1)^2 := by
    have h : dist (q i) (p i)^2=dist (q j) (p j)^2 := by
      rw [dist_comm,dist_comm (q j),eq i j]
    rw [sqdist,sqdist] at h
    exact h
  by_cases h : ∀ i, V i=V a
  · exact Or.inl h
  push Not at h
  obtain ⟨b,ba⟩ := h
  by_cases two : ∀ i, V i=V a ∨ V i=V b
  · let u := V a 0-V b 0
    let v := V a 1-V b 1
    refine Or.inr (Or.inl ⟨b,ba,two,u,v,u*X a+v*Y a,?_,?_⟩)
    · exact (nonzero_coords ba.symm).imp sub_ne_zero.mpr sub_ne_zero.mpr
    intro i
    change u*X i+v*Y i=u*X a+v*Y a
    unfold u v
    rcases two i with e|e
    · have h := dot i b
      rw [e] at h
      linarith only [h,dot a b]
    have h := dot i a
    rw [e] at h
    linarith only [h]
  push Not at two
  obtain ⟨c,ca,cb⟩ := two
  obtain ⟨x,y,t,frame⟩ := midpoint_frame V X Y rad dot ba.symm ca.symm cb.symm
  have non : p a ≠ q a := by
    intro h
    have k : p b=q b := dist_eq_zero.mp (by rw [eq b a,h,dist_self])
    apply ba
    unfold V
    rw [k,h,sub_self,sub_self]
  let R := Real.sqrt ((1+t^2)*dist (p a) (q a)^2/4)
  have pos := dist_pos.mpr non
  have pr : 0 < R := by unfold R; positivity
  have rr : R^2 = (1+t^2)*dist (p a) (q a)^2/4 := Real.sq_sqrt (by positivity)
  refine Or.inr (Or.inr ⟨!₂[x/2,y/2],t,R,pr,?_⟩)
  intro i
  obtain ⟨fx,fy⟩ := frame i
  have e := endpoints_radius (p:=p i) (q:=q i) (x:=x) (y:=y) (t:=t) fx fy
  rw [eq i a,← rr] at e
  refine ⟨?_,?_,?_,?_⟩
  · change X i = 2*(x/2)-t*V i 1
    linarith only [fx]
  · change Y i = 2*(y/2)+t*V i 0
    linarith only [fy]
  · exact (sq_eq_sq₀ dist_nonneg pr.le).mp e.1
  exact (sq_eq_sq₀ dist_nonneg pr.le).mp e.2


/- A fixed-axis proof by projecting intervals and packing the
remaining orientations in a semicircle at each realized length. -/
namespace E100Proj
open Real MeasureTheory
lemma abs_pack {α : Type*} (S : Finset α) (f : α → ℝ)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |f x-f y|) :
    (S.card : ℝ)^2 ≤ 1+4*∑ x ∈ S, |f x| := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sz : S.card ≤ 1
    · have a : (S.card : ℝ) ≤ 1 := by exact_mod_cast sz
      have b : 0 ≤ ∑ x ∈ S, |f x| := by positivity
      nlinarith [Nat.cast_nonneg (α:=ℝ) S.card]
    have ne := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨x,hx,lo⟩ := S.exists_min_image f ne
    obtain ⟨y,hy,hi⟩ := S.exists_max_image f ne
    have count := pack S f zero_lt_one (sub_nonneg.mpr (lo y hy)) sep (by
      intro i a j b
      exact abs_le.mpr ⟨by linarith [lo i a,hi j b],by linarith [lo j b,hi i a]⟩)
    have big : (2:ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    have yx : y ≠ x := by rintro rfl; linarith
    have yh := mem_erase.mpr ⟨yx,hy⟩
    have sub : (S.erase x).erase y ⊂ S :=
      lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hx)
    have a := ih _ sub (fun i u j v => sep i (sub.1 u) j (sub.1 v))
    have card : (((S.erase x).erase y).card : ℝ) + 2 = S.card := by
      exact_mod_cast (show ((S.erase x).erase y).card+2=S.card by
        rw [card_erase_of_mem yh,card_erase_of_mem hx]; omega)
    rw [sum_erase_eq_sub yh,sum_erase_eq_sub hx] at a
    rw [show (((S.erase x).erase y).card : ℝ) = S.card-2 by linarith] at a
    nlinarith [le_abs_self (f y),neg_le_abs (f x)]

lemma color_strip {α : Type*} (S : Finset α) (f : α → ℝ) (b : ℕ)
    (cap : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, |f x-f y| < 1) → T.card ≤ b) :
    ∃ c : α → ℕ, (∀ x ∈ S, c x < b) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → 1 ≤ |f x-f y| := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with emp|ne
    · subst S; exact ⟨fun _ => 0, by simp⟩
    obtain ⟨x,hx,lo⟩ := S.exists_min_image f ne
    obtain ⟨c,small,good⟩ := ih _ (erase_ssubset hx) (fun T h => cap T (h.trans (erase_subset _ _)))
    let T := S.filter (fun y => f y < f x+1)
    have xt : x ∈ T := mem_filter.mpr ⟨hx,by linarith⟩
    have count := cap T (filter_subset _ _) (by
      intro i a j d
      obtain ⟨u,v⟩ := mem_filter.mp a
      obtain ⟨w,z⟩ := mem_filter.mp d
      exact abs_lt.mpr ⟨by linarith [lo i u],by linarith [lo j w]⟩)
    obtain ⟨k,hk,out⟩ : ∃ k ∈ range b, k ∉ (T.erase x).image c := by
      by_contra! h
      have hsub : range b ⊆ (T.erase x).image c := fun _ => h _
      have le := (card_le_card hsub).trans card_image_le
      rw [card_range,card_erase_of_mem xt] at le
      have := card_pos.mpr (show T.Nonempty from ⟨_,xt⟩)
      omega
    have gap (i) (a : i ∈ S) (w : i ≠ x) (v : c i = k) : 1 ≤ |f x-f i| := by
      by_contra! h
      exact out (mem_image.mpr ⟨i,mem_erase.mpr ⟨w,mem_filter.mpr
        ⟨a,by linarith [(abs_lt.mp h).1]⟩⟩,v⟩)
    refine ⟨fun i => if i=x then k else c i,?_,?_⟩
    · intro i a
      dsimp only; split
      · exact mem_range.mp hk
      · rename_i hi; exact small _ (mem_erase.mpr ⟨hi,a⟩)
    intro i a j d h v
    by_cases ix : i=x
    · subst i
      exact gap j d h.symm (by simpa [h.symm] using v.symm)
    by_cases jx : j=x
    · subst j
      rw [abs_sub_comm]
      exact gap i a ix (by simpa [ix] using v)
    exact good _ (mem_erase.mpr ⟨ix,a⟩) _ (mem_erase.mpr ⟨jx,d⟩) h (by simpa [ix,jx] using v)

lemma tent_pack {α : Type*} (S : Finset α) (f : α → ℝ) (b : ℕ) (u : ℝ)
    (cap : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, |f x-f y| < 1) → T.card ≤ b) :
    ∑ x ∈ S, (u-|f x|) ≤ b*(u^2+1/4) := by
  obtain ⟨c,sm,good⟩ := color_strip S f b cap
  rw [← sum_fiberwise_of_maps_to (t:=range b) (g:=c) (fun i hi => mem_range.mpr (sm i hi))]
  refine (sum_le_sum (g:=fun _ => u^2+1/4) ?_).trans (by simp [mul_add])
  intro j _
  let T := S.filter (fun i => c i=j)
  have a := abs_pack T f (by
    intro i hi k hk h
    exact good i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 h
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
  change ∑ x ∈ T, (u-|f x|) ≤ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  nlinarith [sq_nonneg ((T.card:ℝ)-2*u)]
end E100Proj

namespace E100Proj
open Real MeasureTheory

lemma as_bound {x : ℝ} (hx : |x| ≤ 1) :
    |arcsin x| ≤ |x| + 0.7*|x|^3 := by
  have sz := abs_le.mp hx
  have bound := mul_abs_le_abs_sin (x:=arcsin x)
    (abs_le.mpr ⟨by linarith [neg_pi_div_two_le_arcsin x],arcsin_le_pi_div_two x⟩)
  rw [sin_arcsin sz.1 sz.2,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at bound
  have h : |arcsin x| ≤ 1.6*|x| := by nlinarith [abs_nonneg x,pi_lt_d2]
  have u := Real.sin_ge_sub_cube (abs_nonneg (arcsin x))
  have e : sin |arcsin x| ≤ |x| := by
    rcases le_total 0 (arcsin x) with k|k
    · rw [abs_of_nonneg k,sin_arcsin sz.1 sz.2]; exact le_abs_self _
    · rw [abs_of_nonpos k,sin_neg,sin_arcsin sz.1 sz.2]; exact neg_le_abs _
  have a := pow_le_pow_left₀ (abs_nonneg _) h 3
  nlinarith [show 0 ≤ |x|^3 by positivity]

lemma stretch_pos (t d : ℝ) : 1 ≤ (1+0.7*min 1 ((t/d)^2)) := by
  have : 0 ≤ min 1 ((t/d)^2) := le_min zero_le_one (sq_nonneg _)
  linarith

lemma slope {d t x : ℝ} (pd : 0 < d) (w : |x| ≤ d) (p : |x| ≤ t) :
    |d*arcsin (x/d)| ≤ (1+0.7*min 1 ((t/d)^2)) * |x| := by
  have a : |x/d| ≤ 1 := by rw [abs_div,abs_of_pos pd]; exact (div_le_one pd).mpr w
  have b : |x/d| ≤ t/d := by rw [abs_div,abs_of_pos pd]; exact div_le_div_of_nonneg_right p pd.le
  have h : |x/d|^2 ≤ min 1 ((t/d)^2) :=
    le_min (by nlinarith [abs_nonneg (x/d)]) (pow_le_pow_left₀ (abs_nonneg _) b 2)
  have k : |arcsin (x/d)| ≤ (1+0.7*min 1 ((t/d)^2)) * |x/d| := by
    nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg (x/d)),as_bound a]
  rw [abs_mul,abs_of_pos pd]
  refine (mul_le_mul_of_nonneg_left k pd.le).trans_eq ?_
  rw [abs_div,abs_of_pos pd]
  field_simp

lemma polar_y {x y d : ℝ} (pd : 0 < d) (py : 0 ≤ y) (eq : x^2+y^2=d^2) :
    |x| ≤ d ∧ d * sin (arcsin (x/d)) = x ∧ d * cos (arcsin (x/d)) = y := by
  have a : |x| ≤ d := by nlinarith [sq_abs x,abs_nonneg x,sq_nonneg y]
  have b : |x/d| ≤ 1 := by rw [abs_div,abs_of_pos pd]; exact (div_le_one pd).mpr a
  have h := abs_le.mp b
  refine ⟨a,by rw [sin_arcsin h.1 h.2]; field_simp,?_⟩
  rw [cos_arcsin]
  apply (sq_eq_sq₀ (by positivity) py).mp
  rw [mul_pow,Real.sq_sqrt (by nlinarith [sq_abs (x/d),abs_nonneg (x/d)])]
  field_simp
  nlinarith

lemma arc_lipschitz {x y u v d : ℝ} (pd : 0 < d) (py : 0 ≤ y) (pv : 0 ≤ v)
    (e : x^2+y^2=d^2) (f : u^2+v^2=d^2) :
    (x-u)^2+(y-v)^2 ≤ (d*arcsin (x/d)-d*arcsin (u/d))^2 := by
  obtain ⟨_,h1,h2⟩ := polar_y pd py e
  obtain ⟨_,h3,h4⟩ := polar_y pd pv f
  let z := arcsin (x/d) - arcsin (u/d)
  have a := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=z/2)) 2
  rw [sq_abs,sq_abs,Real.sin_sq] at a
  have b := Real.cos_two_mul (z/2)
  rw [show 2*(z/2)=z by ring] at b
  have k : 2-2*cos z ≤ z^2 := by linarith
  have g : d^2*cos z=y*v+x*u := by
    unfold z
    rw [cos_sub]
    linear_combination d*cos (arcsin (u/d))*h2 + y*h4 + d*sin (arcsin (u/d))*h1+x*h3
  have l := mul_le_mul_of_nonneg_left k (sq_nonneg d)
  rw [← mul_sub]
  change _ ≤ (d*z)^2
  nlinarith only [l,g,e,f]
end E100Proj

namespace E100Proj
open Real MeasureTheory

lemma shadow {α : Type*} (A : Finset α) (f : α → ℝ) {t : ℝ} (pt : 0 < t)
    (ne : A.Nonempty) (span : ∀ i ∈ A, ∀ j ∈ A, f i-f j ≤ A.card) :
    A.card*t^2-t^3 ≤ ∑ i ∈ A, ∑ j ∈ A, max (t-|f i-f j|) 0 := by
  obtain ⟨p,hp,lo⟩ := A.exists_min_image f ne
  let S := Set.Icc (f p) (f p + A.card + t)
  let B := fun i => Set.Icc (f i) (f i + t)
  let F := fun i => (B i).indicator (fun _ : ℝ => (1:ℝ))
  have bm (i) : MeasurableSet (B i) := measurableSet_Icc
  have bs (i) (hi : i ∈ A) : B i ⊆ S :=
    Set.Icc_subset_Icc (lo i hi) (by linarith [span i hi p hp])
  have finite : volume S ≠ ⊤ := measure_Icc_lt_top.ne
  have intg (U : Set ℝ) (meas : MeasurableSet U) :
      IntegrableOn (U.indicator (fun _ => (1:ℝ))) S volume :=
    (integrableOn_const finite).indicator meas
  have value (U : Set ℝ) (meas : MeasurableSet U) (sub : U ⊆ S) :
      ∫ x in S, U.indicator (fun _ => (1:ℝ)) x = volume.real U := by
    rw [setIntegral_indicator meas,Set.inter_eq_right.mpr sub,setIntegral_const]
    simp
  have fin (i : α) : IntegrableOn (F i) S volume := intg _ (bm i)
  have pair (i j : α) :
      (fun x => F i x * F j x) = (B i ∩ B j).indicator (fun _ => (1:ℝ)) := by
    ext x
    simp only [F,Set.indicator,Set.mem_inter_iff]
    split_ifs <;> simp_all only [mul_one,zero_mul,mul_zero] <;> tauto
  have rect (i j) : IntegrableOn (fun x => F i x * F j x) S volume := by
    rw [pair]; exact intg _ ((bm i).inter (bm j))
  have lengths (i) (hi : i ∈ A) : ∫ x in S, F i x = t := by
    dsimp only [F]
    rw [value _ (bm i) (bs i hi),Real.volume_real_Icc,add_sub_cancel_left,max_eq_left pt.le]
  have common (i) (hi : i ∈ A) (j) :
      ∫ x in S, F i x * F j x = max (t-|f i-f j|) 0 := by
    rw [pair,value _ ((bm i).inter (bm j)) (Set.inter_subset_left.trans (bs i hi))]
    dsimp only [B]
    rw [Set.Icc_inter_Icc,Real.volume_real_Icc]
    change max (min (f i+t) (f j+t) - max (f i) (f j)) 0 = _
    congr 1
    rcases le_total (f i) (f j) with l|l
    · rw [max_eq_right l,min_eq_left (add_le_add_left l t),abs_of_nonpos (sub_nonpos.mpr l)]; ring
    · rw [max_eq_left l,min_eq_right (add_le_add_left l t),abs_of_nonneg (sub_nonneg.mpr l)]; ring
  have ints : IntegrableOn (fun x => ∑ i ∈ A, F i x) S volume :=
    integrable_finsetSum A (fun i _ => fin i)
  have intd (i) : IntegrableOn (fun x => ∑ j ∈ A, F i x * F j x) S volume :=
    integrable_finsetSum A (fun j _ => rect i j)
  have triple : IntegrableOn (fun x => ∑ i ∈ A, ∑ j ∈ A, F i x * F j x) S volume :=
    integrable_finsetSum A (fun i _ => intd i)
  have inc := integral_mono (μ:=volume.restrict S)
    ((ints.const_mul (2*t)).sub (integrableOn_const (C:=t^2) finite)) triple
    (show (fun x => 2*t*(∑ i ∈ A, F i x)-t^2) ≤ (fun x => ∑ i ∈ A, ∑ j ∈ A, F i x * F j x) by
      intro x
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      nlinarith [sq_nonneg ((∑ i ∈ A, F i x)-t)])
  simp only [Pi.sub_apply] at inc
  rw [integral_sub (ints.const_mul (2*t)) (integrableOn_const finite), integral_const_mul,
    integral_finsetSum A (fun i _ => fin i),setIntegral_const, smul_eq_mul,
    integral_finsetSum A (fun i _ => intd i)] at inc
  have len : volume.real S = A.card+t := by
    dsimp only [S]; rw [Real.volume_real_Icc,max_eq_left] <;> linarith [Nat.cast_nonneg (α:=ℝ) A.card]
  rw [len,sum_congr rfl lengths,sum_const,nsmul_eq_mul] at inc
  apply le_trans _ (inc.trans (le_of_eq (sum_congr rfl ?_)))
  · apply le_of_eq; ring
  intro i hi
  rw [integral_finsetSum A (fun j _ => rect i j)]
  exact sum_congr rfl (fun j _ => common i hi j)
end E100Proj

namespace E100Proj
open Real MeasureTheory


lemma tail_step {t a d : ℝ} (pt : 0 < t) (pa : 0 ≤ a) (ad : a+1 ≤ d) :
    min 1 ((t/d)^2) + (if d ≤ t then 2*t-d else t^2/d) ≤ (if a ≤ t then 2*t-a else t^2/a) := by
  have pd : 0 < d := by linarith
  by_cases dt : d ≤ t
  · rw [if_pos dt,if_pos (show a ≤ t by linarith)]
    linarith [min_le_left (1:ℝ) ((t/d)^2)]
  rw [if_neg dt]
  refine le_trans (add_le_add_left (min_le_right _ _) _) ?_
  rw [div_pow]
  have step : t^2/d^2 ≤ (d-a)*(t^2/d^2) := le_mul_of_one_le_left (by positivity) (by linarith)
  refine le_trans (add_le_add_left step _) ?_
  split
  · rename_i h
    field_simp
    have k := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (sq_le_sq₀ pt.le pd.le |>.mpr (le_of_not_ge dt)))
    nlinarith only [k,mul_nonneg pt.le (sq_nonneg (d-t))]
  · have p : 0 < a := by linarith
    field_simp
    nlinarith [sq_nonneg (d-a)]

lemma radial_budget {F : Finset ℝ} {t : ℝ} (pt : 0 < t)
    (pos : ∀ x ∈ F, 1 ≤ x)
    (sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y|) :
    ∑ d ∈ F, (1+0.7*min 1 ((t/d)^2)) ≤ F.card+1.4*t := by
  classical
  have part (S : Finset ℝ) (sub : S ⊆ F) (a : ℝ) (pa : 0 ≤ a) (lo : ∀ x ∈ S, a+1 ≤ x) :
      ∑ d ∈ S, min 1 ((t/d)^2) ≤ (if a ≤ t then 2*t-a else t^2/a) := by
    induction S using Finset.strongInductionOn generalizing a with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with em|ne
      · rw [em,sum_empty]
        split
        · linarith
        · exact div_nonneg (sq_nonneg _) pa
      obtain ⟨x,hx,minx⟩ := S.exists_min_image id ne
      have px := lo x hx
      have z := ih _ (erase_ssubset hx) ((erase_subset _ _).trans sub) x
        (show 0 ≤ x by linarith) (by
          intro i hi
          obtain ⟨ne,mem⟩ := mem_erase.mp hi
          have v := sep _ (sub mem) _ (sub hx) ne
          rw [abs_of_nonneg (sub_nonneg.mpr (show x ≤ i from minx i mem))] at v
          linarith)
      rw [← add_sum_erase S _ hx]
      exact (add_le_add_right z _).trans (tail_step pt pa px)
  have e := part F (by exact fun _ h => h) 0 le_rfl (by simpa using pos)
  rw [if_pos pt.le] at e
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]
  linarith
end E100Proj

namespace E100Proj
open Real MeasureTheory

/-- One orientation of each unordered edge. -/
lemma direction (x y : ℝ²) (n : x ≠ y) : (x 1 < y 1 ∨ x 1 = y 1 ∧ x 0 < y 0) ∨ (y 1 < x 1 ∨ y 1 = x 1 ∧ y 0 < x 0) := by
  by_contra! a
  obtain ⟨a,b⟩ := a
  simp only [not_or,not_lt,not_and] at a b
  have l := le_antisymm b.1 a.1
  have h := le_antisymm (b.2 l.symm) (a.2 l)
  exact n (by ext i; fin_cases i <;> assumption)


lemma greedy (E : Finset (ℝ² × ℝ²)) (b : ℕ) :
    ∃ (R : Finset (ℝ² × ℝ²)) (G : Finset (Finset (ℝ² × ℝ²))),
    R ⊆ E ∧ (∀ T ⊆ R, (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1) → T.card ≤ b) ∧
    (∀ T ∈ G, T ⊆ E ∧ T.card = b+1 ∧ (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)) ∧
    (∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U) ∧
    E.card=R.card+G.card*(b+1) := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases cap : ∀ T ⊆ E, (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1) → T.card ≤ b
    · exact ⟨E,∅,fun _ h => h,cap,by simp⟩
    push Not at cap
    obtain ⟨T,hT,cl,ct⟩ := cap
    obtain ⟨U,hU,cu⟩ := exists_subset_card_eq (show b+1 ≤ T.card from ct)
    have sub := hU.trans hT
    have cc := card_sdiff_add_card_eq_card sub
    have lt : E \ U ⊂ E := ssubset_iff_of_subset (sdiff_subset) |>.mpr (by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
      exact ⟨x,sub hx,fun h => (mem_sdiff.mp h).2 hx⟩)
    obtain ⟨R,G,r,cap,good,dis,c⟩ := ih _ lt
    have outside (V) (h : V ∈ G) : Disjoint V U :=
      disjoint_left.mpr (fun _ p => (mem_sdiff.mp ((good V h).1 p)).2)
    have fresh : U ∉ G := by
      intro h
      have e := disjoint_self.mp (outside _ h)
      simp [e] at cu
    refine ⟨R,insert U G,r.trans lt.1,cap,?_,?_,?_⟩
    · intro V h
      rcases mem_insert.mp h with rfl|v
      · exact ⟨sub,cu,fun e p f q => cl e (hU p) f (hU q)⟩
      · exact ⟨(good V v).1.trans lt.1,(good V v).2⟩
    · intro X x Y y n
      rcases mem_insert.mp x with rfl|a <;> rcases mem_insert.mp y with rfl|d
      · exact False.elim (n rfl)
      · exact (outside _ d).symm
      · exact outside _ a
      · exact dis _ a _ d n
    · rw [card_insert_of_notMem fresh,add_mul,one_mul]
      omega

lemma radial_score (S : Finset (ℝ² × ℝ²)) {t d : ℝ}
    (_pt : 0 < t) (pd : 0 < d) (b : ℕ)
    (vec : ∀ e ∈ S, (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) ∧ dist e.1 e.2=d)
    (cap : ∀ T ⊆ S, (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1) → T.card ≤ b) :
    ∑ e ∈ S, (max (t-|e.2 0-e.1 0|) 0) ≤ b*((1+0.7*min 1 ((t/d)^2))*t^2+1/4) := by
  classical
  let x := fun e : ℝ² × ℝ² => e.2 0-e.1 0
  let f := fun e => d*Real.arcsin (x e/d)
  have form (e) (he : e ∈ S) : 0 ≤ e.2 1-e.1 1 ∧ (x e)^2+(e.2 1-e.1 1)^2=d^2 := by
    obtain ⟨h,v⟩ := vec e he
    exact ⟨sub_nonneg.mpr (h.elim le_of_lt (fun a => a.1.le)),
      (sqdist e.2 e.1).symm.trans (by rw [dist_comm,v])⟩
  let U := S.filter (fun e => |x e| ≤ t)
  have sub : U ⊆ S := filter_subset _ _
  have count := tent_pack U f b ((1+0.7*min 1 ((t/d)^2))*t) (by
    intro T st lt
    refine cap T (st.trans sub) ?_
    intro e p g q
    have h := form e (sub (st p))
    have k := form g (sub (st q))
    have z := arc_lipschitz pd h.1 k.1 h.2 k.2
    have gap := lt e p g q
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [sqdist]
    exact z.trans_lt (by rw [← sq_abs]; exact pow_lt_pow_left₀ gap (abs_nonneg _) (by decide))
    )
  have c := stretch_pos t d
  have pos : 0 < (1+0.7*min 1 ((t/d)^2)) := by linarith
  have eq : ∑ e ∈ U, (max (t-|e.2 0-e.1 0|) 0) = ∑ e ∈ S, (max (t-|e.2 0-e.1 0|) 0) :=
    sum_subset sub (by
      intro e p h
      have : t ≤ |x e| := le_of_not_ge (fun k => h (mem_filter.mpr ⟨p,k⟩))
      exact max_eq_right (sub_nonpos.mpr this))
  rw [← eq]
  apply le_of_mul_le_mul_left _ pos
  rw [Finset.mul_sum]
  refine le_trans (b:=∑ e ∈ U, ((1+0.7*min 1 ((t/d)^2))*t-|f e|)) (sum_le_sum ?_) (count.trans ?_)
  · intro e he
    obtain ⟨p,k⟩ := mem_filter.mp he
    have z := slope pd (polar_y pd (form e p).1 (form e p).2).1 k
    change (1+0.7*min 1 ((t/d)^2)) * max (t-|x e|) 0 ≤ (1+0.7*min 1 ((t/d)^2))*t-|d*Real.arcsin (x e/d)|
    rw [max_eq_left (sub_nonneg.mpr k)]
    linarith
  · nlinarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) b)]
end E100Proj

namespace E100Proj
open Real MeasureTheory

lemma all_edges (P : Finset ℝ²) (top : diam (P : Set ℝ²) ≤ (P.card:ℝ)) {t : ℝ} (pt : 0 < t)
    (E : Finset (ℝ² × ℝ²)) (h : ∀ e, e ∈ E ↔ e ∈ P ×ˢ P ∧ (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) :
    P.card*t^2-t^3 ≤ P.card*t+2*∑ e ∈ E, (max (t-|e.2 0-e.1 0|) 0) := by
  classical
  rcases P.eq_empty_or_nonempty with empty|ne
  · subst P; simp only [card_empty,Nat.cast_zero,zero_mul,zero_add,zero_sub]; exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => le_max_right _ _))
  have lb := shadow P (fun x => x 0) pt ne (by
    intro i hi j hj
    have d := (dist_le_diam_of_mem P.finite_toSet.isBounded hi hj).trans top
    have m := sqdist i j
    dsimp only
    nlinarith [dist_nonneg (x:=i) (y:=j),sq_nonneg (i 1-j 1)])
  let f := fun x y : ℝ² => if (x 1 < y 1 ∨ x 1 = y 1 ∧ x 0 < y 0) then (max (t-|y 0-x 0|) 0) else 0
  have eq : ∑ i ∈ P, ∑ j ∈ P, f i j = ∑ e ∈ E, (max (t-|e.2 0-e.1 0|) 0) := by
    have en : E = (P ×ˢ P).filter (fun e => (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) := by ext e; rw [mem_filter]; exact h e
    rw [en,sum_filter,sum_product]
  have upper (i j : ℝ²) :
      max (t-|i 0-j 0|) 0 ≤ (if i=j then t else 0)+f i j+f j i := by
    have u (x y : ℝ²) : 0 ≤ f x y := by
      dsimp only [f]; split
      · exact le_max_right _ _
      · exact le_rfl
    by_cases q : i=j
    · subst j
      rw [if_pos rfl,sub_self,abs_zero,sub_zero,max_eq_left pt.le]
      linarith [u i i]
    rw [if_neg q,zero_add]
    rcases direction i j q with a|a
    · have e : f i j = max (t-|i 0-j 0|) 0 := by simp [f,a,abs_sub_comm]
      rw [← e]; exact le_add_of_nonneg_right (u j i)
    · have e : f j i = max (t-|i 0-j 0|) 0 := by simp [f,a]
      rw [← e]; exact le_add_of_nonneg_left (u i j)
  refine lb.trans ((sum_le_sum (fun i _ => sum_le_sum (fun j _ => upper i j))).trans ?_)
  simp only [sum_add_distrib]
  rw [eq,sum_comm (f:=fun i j => f j i),eq]
  have e : ∑ i ∈ P, ∑ j ∈ P, (if i=j then t else 0) = P.card*t := by
    rw [sum_congr rfl (g:=fun _ => t) (by intro i hi; simp [hi]),sum_const,nsmul_eq_mul]
  rw [e]; linarith

lemma residual (P : Finset ℝ²) (s : DistancesSeparated P) {t : ℝ} (pt : 0 < t)
    (b : ℕ) (R : Finset (ℝ² × ℝ²)) (sub : ∀ e ∈ R, e ∈ P ×ˢ P ∧ (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0))
    (cap : ∀ T ⊆ R, (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1) → T.card ≤ b)
    (k : ℕ) (ke : {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = k) :
    ∑ e ∈ R, (max (t-|e.2 0-e.1 0|) 0) ≤ b*((k+1.4*t)*t^2+k/4) := by
  classical
  let F := (finite_spectrum P).toFinset
  let d := fun e : ℝ² × ℝ² => dist e.1 e.2
  have pp (u) (hu : u ∈ F) : 1 ≤ u := by
    obtain ⟨x,hx,y,hy,n,rfl⟩ := ((finite_spectrum P).mem_toFinset).mp hu
    exact positive_gap s hx hy n
  have sep (u) (hu : u ∈ F) (v) (hv : v ∈ F) (ne : u ≠ v) : 1 ≤ |u-v| := by
    obtain ⟨x,hx,y,hy,_,rfl⟩ := ((finite_spectrum P).mem_toFinset).mp hu
    obtain ⟨z,hz,w,hw,_,rfl⟩ := ((finite_spectrum P).mem_toFinset).mp hv
    exact s _ _ _ _ hx hy hz hw ne
  have mem (e) (he : e ∈ R) : d e ∈ F := by
    obtain ⟨m,h⟩ := sub e he
    obtain ⟨a,c⟩ := mem_product.mp m
    refine ((finite_spectrum P).mem_toFinset).mpr ⟨_,a,_,c,?_,rfl⟩
    intro q
    simp [q] at h
  rw [← sum_fiberwise_of_maps_to mem]
  refine le_trans (b:=∑ u ∈ F, b*((1+0.7*min 1 ((t/u)^2))*t^2+1/4)) (sum_le_sum ?_) ?_
  · intro u hu
    exact radial_score _ pt (zero_lt_one.trans_le (pp u hu)) b
      (fun e he => ⟨(sub _ (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩)
      (fun T h => cap T (h.trans (filter_subset _ _)))
  have val : F.card = k := by rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at ke; exact ke
  have w := radial_budget pt pp sep
  rw [val] at w
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,val]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right w (sq_nonneg t)]


theorem projection (P : Finset ℝ²) (s : DistancesSeparated P)
    (top : diam (P : Set ℝ²) ≤ (P.card:ℝ))
    (k : ℕ) (ke : {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = k)
    (b : ℕ) {t : ℝ} (pt : 0 < t) :
    ∃ G : Finset (Finset (ℝ² × ℝ²)), ((∀ T ∈ G, (∀ e ∈ T, e ∈ P ×ˢ P ∧ (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) ∧ T.card = b+1 ∧ (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)) ∧
      ∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U) ∧
      P.card*t^2-t^3 ≤ P.card*t+2*(G.card*(b+1:ℝ)*t+b*((k+1.4*t)*t^2+k/4)) := by
  classical
  let E := (P ×ˢ P).filter (fun e => (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0))
  obtain ⟨R,G,sub,cap,form,dis,c⟩ := greedy E b
  refine ⟨G,⟨?_,dis⟩,?_⟩
  · intro T h
    exact ⟨fun e u => mem_filter.mp ((form T h).1 u),(form T h).2⟩
  have low := all_edges P top pt E (fun _ => mem_filter)
  have high := residual P s pt b R (fun _ h => mem_filter.mp (sub h)) cap k ke
  have cost : ∑ e ∈ E \ R, (max (t-|e.2 0-e.1 0|) 0) ≤ G.card*(b+1:ℝ)*t := by
    have nc : (E \ R).card = G.card*(b+1) := by rw [card_sdiff_of_subset sub]; omega
    refine (sum_le_sum (g:=fun _ => t) (fun _ _ =>
      max_le (sub_le_self _ (abs_nonneg _)) pt.le)).trans ?_
    rw [sum_const,nsmul_eq_mul,nc,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [← sum_sdiff sub] at low
  linarith only [low,cost,high]

/-- The explicit triple bound, including all small cardinalities. -/
theorem triples (P : Finset ℝ²) (s : DistancesSeparated P)
    (top : diam (P : Set ℝ²) ≤ (P.card:ℝ))
    (few : 5*{d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ P.card) :
    ∃ G : Finset (Finset (ℝ² × ℝ²)), ((∀ T ∈ G, (∀ e ∈ T, e ∈ P ×ˢ P ∧ (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) ∧ T.card = 2+1 ∧ (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)) ∧
      ∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U) ∧ (P.card:ℝ)^2/5400-P.card/6 ≤ G.card := by
  let n := (P.card:ℝ)
  by_cases sm : n ≤ 900
  · exact ⟨∅,by simp,by change n^2/5400-n/6 ≤ _; simp; nlinarith [show 0 ≤ n by positivity]⟩
  let k := {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard
  have h : 5*(k:ℝ) ≤ n := by dsimp only [n,k]; exact_mod_cast few
  have pn : 0 < n := by linarith
  obtain ⟨G,g,u⟩ := projection P s top k rfl 2 (t:=n/80) (by positivity)
  refine ⟨G,g,?_⟩
  norm_num only [Nat.cast_ofNat] at u
  change n^2/5400-n/6 ≤ G.card
  apply le_of_mul_le_mul_left _ pn
  have z : 900^2 ≤ n^2 := by nlinarith
  dsimp only [n] at *
  nlinarith only [u,h,mul_le_mul_of_nonneg_left h (sq_nonneg (P.card:ℝ)),
    mul_le_mul_of_nonneg_left z pn.le,pn]
end E100Proj


/-- Sparse spectrum, with a segment shorter than two. -/
def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ n-3 →
    (∀ S ⊆ P, Collinear ℝ (S : Set ℝ²) → c*S.card < n) →
    (∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      10*n < 7*(P.image X).card*(P.image Y).card) →
    (∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, 0 ≤ W → (∀ p ∈ P, l ≤ Y p ∧ Y p ≤ l+W) → (n : ℝ) < W^2*4096) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1/10000000000000 < (n : ℝ)^2*(dist p q-1)) →
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q < 2) →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

/-- Sparse spectrum, with every positive distance at least two. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ n-3 →
    (∀ S ⊆ P, Collinear ℝ (S : Set ℝ²) → c*S.card < n) →
    (∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      10*n < 7*(P.image X).card*(P.image Y).card) →
    (∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, 0 ≤ W → (∀ p ∈ P, l ≤ Y p ∧ Y p ≤ l+W) → (n : ℝ) < W^2*4096) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 ≤ dist p q) →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R4.H3 := by
  classical
  rintro ⟨c,hc,h1⟩ ⟨d,hd,h2⟩
  filter_upwards [show ∀ᶠ n : ℕ in Filter.atTop, 100000 ≤ n from
    Filter.eventually_ge_atTop 100000,h1,h2,positive_proportion c hc,positive_proportion d hd,occupied_grid] with
    n hn small large lines1 lines2 grid
  intro P hc s hk
  subst n
  have size : 100000 ≤ (P.card : ℝ) := by exact_mod_cast hn
  by_contra! bad
  have holes : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      10*P.card < 7*(P.image X).card*(P.image Y).card := by
    intro X Y xy
    by_contra! filled
    exact bad.not_ge (grid P rfl s X Y xy filled)
  have wide : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, 0 ≤ W → (∀ p ∈ P, l ≤ Y p ∧ Y p ≤ l+W) → (P.card : ℝ) < W^2*4096 := by
    intro X Y xy l W hw band
    by_contra! thin
    exact bad.not_ge (strip_bound s X Y xy hw band (by linarith) thin)
  by_cases short : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q < 2
  · apply bad.not_ge (small P rfl s hk (lines1 P rfl s bad) holes wide _ short)
    intro p hp q hq ne
    by_contra! near
    exact bad.not_ge (almost_unit s size hp hq ne near)
  · apply bad.not_ge (large P rfl s hk (lines2 P rfl s bad) holes wide _)
    intro p hp q hq ne
    exact le_of_not_gt (fun h => short ⟨p,hp,q,hq,ne,h⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R4_H3_R1
