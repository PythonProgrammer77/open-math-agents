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


/- Overlap estimates for arbitrary circles. The chord identities and the
single-circle pin estimate are included from our R4.H2 step so this
file checks independently. -/
lemma chord_ellipse {u v x y s L C : ℝ} (ps : 0 < s)
    (h : u^2+v^2=s^2*L) (k : x^2+y^2=s^2*C) (orth : u*x+v*y=0) :
    C*u^2 + L*x^2 = s^2*L*C := by
  have e : C*u^2=L*y^2 := by
    apply mul_left_cancel₀ (show s^2 ≠ 0 by positivity)
    linear_combination -u^2*k+y^2*h+(u*x-v*y)*orth
  rw [e]
  linear_combination L*k

lemma chord_record {o p a b : ℝ²} {R s : ℝ} (ps : 0 < s) (pin : dist o p=s)
    (ha : dist a o=R) (hb : dist b o=R) :
    (4*R^2-dist a b^2)*(dist a p^2-dist b p^2)^2 +
      dist a b^2*(dist a p^2+dist b p^2-2*(R^2+s^2))^2 =
      4*s^2*dist a b^2*(4*R^2-dist a b^2) := by
  obtain ⟨X,Y,xy,circ,proj⟩ := chart o p pin
  have ca := circ a
  have cb := circ b
  have ea := proj a
  have eb := proj b
  rw [ha] at ca ea
  rw [hb] at cb eb
  have h := chord_ellipse (x:=X a+X b) (y:=Y a+Y b) (C:=4*R^2-dist a b^2)
    ps (xy a b).symm (by linear_combination 2*ca+2*cb+xy a b)
    (by linear_combination ca-cb)
  rw [show dist a p^2-dist b p^2=2*(X a-X b) by linarith only [ea,eb],
    show dist a p^2+dist b p^2-2*(R^2+s^2)=2*(X a+X b) by linarith only [ea,eb]]
  linear_combination 4*h

lemma chord_secant {L M C E a b x y w z u v : ℝ} (ne : x ≠ y)
    (a1 : C*w + L*(x-a)^2 = u) (b1 : E*w + M*(x-b)^2 = v)
    (a2 : C*z + L*(y-a)^2 = u) (b2 : E*z + M*(y-b)^2 = v) :
    E*L*(x+y-2*a) = C*M*(x+y-2*b) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination E*(a1-a2)-C*(b1-b2)

lemma chord_unique {L C a x y u v k : ℝ} (pc : 0 < C)
    (px : 0 ≤ x) (py : 0 ≤ y) (xl : x < u) (yl : y < v)
    (h : C*(x^2-u^2)^2 + L*(x^2+u^2-a)^2 = k)
    (g : C*(y^2-v^2)^2 + L*(y^2+v^2-a)^2 = k)
    (e : x^2+u^2=y^2+v^2) : x=y := by
  rw [e] at h
  have z := mul_left_cancel₀ pc.ne' (add_right_cancel (h.trans g.symm))
  have d := (sq_eq_sq₀ (sub_nonneg.mpr (pow_le_pow_left₀ px xl.le 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ py yl.le 2))).mp
    (show (u^2-x^2)^2=(v^2-y^2)^2 from by linear_combination z)
  exact (sq_eq_sq₀ px py).mp (by linarith only [e,d])

/-- A pair of fixed nonzero chord lengths occurs at most twice among
ordered common-distance records of pins of different positive radii. -/
lemma two_chords (F : Finset ℝ) (f : ℝ → ℝ)
    {L M C E a b u v : ℝ} (pl : 0 < L) (pe : 0 < E) (pc : 0 < C) (ne : a ≠ b)
    (records : ∀ x ∈ F, 0 ≤ x ∧ x < f x ∧
      C*(x^2-(f x)^2)^2+L*(x^2+(f x)^2-a)^2 = u ∧
      E*(x^2-(f x)^2)^2+M*(x^2+(f x)^2-b)^2 = v) :
    F.card ≤ 2 := by
  let g := fun x => x^2+(f x)^2
  have inj (x) (hx : x ∈ F) (y) (hy : y ∈ F) (d : x ≠ y) : g x ≠ g y := by
    obtain ⟨px,l,h,_⟩ := records x hx
    obtain ⟨py,m,k,_⟩ := records y hy
    exact fun e => d (chord_unique pc px py l m h k e)
  have sec (x) (hx : x ∈ F) (y) (hy : y ∈ F) (d : x ≠ y) :
      E*L*(g x+g y-2*a) = C*M*(g x+g y-2*b) := by
    obtain ⟨_,_,h,k⟩ := records x hx
    obtain ⟨_,_,r,s⟩ := records y hy
    exact chord_secant (inj x hx y hy d) h k r s
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp many
  have h := sec x hx y hy xy
  have t : E*L=C*M := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (inj y hy z hz yz))
    linarith only [h,sec x hx z hz xz]
  rw [← t] at h
  exact ne (by linarith only [mul_left_cancel₀ (mul_pos pe pl).ne' h])

lemma circle_order {o p : ℝ²} {X Y : ℝ² → ℝ} {s R n : ℝ}
    (ps : 0 < s) (nn : 0 ≤ n)
    (xy : ∀ a b, s^2*dist a b^2=(X a-X b)^2+(Y a-Y b)^2)
    (circ : ∀ a, (X a)^2+(Y a)^2=s^2*dist a o^2)
    (proj : ∀ a, 2*X a=dist a p^2-dist a o^2-s^2)
    (a b : ℝ²) (ha : dist a o=R) (hb : dist b o=R) (top : dist a b ≤ n)
    (sx : X a < 0 ↔ X b < 0) (sy : Y a < 0 ↔ Y b < 0)
    (lt : dist a p < dist b p) :
    dist a b ≤ (X b + (if X b < 0 then |Y b| else -|Y b|))/s -
      (X a + (if X a < 0 then |Y a| else -|Y a|))/s ∧
    (X b + (if X b < 0 then |Y b| else -|Y b|))/s -
      (X a + (if X a < 0 then |Y a| else -|Y a|))/s ≤ 2*n := by
  have ea := proj a
  have eb := proj b
  have ca := circ a
  have cb := circ b
  rw [ha] at ea ca
  rw [hb] at eb cb
  have le : X a ≤ X b := by
    linarith only [ea,eb,pow_le_pow_left₀ dist_nonneg lt.le 2]
  have up : ((X b-X a)+|Y a-Y b|)^2 ≤ (2*n*s)^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg top 2) (sq_nonneg s)
    rw [xy a b] at h
    have g := sq_nonneg ((X b-X a)-|Y a-Y b|)
    have z := sq_abs (Y a-Y b)
    linarith only [g,h,z,sq_nonneg (n*s)]
  have low : (dist a b*s)^2 ≤ ((X b-X a)+|Y a-Y b|)^2 := by
    rw [mul_pow,mul_comm,xy]
    linarith only [sq_abs (Y a-Y b),mul_nonneg (sub_nonneg.mpr le) (abs_nonneg (Y a-Y b))]
  have po := add_nonneg (sub_nonneg.mpr le) (abs_nonneg (Y a-Y b))
  have l := (sq_le_sq₀ (mul_nonneg dist_nonneg ps.le) po).mp low
  have h := (sq_le_sq₀ po (by positivity)).mp up
  rw [div_sub_div_same,le_div_iff₀ ps,div_le_iff₀ ps]
  have yi : abs (|Y a|-|Y b|) = |Y a-Y b| := by
    by_cases z : Y a < 0
    · rw [abs_of_neg z,abs_of_neg (sy.mp z),show -Y a - -Y b= -(Y a-Y b) by ring,abs_neg]
    rw [abs_of_nonneg (le_of_not_gt z),abs_of_nonneg (le_of_not_gt (mt sy.mpr z))]
  by_cases t : X a < 0
  · rw [if_pos t,if_pos (sx.mp t)]
    have g : |Y a| ≤ |Y b| := by
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
      linarith only [ca,cb,mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ -(X a+X b) by linarith [sx.mp t])]
    rw [abs_of_nonpos (sub_nonpos.mpr g)] at yi
    constructor <;> linarith only [yi,l,h]
  rw [if_neg t,if_neg (mt sx.mpr t)]
  have g : |Y b| ≤ |Y a| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    linarith only [ca,cb,pow_le_pow_left₀ (le_of_not_gt t) le 2]
  rw [abs_of_nonneg (sub_nonneg.mpr g)] at yi
  constructor <;> linarith only [yi,l,h]

lemma arc_count (F B : Finset ℝ) (a b : ℝ → ℝ²) (g : ℝ → ℝ)
    {o p q : ℝ²} {R n T : ℝ} (hn : 0 ≤ n) (pt : 0 < T) (rt : T < 2*R)
    (ne : dist o p ≠ dist o q) (ps : 0 < dist o p) (pq : 0 < dist o q)
    (short : ∀ z ∈ B, 0 < z ∧ z ≤ T)
    (rec : ∀ x ∈ F, dist (a x) o=R ∧ dist (b x) o=R ∧ dist (a x) p=x ∧ dist (b x) q=x)
    (inc : ∀ x ∈ F, ∀ y ∈ F, x < y → 0 ≤ g y-g x ∧ g y-g x ≤ 4*n ∧
      (g y-g x ≤ T → dist (a x) (a y) ∈ B ∧ dist (b x) (b y) ∈ B)) :
    T*F.card ≤ 4*n+T*(1+2*(B.card : ℝ)^2) := by
  classical
  let close := fun x => ∃ y ∈ F, x < y ∧ g y-g x ≤ T
  let D := F.filter close
  let G := F.filter (fun x => ¬close x)
  have sum : (D.card : ℝ)+G.card = F.card := by
    exact_mod_cast (show D.card+G.card=F.card from card_filter_add_card_filter_not close)
  have near (x) (hx : x ∈ D) : ∃ y ∈ F, x < y ∧
      (dist (a x) (a y),dist (b x) (b y)) ∈ B ×ˢ B := by
    obtain ⟨hx',y,hy,lt,h⟩ := mem_filter.mp hx
    exact ⟨y,hy,lt,mem_product.mpr ((inc x hx' y hy lt).2.2 h)⟩
  choose! f hf lt ok using near
  let code := fun x => (dist (a x) (a (f x)),dist (b x) (b (f x)))
  have dc : (D.card : ℝ) ≤ (B ×ˢ B).card*(2:ℝ) := by
    refine count_bins D _ code ok ?_
    rintro ⟨d,e⟩ hi
    obtain ⟨pd,dt⟩ := short d (mem_product.mp hi).1
    obtain ⟨pe,et⟩ := short e (mem_product.mp hi).2
    have right (u : ℝ) (pu : 0 < u) (ut : u ≤ T) : 0 < 4*R^2-u^2 := by
      have h := (sq_lt_sq₀ pu.le (pu.le.trans (ut.trans rt.le))).mpr (ut.trans_lt rt)
      linarith only [h]
    have diff : 2*(R^2+dist o p^2) ≠ 2*(R^2+dist o q^2) := by
      intro h
      exact ne ((sq_eq_sq₀ ps.le pq.le).mp (by linarith only [h]))
    norm_cast
    refine two_chords _ f (sq_pos_of_pos pd) (right _ pe et) (right _ pd dt) diff
      (M:=e^2) (u:=4*dist o p^2*d^2*(4*R^2-d^2))
      (v:=4*dist o q^2*e^2*(4*R^2-e^2)) ?_
    intro x hx
    obtain ⟨hd,he⟩ := mem_filter.mp hx
    obtain ⟨ex,ey⟩ := Prod.mk.inj he
    obtain ⟨ra,rb,xa,xb⟩ := rec x (mem_filter.mp hd).1
    obtain ⟨sa,sb,ya,yb⟩ := rec (f x) (hf x hd)
    have one := chord_record ps rfl ra sa
    have two := chord_record pq rfl rb sb
    rw [ex,xa,ya] at one
    rw [ey,xb,yb] at two
    exact ⟨xa ▸ dist_nonneg,lt x hd,one,two⟩
  have step (x) (hx : x ∈ G) (y) (hy : y ∈ G) (l : x < y) :
      T ≤ g y-g x ∧ g y-g x ≤ 4*n :=
    ⟨le_of_not_gt (fun h => (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,l,h.le⟩),
      (inc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 l).2.1⟩
  have gc := pack G g pt (show 0 ≤ 4*n by positivity) (by
    intro x hx y hy h
    rcases h.lt_or_gt with l|l
    · exact le_abs.mpr (Or.inr (by linarith only [(step x hx y hy l).1]))
    exact le_abs.mpr (Or.inl (step y hy x hx l).1)) (by
    intro x hx y hy
    rcases lt_trichotomy x y with l|l|l
    · obtain ⟨r,s⟩ := step x hx y hy l
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [l,sub_self,abs_zero]; positivity
    obtain ⟨r,s⟩ := step y hy x hx l
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [card_product,Nat.cast_mul] at dc
  rw [← sum]
  linarith only [gc,mul_le_mul_of_nonneg_left dc pt.le]

/-- Two pins at different positive radii have few common distances to
a single circle. The estimate is independent of how close the radii are. -/
theorem circle_overlap {S : Finset ℝ²} (sep : DistancesSeparated S)
    {o p q : ℝ²} {R n T : ℝ} (hn : 0 ≤ n) (pt : 1 ≤ T) (rt : T < 2*R)
    (circle : ∀ x ∈ S, dist x o=R) (top : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ n)
    (ne : dist o p ≠ dist o q) (ps : 0 < dist o p) (pq : 0 < dist o q) :
    T*((S.image (dist p) ∩ S.image (dist q)).card : ℝ) ≤ 16*(4*n+T*(1+2*T^2)) := by
  classical
  let B := ((finite_spectrum S).toFinset).filter (· ≤ T)
  have tp : 0 < T := by linarith
  have inside (z) (hz : z ∈ B) : 1 ≤ z ∧ z ≤ T := by
    obtain ⟨h,l⟩ := mem_filter.mp hz
    rw [Set.Finite.mem_toFinset] at h
    obtain ⟨a,ha,b,hb,d,rfl⟩ := h
    exact ⟨positive_gap sep ha hb d,l⟩
  have bn : (B.card : ℝ) ≤ T := by
    have h := interval B id zero_lt_one (by
      intro x hx y hy d
      have h := (mem_filter.mp hx).1
      have k := (mem_filter.mp hy).1
      rw [Set.Finite.mem_toFinset] at h k
      obtain ⟨a,ha,b,hb,_,rfl⟩ := h
      obtain ⟨z,hz,w,hw,_,rfl⟩ := k
      exact sep a b z w ha hb hz hw d) 1 T (by linarith) inside
    linarith only [h]
  have mem (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : x ≠ y) (l : dist x y ≤ T) :
      dist x y ∈ B := by
    refine mem_filter.mpr ⟨?_,l⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,d,rfl⟩
  obtain ⟨X,Y,xy,c1,l1⟩ := chart o p rfl
  obtain ⟨U,V,uv,c2,l2⟩ := chart o q rfl
  let F := S.image (dist p) ∩ S.image (dist q)
  have source (x) (hx : x ∈ F) : ∃ a ∈ S, ∃ b ∈ S, dist a p=x ∧ dist b q=x := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_inter.mp hx).2
    exact ⟨a,ha,b,hb,by rw [dist_comm,ea],by rw [dist_comm,eb]⟩
  choose! a ha b hb d using source
  let tag := fun x => (decide (X (a x)<0),decide (Y (a x)<0),
    decide (U (b x)<0),decide (V (b x)<0))
  obtain ⟨G,sub,num,i,_,same⟩ := bucket F univ univ_nonempty tag (fun x _ => mem_univ _)
  have count : (F.card : ℝ) ≤ 16*G.card := by
    norm_num at num
    exact_mod_cast num
  let u := fun x => (X (a x)+(if X (a x)<0 then |Y (a x)| else -|Y (a x)|))/dist o p
  let v := fun x => (U (b x)+(if U (b x)<0 then |V (b x)| else -|V (b x)|))/dist o q
  have main := arc_count G B a b (fun x => u x+v x) hn tp rt ne ps pq
    (fun z hz => ⟨zero_lt_one.trans_le (inside z hz).1,(inside z hz).2⟩)
    (fun x hx => ⟨circle _ (ha x (sub hx)),circle _ (hb x (sub hx)),d x (sub hx)⟩) (by
      intro x hx y hy lt
      have h := (same x hx).trans (same y hy).symm
      unfold tag at h
      simp only [Prod.mk.injEq,decide_eq_decide] at h
      have ax := ha x (sub hx)
      have ay := ha y (sub hy)
      have bx := hb x (sub hx)
      have by' := hb y (sub hy)
      have e : dist (a x) p < dist (a y) p := by rw [(d x (sub hx)).1,(d y (sub hy)).1]; exact lt
      have f : dist (b x) q < dist (b y) q := by rw [(d x (sub hx)).2,(d y (sub hy)).2]; exact lt
      have r : dist (a x) (a y) ≤ u y-u x ∧ u y-u x ≤ 2*n :=
        circle_order ps hn xy c1 l1 _ _ (circle _ ax) (circle _ ay) (top _ ax _ ay) h.1 h.2.1 e
      have t : dist (b x) (b y) ≤ v y-v x ∧ v y-v x ≤ 2*n :=
        circle_order pq hn uv c2 l2 _ _ (circle _ bx) (circle _ by') (top _ bx _ by') h.2.2.1 h.2.2.2 f
      have ra := dist_nonneg.trans r.1
      have rb := dist_nonneg.trans t.1
      refine ⟨by linarith only [ra,rb],by linarith only [r.2,t.2],?_⟩
      intro step
      exact ⟨mem _ ax _ ay (fun j => e.ne (by rw [j])) (by linarith only [step,r.1,rb]),
        mem _ bx _ by' (fun j => f.ne (by rw [j])) (by linarith only [step,t.1,ra])⟩)
  change T*(F.card : ℝ) ≤ _
  linarith only [main,mul_le_mul_of_nonneg_left count tp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) bn 2) tp.le]

lemma circle_list {S : Finset ℝ²} {o p : ℝ²} {R : ℝ}
    (circ : ∀ x ∈ S, dist x o=R) (pos : 0 < dist o p) :
    S.card ≤ 2*(S.image (dist p)).card := by
  classical
  obtain ⟨X,Y,xy,c,l⟩ := chart o p rfl
  let f := fun x => (decide (Y x < 0),dist p x)
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    unfold f at e
    simp only [Prod.mk.injEq,decide_eq_decide] at e
    have a := l x
    have b := l y
    rw [dist_comm x p,e.2,dist_comm p y,circ _ hx] at a
    rw [circ _ hy] at b
    have ex : X x=X y := by linarith only [a,b]
    have d := c x
    have g := c y
    rw [circ _ hx,ex] at d
    rw [circ _ hy] at g
    have ey := abs_inj (show Y x^2=Y y^2 by linarith only [d,g]) e.1
    have z := xy x y
    rw [ex,ey,sub_self,sub_self] at z
    by_contra ne
    have h := dist_pos.mpr ne
    exact (show 0 < dist o p^2*dist x y^2 by positivity).ne' (by simpa using z)
  have h := card_le_card_of_injOn (s:=S) (t:=(univ : Finset Bool) ×ˢ S.image (dist p))
    f (fun x hx => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩) inj
  simpa using h

/-- A farthest point from any one fixed anchor sees all anchors at
distinct distances when the occupied diameter is smaller than the radius. -/
lemma arc_endpoint {S : Finset ℝ²} (ne : S.Nonempty) {o : ℝ²} {R n : ℝ}
    (big : n < R) (circ : ∀ a ∈ S, dist a o=R)
    (top : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ n) :
    ∃ x ∈ S, (S.image (dist x)).card=S.card := by
  classical
  obtain ⟨y,hy⟩ := ne
  obtain ⟨x,hx,far⟩ := S.exists_max_image (dist y) ⟨y,hy⟩
  have rx := circ _ hx
  obtain ⟨X,Y,m,c,l⟩ := chart o x ((dist_comm _ _).trans rx)
  have pr := dist_nonneg.trans_lt ((top y hy x hx).trans_lt big)
  have cy := l y
  have cx := l x
  rw [circ _ hy] at cy
  rw [dist_self,rx] at cx
  have nx : X x= -R^2 := by linarith only [cx]
  have ny : X y < 0 := by
    linarith only [cy,(sq_lt_sq₀ dist_nonneg pr.le).mpr ((top y hy x hx).trans_lt big),sq_pos_of_pos pr]
  have zx : Y x=0 := by
    have h := c x
    rw [nx,rx] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  refine ⟨x,hx,card_image_of_injOn ?_⟩
  intro a ha b hb e
  change dist x a=dist x b at e
  rw [dist_comm,dist_comm x b] at e
  have ca := c a
  have cb := c b
  have ea := l a
  have eb := l b
  rw [circ _ ha] at ca ea
  rw [circ _ hb] at cb eb
  have ex : X a=X b := by rw [e] at ea; linarith only [ea,eb]
  rw [← ex] at cb
  have ey : Y a^2=Y b^2 := by linarith only [ca,cb]
  by_contra ab
  have pos := dist_pos.mpr ab
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ey with d|d
  · have g := m a b
    rw [ex,d,sub_self,sub_self] at g
    exact (show 0 < R^2*dist a b^2 by positivity).ne' (by simpa using g)
  have p : 0 < dist a x := dist_pos.mpr (by
    intro j
    have k : b=x := dist_eq_zero.mp (by rw [← e,j,dist_self])
    exact ab (j.trans k.symm))
  have up (z) (hz : z ∈ S) :
      (X y-X z)^2+(Y y-Y z)^2 ≤ (X y+R^2)^2+(Y y)^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (far z hz) 2) (sq_nonneg R)
    rwa [m,m,nx,zx,sub_neg_eq_add,sub_zero] at h
  have f := up b hb
  rw [←ex,←neg_eq_iff_eq_neg.mpr d] at f
  have h : 0 < X a+R^2 := by linarith only [ea,sq_pos_of_pos p]
  linarith only [mul_neg_of_neg_of_pos ny h,ca,f,up a ha]



namespace E100Group
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Real Classical NNRat
open Metric Finset Erdos100

/-- Repeated Dyson transforms preserve the total cardinality and terminate
when every difference of elements of the second set preserves the first. -/
lemma dyson_terminal {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ S T : Finset G, S.Nonempty ∧ T.Nonempty ∧ S+T ⊆ A+B ∧
      S.card+T.card=A.card+B.card ∧
      ∀ x ∈ S, ∀ b ∈ T, ∀ c ∈ T, x+(c-b) ∈ S := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases h : ∀ x ∈ A, ∀ b ∈ B, ∀ c ∈ B, x+(c-b) ∈ A
    · exact ⟨A,B,ha,hb,Subset.rfl,rfl,h⟩
    push Not at h
    obtain ⟨x,hx,b,hb',c,hc,miss⟩ := h
    let e := x-b
    let U := addDysonETransform e (A,B)
    have left : U.1.Nonempty := ⟨x,mem_union_left _ hx⟩
    have right : U.2.Nonempty := by
      refine ⟨b,mem_inter.mpr ⟨hb',mem_vadd_finset.mpr ⟨x,hx,?_⟩⟩⟩
      change -(x-b)+x=b
      abel
    have dec : U.2 ⊂ B := by
      refine ⟨inter_subset_left,fun bad => miss ?_⟩
      obtain ⟨y,hy,eq⟩ := mem_vadd_finset.mp (mem_inter.mp (bad hc)).2
      change -(x-b)+y=c at eq
      rwa [←eq,show x+(-(x-b)+y-b)=y by abel]
    obtain ⟨S,T,hs,ht,sub,count,closed⟩ := ih U.2 dec U.1 left right
    exact ⟨S,T,hs,ht,sub.trans (addDysonETransform.subset e (A,B)),
      count.trans (addDysonETransform.card e (A,B)),closed⟩

/-- A coset in the sumset accounts for the deficit in its cardinality. -/
lemma dyson_coset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ H : Finset G, (0:G) ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x+y ∈ H) ∧
      (∀ x ∈ H, -x ∈ H) ∧ A.card+B.card ≤ (A+B).card+H.card ∧
      ∃ a : G, ∀ x ∈ H, a+x ∈ A+B := by
  classical
  obtain ⟨S,T,⟨x,hx⟩,⟨b,hb'⟩,st,cnt,step⟩ := dyson_terminal A B ha hb
  let P := fun z : G => ∀ y ∈ S, y+z ∈ S ∧ y-z ∈ S
  let H := (S-S).filter P
  have mem (z : G) : z ∈ H ↔ P z := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact Finset.mem_sub.mpr ⟨x+z,(h x hx).1,x,hx,by abel⟩
  refine ⟨H,(mem 0).mpr (by simp [P]),?_,?_,?_,x+b,?_⟩
  · intro u hu v hv
    apply (mem _).mpr
    intro y hy
    have h := (mem _).mp hu y hy
    rw [←add_assoc,←sub_sub]
    exact ⟨((mem _).mp hv _ h.1).1,((mem _).mp hv _ h.2).2⟩
  · intro u hu
    apply (mem _).mpr
    intro y hy
    rw [←sub_eq_add_neg,sub_neg_eq_add]
    exact ((mem _).mp hu _ hy).symm
  · have one : S.card ≤ (A+B).card := by
      apply card_le_card_of_injOn (fun p => p+b)
      · exact fun p hp => st (add_mem_add hp hb')
      exact fun _ _ _ _ eq => add_right_cancel eq
    have two : T.card ≤ H.card := by
      apply card_le_card_of_injOn (fun p => p-b)
      · intro p hp
        apply (mem _).mpr
        intro y hy
        rw [show y-(p-b)=y+(b-p) by abel]
        exact ⟨step y hy b hb' p hp,step y hy p hp b hb'⟩
      exact fun _ _ _ _ eq => sub_left_inj.mp eq
    exact cnt ▸ Nat.add_le_add one two
  intro z hz
  rw [add_right_comm]
  exact st (add_mem_add (((mem _).mp hz x hx).1) hb')

/-- Unequal offsets just past the antipode would give distinct chords
whose gap is smaller than one. -/
lemma antipode_gap {x y a b R n ε : ℝ} (pr : 0 < R) (hn : 1 ≤ n)
    (thin : 2*ε ≤ 1) (small : 4*n*ε^2 < 1)
    (hx : 0 ≤ x) (lt : x < y) (hy : y ≤ 2*ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (top : b ≤ n)
    (ac : a^2=2*R^2*(1+Real.cos x)) (bc : b^2=2*R^2*(1+Real.cos y))
    (sep : a ≠ b → 1 ≤ |a-b|) : False := by
  have ny := hx.trans lt.le
  have yl := hy.trans thin
  have cos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi hx
    (yl.trans (by linarith only [Real.pi_gt_three])) lt
  have ab : b < a := by
    rw [←sq_lt_sq₀ hb ha,ac,bc]
    exact mul_lt_mul_of_pos_left (by linarith only [cos_lt]) (by positivity)
  have diff := sep ab.ne'
  rw [abs_of_pos (sub_pos.mpr ab)] at diff
  have pc : 0 ≤ Real.cos y := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=y),pow_le_pow_left₀ ny yl 2]
  have rb : R ≤ b := by
    rw [←sq_le_sq₀ pr.le hb,bc]
    linarith only [mul_nonneg (sq_nonneg R) pc,sq_nonneg R]
  have ty : R*y^2 < 1 := by
    calc
      _ ≤ n*(2*ε)^2 := mul_le_mul (rb.trans top) (pow_le_pow_left₀ ny hy 2)
        (sq_nonneg y) (zero_le_one.trans hn)
      _ = 4*n*ε^2 := by ring
      _ < 1 := small
  have upper : a^2-b^2 < R := by
    linarith only [ac,bc,mul_lt_mul_of_pos_left ty pr,
      mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=y)) (sq_nonneg R),
      mul_le_mul_of_nonneg_left (Real.cos_le_one x) (sq_nonneg R)]
  linarith only [upper,rb,ha,mul_le_mul_of_nonneg_right diff (add_nonneg ha hb)]

lemma angle_walk {a : Real.Angle} {δ : ℝ} (pd : 0 < δ) :
    ∃ k : ℕ, ∃ x : ℝ, 0 ≤ x ∧ x ≤ δ ∧
      a+k • (δ : Real.Angle)=((π+x : ℝ) : Real.Angle) ∧
      a+(k+1) • (δ : Real.Angle)=((π+(x+δ) : ℝ) : Real.Angle) := by
  let k := ⌊(π-a.toReal)/δ⌋₊+1
  let x := a.toReal+k*δ-π
  have h : 0 ≤ π-a.toReal := sub_nonneg.mpr a.toReal_le_pi
  have hi := (le_div_iff₀ pd).mp (Nat.floor_le (div_nonneg h pd.le))
  have lo := (div_lt_iff₀ pd).mp (Nat.lt_floor_add_one ((π-a.toReal)/δ))
  have eq : a+k • (δ : Real.Angle)=((π+x : ℝ) : Real.Angle) := by
    rw [show π+x=a.toReal+k*δ by unfold x; ring,Real.Angle.coe_add,Real.Angle.coe_toReal,
      ←nsmul_eq_mul,Real.Angle.coe_nsmul]
  refine ⟨k,x,?_,?_,eq,?_⟩
  · unfold x k
    push_cast
    linarith only [lo]
  · unfold x k
    push_cast
    linarith only [hi]
  rw [succ_nsmul,←add_assoc,eq,←add_assoc,Real.Angle.coe_add (π+x) δ]

/-- Every coset inside a separated chord spectrum has order at most
33 times the square root of its distance bound. -/
lemma angle_order {F H : Finset Real.Angle} {d : Real.Angle → ℝ}
    {R n : ℝ} (pr : 0 < R) (hn : 1 ≤ n)
    (value : ∀ z ∈ F, 0 ≤ d z ∧ d z ≤ n ∧ d z^2=2*R^2*(1-z.cos))
    (sep : ∀ z ∈ F, ∀ w ∈ F, d z ≠ d w → 1 ≤ |d z-d w|)
    (zero : (0:Real.Angle) ∈ H) (plus : ∀ x ∈ H, ∀ y ∈ H, x+y ∈ H)
    (inv : ∀ x ∈ H, -x ∈ H) {a : Real.Angle} (sub : ∀ x ∈ H, a+x ∈ F) :
    (H.card : ℝ) ≤ 33*Real.sqrt n := by
  have pn := zero_lt_one.trans_le hn
  let t := Real.sqrt n
  have pt : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt hn
  have tp := zero_lt_one.trans_le pt
  let ε := 1/(4*t)
  have ep : 0 < ε := by unfold ε; positivity
  have thin : 2*ε ≤ 1 := by
    unfold ε
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [pt]
  have tiny : 4*n*ε^2 < 1 := by
    unfold ε
    rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    have h : t^2=n := Real.sq_sqrt pn.le
    linarith only [h,pn]
  have bound (δ : ℝ) (mem : (δ : Real.Angle) ∈ H) (pd : 0 < δ) : ε ≤ δ := by
    by_contra! lt
    have walk (m : ℕ) : m • (δ : Real.Angle) ∈ H := by
      induction m with
      | zero => simpa using zero
      | succ m ih => rw [succ_nsmul]; exact plus _ ih _ mem
    obtain ⟨k,x,hx,lx,e,f⟩ := angle_walk (a:=a) pd
    have one := sub _ (walk k)
    have two := sub _ (walk (k+1))
    rw [e] at one
    rw [f] at two
    obtain ⟨ha,_,ac⟩ := value _ one
    obtain ⟨hb,top,bc⟩ := value _ two
    have trig (y : ℝ) : 1-Real.Angle.cos ((π+y : ℝ) : Real.Angle) = 1+Real.cos y := by
      rw [Real.Angle.cos_coe,add_comm π,Real.cos_add_pi,sub_neg_eq_add]
    rw [trig] at ac bc
    exact antipode_gap pr hn thin tiny hx (lt_add_of_pos_right _ pd)
      (by linarith only [lt,lx]) ha hb top ac bc (sep _ one _ two)
  have spacing (x) (hx : x ∈ H) (y) (hy : y ∈ H) (ne : x ≠ y) :
      ε ≤ |x.toReal-y.toReal| := by
    have nu : x.toReal ≠ y.toReal := fun h => ne (Real.Angle.toReal_injective h)
    rcases lt_or_gt_of_ne nu with lt|gt
    · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr lt)]
      apply bound _ _ (sub_pos.mpr lt)
      rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal,sub_eq_add_neg]
      exact plus _ hy _ (inv _ hx)
    rw [abs_of_pos (sub_pos.mpr gt)]
    apply bound _ _ (sub_pos.mpr gt)
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal,sub_eq_add_neg]
    exact plus _ hx _ (inv _ hy)
  have c := interval H Real.Angle.toReal ep spacing (-π) π
    (by linarith only [Real.pi_pos,ep]) (fun x _ => ⟨x.neg_pi_lt_toReal.le,x.toReal_le_pi⟩)
  apply le_of_mul_le_mul_left _ ep
  change _ ≤ ε*(33*t)
  rw [show ε*(33*t)=33/4 by unfold ε; field_simp]
  linarith only [c,Real.pi_lt_four,show ε ≤ 1/4 by
    unfold ε; rw [div_le_iff₀ (by positivity)]; linarith only [pt]]

/-- Distances indexed by signed angular differences have fibers of size
at most two. Dyson's deficit is at most the order of a coset. -/
lemma angle_count (A : Finset Real.Angle) {d : Real.Angle → ℝ} {R n : ℝ}
    (pr : 0 < R) (hn : 1 ≤ n)
    (value : ∀ z ∈ A-A, 0 ≤ d z ∧ d z ≤ n ∧ d z^2=2*R^2*(1-z.cos))
    (sep : ∀ z ∈ A-A, ∀ w ∈ A-A, d z ≠ d w → 1 ≤ |d z-d w|) :
    2*(A.card : ℝ) ≤ 2*((A-A).image d).card + 33*Real.sqrt n := by
  classical
  rcases A.eq_empty_or_nonempty with empty|non
  · rw [empty,card_empty,Nat.cast_zero,mul_zero]; positivity
  obtain ⟨H,z,p,i,c,a,sub⟩ := dyson_coset A (-A) non (by simpa using non)
  rw [card_neg,←sub_eq_add_neg] at c
  rw [←sub_eq_add_neg] at sub
  have h := angle_order pr hn value sep z p i sub
  have k : (A-A).card ≤ 2*((A-A).image d).card := by
    apply card_le_mul_card_image
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine le_trans ?_ (card_le_two (a:=x) (b:= -x))
    apply card_le_card
    intro w hw
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    have he := (value _ mem).2.2
    rw [eq,(value _ hx).2.2] at he
    have hc := mul_left_cancel₀ (by positivity : (2:ℝ)*R^2 ≠ 0) he
    rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp (sub_right_inj.mp hc.symm) with g|g <;>
      simp [g]
  have cc : (A.card : ℝ)+A.card ≤ 2*((A-A).image d).card + (H.card : ℝ) := by
    exact_mod_cast c.trans (Nat.add_le_add_right k _)
  linarith only [cc,h]

lemma polar_point (o p : ℝ²) :
    ∃ z : Real.Angle, p 0-o 0=dist p o*z.cos ∧ p 1-o 1=dist p o*z.sin := by
  by_cases eq : p=o
  · subst p
    exact ⟨0,by simp⟩
  let w := Complex.mk (p 0-o 0) (p 1-o 1)
  have nr : ‖w‖=dist p o := by
    rw [←sq_eq_sq₀ (norm_nonneg _) dist_nonneg,Complex.sq_norm,Complex.normSq_apply,sqdist]
    dsimp only [w]
    ring
  have np : 0 < ‖w‖ := nr.symm ▸ dist_pos.mpr eq
  have nz := norm_pos_iff.mp np
  refine ⟨(w.arg : Real.Angle),?_,?_⟩
  · rw [Real.Angle.cos_coe,Complex.cos_arg nz,←nr,mul_div_cancel₀ _ np.ne']
  rw [Real.Angle.sin_coe,Complex.sin_arg,←nr,mul_div_cancel₀ _ np.ne']

lemma polar_coordinates (o : ℝ²) :
    ∃ θ : ℝ² → Real.Angle, ∀ p q,
      dist p q^2=(dist p o)^2+(dist q o)^2-2*dist p o*dist q o*(θ p-θ q).cos := by
  choose θ point using polar_point o
  refine ⟨θ,?_⟩
  intro p q
  have cross : (p 0-o 0)*(q 0-o 0)+(p 1-o 1)*(q 1-o 1)=
      dist p o*dist q o*(θ p-θ q).cos := by
    rw [(point p).1,(point p).2,(point q).1,(point q).2,sub_eq_add_neg (θ p) (θ q),
      Real.Angle.cos_add,Real.Angle.cos_neg,Real.Angle.sin_neg]
    ring
  linear_combination sqdist p q - sqdist p o - sqdist q o - 2*cross

lemma circle_model (o : ℝ²) {R : ℝ} (pr : 0 < R) :
    ∃ w : Real.Angle → ℝ², (∀ z, dist o (w z)=R) ∧
      (∀ x : ℝ², dist x o=R → ∃ z, w z=x) ∧
      ∀ z u, dist (w z) (w u)^2=2*R^2*(1-(z-u).cos) := by
  let w := fun z : Real.Angle => (!₂[o 0+R*z.cos,o 1+R*z.sin] : ℝ²)
  refine ⟨w,?_,?_,?_⟩
  · intro z
    rw [←sq_eq_sq₀ dist_nonneg pr.le,sqdist]
    change (o 0-(o 0+R*z.cos))^2+(o 1-(o 1+R*z.sin))^2=R^2
    linear_combination R^2*z.cos_sq_add_sin_sq
  · intro x eq
    obtain ⟨z,hx,hy⟩ := polar_point o x
    rw [eq] at hx hy
    refine ⟨z,PiLp.ext fun i => ?_⟩
    fin_cases i
    · change o 0+R*z.cos=x 0
      linarith only [hx]
    change o 1+R*z.sin=x 1
    linarith only [hy]
  intro z u
  rw [sqdist,sub_eq_add_neg z u,Real.Angle.cos_add,Real.Angle.sin_neg,Real.Angle.cos_neg]
  change ((o 0+R*z.cos)-(o 0+R*u.cos))^2+((o 1+R*z.sin)-(o 1+R*u.sin))^2=_
  linear_combination R^2*z.cos_sq_add_sin_sq+R^2*u.cos_sq_add_sin_sq

lemma circle_code (S : Finset ℝ²) {o : ℝ²} {R : ℝ} (pr : 0 < R)
    (circ : ∀ x ∈ S, dist x o=R) :
    ∃ A : Finset Real.Angle, ∃ w : Real.Angle → ℝ², ∃ d : Real.Angle → ℝ,
      A.card=S.card ∧ A.image w=S ∧ (∀ z, dist o (w z)=R) ∧
      (∀ z u, dist (w z) (w u)=d (z-u)) ∧
      (∀ z, d z^2=2*R^2*(1-z.cos)) := by
  classical
  obtain ⟨w,radius,onto,law⟩ := circle_model o pr
  have lift (x) (hx : x ∈ S) : ∃ z, w z=x := onto x (circ x hx)
  choose! f hf using lift
  let d := fun z => dist (w z) (w 0)
  have eq (z) : d z^2=2*R^2*(1-z.cos) := by simpa [d] using law z 0
  refine ⟨S.image f,w,d,?_,?_,radius,?_,eq⟩
  · apply card_image_of_injOn
    intro x hx y hy h
    rw [←hf x hx,←hf y hy,h]
  · rw [image_image]
    exact (image_congr (g:=id) hf).trans image_id
  intro z u
  rw [←sq_eq_sq₀ dist_nonneg (dist_nonneg : 0 ≤ d (z-u)),law,eq]

lemma sumdiff_three {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (ne : A.Nonempty) :
    (A+A-A).card*A.card^2 ≤ (A-A).card^3 := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ne A 2 1
  rw [two_nsmul,one_nsmul,show 2+1=(3:ℕ) by decide,div_pow,div_mul_eq_mul_div] at h
  have p : (0:ℚ≥0) < A.card := by exact_mod_cast card_pos.mpr ne
  have a : (A+A-A).card*A.card^3 ≤ (A-A).card^3*A.card := by
    exact_mod_cast (le_div_iff₀ (pow_pos p 3)).mp h
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  rw [mul_assoc,←pow_succ]
  exact a

lemma circle_table {P S : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o : ℝ²} {R : ℝ} (pr : 0 < R) (circ : ∀ x ∈ S, dist x o=R) :
    ∃ A : Finset Real.Angle, ∃ w : Real.Angle → ℝ², ∃ d : Real.Angle → ℝ,
      A.card=S.card ∧ A.image w=S ∧ (∀ z, dist o (w z)=R) ∧
      (∀ z u, dist (w z) (w u)=d (z-u)) ∧
      (∀ z ∈ A-A, ∃ x ∈ S, ∃ y ∈ S, dist x y=d z) ∧
      (A-A).card ≤ 2*P.card ∧
      2*(S.card : ℝ) ≤ 2*((A-A).image d).card + 33*Real.sqrt P.card := by
  classical
  obtain ⟨A,w,d,count,im,radius,pair,law⟩ := circle_code S pr circ
  have wp (x) (hx : x ∈ A) : w x ∈ S := im ▸ mem_image_of_mem w hx
  have pick (z) (hz : z ∈ A-A) : ∃ x ∈ S, ∃ y ∈ S, dist x y=d z := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hz
    exact ⟨w x,wp _ hx,w y,wp _ hy,pair _ _⟩
  refine ⟨A,w,d,count,im,radius,pair,pick,?_,?_⟩
  · obtain ⟨F,fc,all,_⟩ := distance_records sep bad
    have k : (A-A).card ≤ 2*((A-A).image d).card := by
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine le_trans ?_ (card_le_two (a:=x) (b:= -x))
      apply card_le_card
      intro z hz
      have eq : d z=d x := (mem_filter.mp hz).2
      have he := law z
      rw [eq,law] at he
      have hc := mul_left_cancel₀ (by positivity : (2:ℝ)*R^2 ≠ 0) he
      rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp (sub_right_inj.mp hc.symm) with g|g <;>
        simp [g]
    refine k.trans (Nat.mul_le_mul_left 2 ((card_le_card ?_).trans fc))
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx,u,hu,eq⟩ := pick z hz
    exact eq ▸ all x (sub hx) u (sub hu)
  rw [←count]
  have pn : 1 ≤ (P.card : ℝ) := by
    linarith only [bad,show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  apply angle_count A pr pn
  · intro z hz
    obtain ⟨x,hx,y,hy,eq⟩ := pick z hz
    refine ⟨?_,?_,law z⟩
    · rw [←eq]; exact dist_nonneg
    rw [←eq]
    exact (dist_le_diam_of_mem P.finite_toSet.isBounded (sub hx) (sub hy)).trans
      (by linarith only [bad])
  intro z hz b hb
  obtain ⟨x,hx,y,hy,eq⟩ := pick z hz
  obtain ⟨u,hu,v,hv,eq'⟩ := pick b hb
  rw [←eq,←eq']
  exact sep x y u v (sub hx) (sub hy) (sub hu) (sub hv)

/-- A circle contributes at least its population less a square-root
error to the number of distinct positive distances. -/
theorem internal_chords {P S : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o : ℝ²} {R : ℝ} (pr : 0 < R) (circ : ∀ x ∈ S, dist x o=R)
    {F : Finset ℝ} (mem : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ∈ F) :
    (S.card : ℝ) ≤ (F.card : ℝ)+18*Real.sqrt P.card := by
  classical
  obtain ⟨A,_,d,_,_,_,_,pick,_,cnt⟩ := circle_table sep sub bad pr circ
  have sm : (A-A).image d ⊆ insert 0 F := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,y,hy,eq⟩ := pick z hz
    rw [←eq]
    by_cases e : x=y
    · rw [e,dist_self]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem x hx y hy e)
  have k : (((A-A).image d).card : ℝ) ≤ (F.card : ℝ)+1 := by
    exact_mod_cast (card_le_card sm).trans (card_insert_le _ _)
  have pn : 1 ≤ (P.card : ℝ) := by
    linarith only [bad,show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  have ph : 1 ≤ Real.sqrt P.card := by simpa using Real.sqrt_le_sqrt pn
  linarith only [cnt,k,ph]

/-- A single pin on the supporting circle realizes many of any prescribed
internal distances. The pin need not be one of the original points. -/
theorem circle_translate {P S : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o : ℝ²} {R : ℝ} (pr : 0 < R) (circ : ∀ x ∈ S, dist x o=R)
    {F : Finset ℝ} (non : F.Nonempty)
    (pick : ∀ d ∈ F, ∃ x ∈ S, ∃ y ∈ S, dist x y=d) :
    ∃ p : ℝ², dist o p=R ∧ S.card^3*F.card ≤ (2*P.card)^3*(F ∩ S.image (dist p)).card := by
  classical
  obtain ⟨A,w,d,count,im,radius,pair,_,small,_⟩ := circle_table sep sub bad pr circ
  have get (u) (hu : u ∈ F) : ∃ z ∈ A-A, d z=u := by
    obtain ⟨x,hx,y,hy,rfl⟩ := pick u hu
    rw [←im] at hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ⟨a-b,sub_mem_sub ha hb,(pair a b).symm⟩
  choose! f hf eq using get
  obtain ⟨u,hu⟩ := non
  obtain ⟨x,hx,_⟩ := pick u hu
  rw [←im] at hx
  obtain ⟨a,ha,_⟩ := mem_image.mp hx
  have an : A.Nonempty := ⟨a,ha⟩
  let B := A+A-A
  have bn : B.Nonempty := ⟨a+a-a,sub_mem_sub (add_mem_add ha ha) ha⟩
  let key := fun p : Real.Angle × ℝ => p.1+f p.2
  have into (p) (hp : p ∈ A ×ˢ F) : key p ∈ B := by
    obtain ⟨h,k⟩ := mem_product.mp hp
    obtain ⟨b,hb,c,hc,ef⟩ := Finset.mem_sub.mp (hf _ k)
    unfold key B
    rw [←ef,←add_sub_assoc]
    exact sub_mem_sub (add_mem_add h hb) hc
  obtain ⟨T,ts,ct,b,_,locked⟩ := bucket (A ×ˢ F) B bn key into
  have lower : T.card ≤ (F ∩ S.image (dist (w b))).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨h,k⟩ := mem_product.mp (ts hp)
      have e : p.1+f p.2=b := locked p hp
      refine mem_inter.mpr ⟨k,mem_image.mpr ⟨w p.1,im ▸ mem_image_of_mem w h,?_⟩⟩
      rw [pair,←e,add_sub_cancel_left,eq p.2 k]
    intro p hp q hq same
    have e : p.1+f p.2=q.1+f q.2 := (locked p hp).trans (locked q hq).symm
    change p.2=q.2 at same
    rw [same] at e
    exact Prod.ext (add_right_cancel e) same
  have grow : B.card*A.card^2 ≤ (2*P.card)^3 :=
    (sumdiff_three an).trans (Nat.pow_le_pow_left small 3)
  rw [card_product] at ct
  refine ⟨w b,radius b,?_⟩
  rw [←count]
  calc
    _ = (A.card*F.card)*A.card^2 := by ring
    _ ≤ (B.card*T.card)*A.card^2 := Nat.mul_le_mul_right _ ct
    _ = (B.card*A.card^2)*T.card := by ring
    _ ≤ _ := Nat.mul_le_mul grow lower

end E100Group


namespace E100Group
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Real Classical NNRat
open Metric Finset Erdos100


/-- Keeping the diagonal contribution as the total list population
improves the earlier quadratic bound in the reciprocal density to a
linear bound. -/
lemma tight_list_count {α : Type*} (P : Finset α) (L : α → Finset ℝ) (F : Finset ℝ)
    {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (bound : (F.card : ℝ) ≤ n)
    (sub : ∀ p ∈ P, L p ⊆ F) (large : ∀ p ∈ P, n ≤ t*(L p).card)
    (small : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*t^2*((L p ∩ L q).card : ℝ) ≤ n) :
    (P.card : ℝ) ≤ 2*t := by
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
      2*t^2 * (∑ z ∈ F, f p z * f q z) ≤ n + if p=q then 2*t^2*(∑ z ∈ F, f p z) else 0 := by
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
      unfold f
      rw [count _ (sub _ hp)]
      exact le_add_of_nonneg_left hn.le
    rw [if_neg eq,add_zero]
    exact small p hp q hq eq
  have expansion : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ∑ z ∈ F, f p z * f q z := by
    simp only [w,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have total : (∑ p ∈ P, ∑ z ∈ F, f p z) = ∑ z ∈ F, w z := sum_comm
  have up : 2*t^2 * (∑ z ∈ F, w z ^ 2) ≤
      (P.card : ℝ)*(P.card*n)+2*t^2*(∑ z ∈ F, w z) := by
    rw [expansion,mul_sum]
    have per (p) (hp : p ∈ P) :
        2*t^2 * (∑ q ∈ P, ∑ z ∈ F, f p z * f q z) ≤
          P.card*n+2*t^2*(∑ z ∈ F, f p z) := by
      rw [mul_sum]
      have h := sum_le_sum (cross p hp)
      simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hp] using h
    have hh := sum_le_sum per
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,total] at hh
    rw [←mul_sum]
    exact hh
  have cs : (∑ z ∈ F, w z)^2 ≤ n * ∑ z ∈ F, w z^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=F) (f:=w)).trans
      (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))
  by_cases h : P.card = 0
  · rw [h,Nat.cast_zero]; positivity
  have pm : (0:ℝ) < P.card := by exact_mod_cast (Nat.pos_of_ne_zero h)
  have h1 := pow_le_pow_left₀ (show 0 ≤ (P.card : ℝ)*n by positivity) low 2
  have h2 := mul_le_mul_of_nonneg_left cs (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left up hn.le
  have pt := zero_lt_one.trans_le ht
  have mass : 0 < ∑ z ∈ F, w z :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos pm hn) low) pt.le
  have result : (∑ z ∈ F, w z) ≤ 2*n := by
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos pt 2) mass)
    linarith only [h1,h2,h3]
  apply le_of_mul_le_mul_right _ hn
  linarith only [low,mul_le_mul_of_nonneg_left result pt.le]

lemma big_radius {P S : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) {o : ℝ²} {R a : ℝ}
    (base : 10^10 ≤ a) (size : (P.card : ℝ)=a^600) (many : a^575 ≤ (S.card : ℝ))
    (circ : ∀ x ∈ S, dist x o=R) : a^200 < 2*R := by
  classical
  have pa : 1 ≤ a := by linarith only [base]
  have high : 10*a^200 ≤ (S.card : ℝ) := by
    calc
      _ ≤ a*a^200 := mul_le_mul_of_nonneg_right (by linarith only [base]) (by positivity)
      _ = a^201 := by ring
      _ ≤ a^575 := pow_le_pow_right₀ pa (by decide)
      _ ≤ _ := many
  have unit := one_le_pow₀ (n:=200) pa
  have two : 1 < S.card := by exact_mod_cast (show (1:ℝ)<S.card by linarith only [high,unit])
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp two
  have top (x) (hx : x ∈ S) : dist p x ≤ 2*R := by
    have t := dist_triangle p o x
    rw [dist_comm o x,circ _ hp,circ _ hx] at t
    linarith only [t]
  have po : 0 < dist o p := by
    rw [dist_comm,circ _ hp]
    linarith only [dist_pos.mpr ne,top q hq]
  have cnt : (S.card : ℝ) ≤ 2*(S.image (dist p)).card := by exact_mod_cast circle_list circ po
  have span := interval (S.image (dist p)) id zero_lt_one (by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact sep _ _ _ _ (sub hp) (sub hx) (sub hp) (sub hy))
    0 (min (2*R) (a^600)) (by
      have n := le_min (show 0 ≤ 2*R by linarith only [dist_pos.mpr ne,top q hq])
        (show 0 ≤ a^600 by positivity)
      linarith only [n]) (by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      refine ⟨dist_nonneg,le_min (top _ hx) ?_⟩
      exact (dist_le_diam_of_mem P.finite_toSet.isBounded (sub hp) (sub hx)).trans
        (by linarith only [bad,size]))
  linarith only [span,cnt,unit,high,min_le_left (2*R) (a^600)]

lemma scarcity_numeric {a : ℝ} (base : 10^10 ≤ a) :
    32*(2*a^12)^2*(4*a^600+a^200*(1+2*(a^200)^2)) ≤ a^200*a^600 := by
  have pa : 1 ≤ a := by linarith only [base]
  have d := pow_le_pow_right₀ pa (by decide : 224 ≤ 624)
  have e := mul_le_mul_of_nonneg_right (show 896 ≤ a by linarith only [base])
    (show 0 ≤ a^624 by positivity)
  have f := pow_le_pow_right₀ pa (by decide : 625 ≤ 800)
  linarith only [d,e,f]

/-- A circle with at least a^588 points leaves at most 10a^12 distinct
radii about its center, including a possible central point. -/
theorem radius_scarcity {P S : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) {o : ℝ²} {R a : ℝ}
    (base : 10^10 ≤ a) (size : (P.card : ℝ)=a^600) (many : a^588 ≤ (S.card : ℝ))
    (circ : ∀ x ∈ S, dist x o=R) : ((P.image (dist o)).card : ℝ) ≤ 10*a^12 := by
  classical
  let I := (P.image (dist o)).erase 0
  have get (r) (hr : r ∈ I) : ∃ p ∈ P, dist o p=r ∧ 0 < dist o p := by
    obtain ⟨ne,h⟩ := mem_erase.mp hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨p,hp,rfl,lt_of_le_of_ne dist_nonneg ne.symm⟩
  choose! p hp dp pp using get
  let L := fun r => S.image (dist (p r))
  have pa : 1 ≤ a := by linarith only [base]
  have pn : 0 < a := zero_lt_one.trans_le pa
  have pt := one_le_pow₀ (n:=200) pa
  have rt := big_radius sep sub bad base size
    ((pow_le_pow_right₀ pa (by decide : 575 ≤ 588)).trans many) circ
  have top (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist x y ≤ a^600 :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded (sub hx) (sub hy)).trans
      (by linarith only [bad,size])
  have ss : DistancesSeparated S := fun x y u v hx hy hu hv =>
    sep x y u v (sub hx) (sub hy) (sub hu) (sub hv)
  obtain ⟨F,fc,all,_⟩ := distance_records sep bad
  have large := one_le_pow₀ (n:=12) pa
  have ct : (I.card : ℝ) ≤ 2*(2*a^12) := by
    refine tight_list_count I L F (n:=a^600) (by positivity) (by linarith only [large])
      ((Nat.cast_le.mpr fc).trans_eq size) ?_ ?_ ?_
    · intro r hr d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact all _ (hp _ hr) _ (sub hx)
    · intro r hr
      have li : (S.card : ℝ) ≤ 2*(L r).card := by
        unfold L
        exact_mod_cast circle_list circ (pp _ hr)
      linarith only [mul_le_mul_of_nonneg_left (many.trans li) (show 0 ≤ a^12 by positivity)]
    intro r hr t ht diff
    have ne : dist o (p r) ≠ dist o (p t) := by rw [dp r hr,dp t ht]; exact diff
    have common := circle_overlap ss (show 0 ≤ a^600 by positivity) pt rt circ top
      ne (pp _ hr) (pp _ ht)
    unfold L
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le pt)
    linarith only [scarcity_numeric base,
      mul_le_mul_of_nonneg_left common (sq_nonneg (2*a^12))]
  have incl : P.image (dist o) ⊆ insert 0 I := by
    intro x hx
    by_cases ne : x=0
    · rw [ne]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hx⟩)
  have total : ((P.image (dist o)).card : ℝ) ≤ I.card+1 := by
    exact_mod_cast (card_le_card incl).trans (card_insert_le _ _)
  linarith only [total,ct,large]

end E100Group

namespace E100Single

/-- A gap below one can be absorbed if the nearby window of width four
contains at most four points. -/
lemma packet {α : Type*} (S : Finset α) (z : α → ℝ)
    (few : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, |z x-z y| ≤ 4) →
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → |z x-z y| < 1 → T.card ≤ 4)
    (l u : ℝ) (lu : l ≤ u+4) (inside : ∀ p ∈ S, l ≤ z p ∧ z p ≤ u) :
    (S.card:ℝ) ≤ u-l+4 := by
  classical
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|ne
    · subst S; simp only [card_empty,Nat.cast_zero]; linarith
    obtain ⟨p,hp,mn⟩ := S.exists_min_image z ne
    obtain ⟨lp,pu⟩ := inside p hp
    by_cases h : ∃ x ∈ S, x ≠ p ∧ z x < z p+1
    · obtain ⟨x,hx,xp,lt⟩ := h
      let R := fun q => z q < z p+4
      let T := S.filter R
      let U := S.filter (fun q => ¬R q)
      have st : T ⊆ S := filter_subset _ _
      have su : U ⊂ S := by
        refine ⟨filter_subset _ _,fun sub => ?_⟩
        exact (mem_filter.mp (sub hp)).2 (show z p < z p+4 by linarith)
      have thin : T.card ≤ 4 := by
        refine few T st ?_ x (mem_filter.mpr ⟨hx,show z x < z p+4 by linarith⟩)
          p (mem_filter.mpr ⟨hp,show z p < z p+4 by linarith⟩) xp ?_
        · intro a ha b hb
          have la : z a < z p+4 := (mem_filter.mp ha).2
          have lb : z b < z p+4 := (mem_filter.mp hb).2
          exact abs_le.mpr (by constructor <;> linarith [mn a (st ha),mn b (st hb)])
        · exact abs_lt.mpr (by constructor <;> linarith [mn x hx])
      have htail := ih U su (fun W sub => few W (sub.trans su.1)) (z p+4) (by linarith)
        (fun q hq => ⟨le_of_not_gt (mem_filter.mp hq).2,(inside q (su.1 hq)).2⟩)
      have eq : T.card+U.card=S.card := card_filter_add_card_filter_not R
      have tiny : (T.card:ℝ) ≤ 4 := by exact_mod_cast thin
      rw [←eq,Nat.cast_add]
      linarith
    push Not at h
    have htail := ih (S.erase p) (erase_ssubset hp)
      (fun W sub => few W (sub.trans (erase_subset _ _))) (z p+1) (by linarith) (by
        intro q hq
        obtain ⟨ne',hs⟩ := mem_erase.mp hq
        exact ⟨h q hs ne',(inside q hs).2⟩)
    rw [card_erase_of_mem hp,Nat.cast_sub (card_pos.mpr ne),Nat.cast_one] at htail
    linarith

lemma opposite_count {S T : Finset ℝ²} (sep : DistancesSeparated S)
    (sub : T ⊆ S) {o p : ℝ²} {R : ℝ} (circ : ∀ x ∈ S, dist x o=R)
    (rp : 10^8 ≤ R) (hp : p ∈ S) (near : ∀ q ∈ T, 4*R^2-dist p q^2 ≤ 32000000) :
    T.card ≤ 2 := by
  have rad : 0 < dist o p := by rw [dist_comm,circ p hp]; linarith
  have single : (T.image (dist p)).card ≤ 1 := by
    have span (q) (hq : q ∈ T) : 2*R-1 < dist p q ∧ dist p q ≤ 2*R := by
      have u := dist_triangle p o q
      rw [dist_comm o q,circ q (sub hq),circ p hp] at u
      refine ⟨?_,by linarith⟩
      rw [←sq_lt_sq₀ (by linarith : 0 ≤ 2*R-1) dist_nonneg]
      linarith only [near q hq,rp]
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    by_contra ne
    exact (sep _ _ _ _ hp (sub hx) hp (sub hy) ne).not_gt (abs_lt.mpr
      (by obtain ⟨l,u⟩ := span x hx; obtain ⟨m,v⟩ := span y hy; constructor <;> linarith))
  exact (circle_list (fun x hx => circ x (sub hx)) rad).trans (by omega)


/-- Coordinates centered at the circle center with the horizontal axis
parallel to the chord AB. The line AB has nonnegative height. -/
lemma frame {A B o : ℝ²} {R a : ℝ} (pa : 0 < a)
    (ao : dist A o=R) (bo : dist B o=R) (ab : dist A B=2*a) :
    ∃ X Y : ℝ² → ℝ, ∃ b : ℝ, 0 ≤ b ∧ a^2+b^2=R^2 ∧
      X A=a ∧ X B= -a ∧ Y A=b ∧ Y B=b ∧
      (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ p, dist p o^2=(X p)^2+(Y p)^2 := by
  obtain ⟨U,V,m,c,l⟩ := chart A B ab
  have ua := l A
  have ub := l B
  have uo := l o
  rw [dist_self,ab] at ua
  rw [dist_self,dist_comm B A,ab] at ub
  rw [dist_comm o A,dist_comm o B,ao,bo] at uo
  have va := c A
  have vb := c B
  rw [dist_self] at va
  rw [dist_comm B A,ab,show U B= -(2*a)^2 by linarith only [ub]] at vb
  have v1 : V A=0 := by nlinarith only [va,sq_nonneg (U A)]
  have v2 : V B=0 := sq_eq_zero_iff.mp (by linarith only [vb])
  let X := fun p => (U p-U o)/(2*a)
  let W := fun p => (V p-V o)/(2*a)
  have xa : X A=a := (div_eq_iff (by positivity : 2*a ≠ 0)).mpr (by linarith only [ua,uo])
  have xb : X B= -a := (div_eq_iff (by positivity : 2*a ≠ 0)).mpr (by linarith only [ub,uo])
  have w : W A=W B := by unfold W; rw [v1,v2]
  obtain ⟨Y,py,ey,yo,diff⟩ : ∃ Y : ℝ² → ℝ, 0 ≤ Y A ∧ Y A=Y B ∧ Y o=0 ∧
      ∀ p q, (Y p-Y q)^2=(W p-W q)^2 := by
    by_cases h : 0 ≤ W A
    · exact ⟨W,h,w,by simp [W],fun _ _ => rfl⟩
    exact ⟨fun x => -W x,neg_nonneg.mpr (le_of_not_ge h),congrArg Neg.neg w,by simp [W],fun _ _ => by ring⟩
  have xy (p q) : dist p q^2=(X p-X q)^2+(Y p-Y q)^2 := by
    rw [diff]
    unfold X W
    rw [div_sub_div_same,div_sub_div_same,sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right,div_pow,div_pow,←add_div,eq_div_iff (by positivity),←m,mul_comm]
  have co (p) : dist p o^2=X p^2+Y p^2 := by
    rw [xy,yo,show X o=0 by simp [X],sub_zero,sub_zero]
  refine ⟨X,Y,Y A,py,?_,xa,xb,rfl,ey.symm,xy,co⟩
  rw [←xa,←co,ao]

lemma margin {R a b : ℝ} (pr : 0 < R) (pa : 0 < a) (pb : 0 ≤ b)
    (rad : a^2+b^2=R^2) (big : R ≤ 2*a) :
    a ≤ R ∧ a+3*R/1000 ≤ Real.sqrt (2*R^2-2*b*R) := by
  have ar : a ≤ R := (sq_le_sq₀ pa.le pr.le).mp (by linarith only [rad,sq_nonneg b])
  have br : b ≤ 9*R/10 := by
    rw [←sq_le_sq₀ pb (by positivity)]
    linarith only [rad,sq_nonneg R,pow_le_pow_left₀ pr.le big 2]
  have l : (a+3*R/1000)^2 ≤ 2*R^2-2*b*R := by
    have step := pow_le_pow_left₀ (show 0 ≤ R/10 by positivity)
      (show R/10 ≤ R-b by linarith only [br]) 2
    linarith only [step,rad,mul_le_mul_of_nonneg_right ar pr.le,sq_nonneg R]
  exact ⟨ar,Real.le_sqrt_of_sq_le l⟩


/-- Folding the lower half into the first quadrant can only increase
the absolute difference of the distances to the opposite endpoints. -/
lemma compression {a b s R x y u v d e p q : ℝ}
    (pa : 0 < a) (pb : 0 ≤ b) (ls : -b ≤ s) (us : s ≤ b)
    (pos : 0 ≤ x) (le : x < u) (ua : u ≤ a) (by' : b ≤ y) (bv : b ≤ v)
    (cy : x^2+y^2=R^2) (cv : u^2+v^2=R^2)
    (pd : 0 ≤ d) (pe : 0 ≤ e) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (cd : d^2=2*R^2+2*a*x-2*b*y) (ce : e^2=2*R^2+2*a*u-2*b*v)
    (cp : p^2=2*R^2+2*a*x-2*s*y) (cq : q^2=2*R^2+2*a*u-2*s*v) :
    p < q ∧ q-p ≤ (e+(u-v)/1000)-(d+(x-y)/1000) := by
  have py := pb.trans by'
  have pv := pb.trans bv
  have hsq := (sq_lt_sq₀ pos (pos.trans le.le)).mpr le
  have yv : v < y := (sq_lt_sq₀ pv py).mp (by linarith only [cy,cv,hsq])
  have dx := sub_pos.mpr le
  have dy := sub_pos.mpr yv
  have dom : b*(y-v) < a*(u-x) := by
    have s1 := mul_lt_mul_of_pos_right (show 2*b < y+v by linarith only [bv,yv]) dy
    have s2 := mul_le_mul_of_nonneg_right (show u+x ≤ 2*a by linarith only [ua,le]) dx.le
    linarith only [s1,s2,cy,cv]
  have lt : p < q := by
    rw [←sq_lt_sq₀ pp pq]
    linarith only [cp,cq,dom,mul_le_mul_of_nonneg_right ls dy.le]
  have lower : d ≤ p := by
    rw [←sq_le_sq₀ pd pp]
    linarith only [cd,cp,mul_le_mul_of_nonneg_right us py]
  have upper : e ≤ q := by
    rw [←sq_le_sq₀ pe pq]
    linarith only [ce,cq,mul_le_mul_of_nonneg_right us pv]
  have ed : 0 < e+d := by
    have t : d < e := by
      rw [←sq_lt_sq₀ pd pe]
      linarith only [cd,ce,mul_pos pa dx,mul_nonneg pb dy.le]
    linarith only [t,pd]
  have comp : q-p ≤ e-d := by
    apply le_of_mul_le_mul_right _ ed
    calc
      _ ≤ (q-p)*(q+p) := mul_le_mul_of_nonneg_left (add_le_add upper lower) (sub_nonneg.mpr lt.le)
      _ ≤ _ := by linarith only [cd,ce,cp,cq,mul_le_mul_of_nonneg_right us dy.le]
  exact ⟨lt,by linarith only [comp,yv,le]⟩

lemma folded_near {a b R x y u v d e : ℝ}
    (pa : 0 < a) (pb : 0 ≤ b)
    (pos : 0 ≤ x) (le : x ≤ u) (py : 0 ≤ y) (pv : 0 ≤ v)
    (cy : x^2+y^2=R^2) (cv : u^2+v^2=R^2)
    (pd : 0 ≤ d) (pe : 0 ≤ e)
    (cd : d^2=2*R^2+2*a*x-2*b*y) (ce : e^2=2*R^2+2*a*u-2*b*v)
    (close : (e+(u-v)/1000)-(d+(x-y)/1000) ≤ 4) :
    (x-u)^2+(y-v)^2 ≤ 32000000 := by
  have yv : v ≤ y := (sq_le_sq₀ pv py).mp (by linarith only [cy,cv,pow_le_pow_left₀ pos le 2])
  have de : d ≤ e := by
    rw [←sq_le_sq₀ pd pe]
    linarith only [cd,ce,mul_le_mul_of_nonneg_left le pa.le,mul_le_mul_of_nonneg_left yv pb]
  have h : u-x ≤ 4000 := by linarith only [close,de,yv]
  have k : y-v ≤ 4000 := by linarith only [close,de,le]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr le) h 2,pow_le_pow_left₀ (sub_nonneg.mpr yv) k 2]


lemma paired {S T : Finset ℝ²} (sep : DistancesSeparated S)
    (sub : T ⊆ S) {o : ℝ²} {R : ℝ} (circ : ∀ x ∈ S, dist x o=R)
    (rp : 10^8 ≤ R) (z : ℝ² → ℝ) (U : ℝ² → Prop)
    (same : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (U p ↔ U q) → 1 ≤ |z p-z q|)
    (cross : ∀ p ∈ T, ∀ q ∈ T, U p → ¬U q → |z p-z q| ≤ 4 →
      4*R^2-dist p q^2 ≤ 32000000)
    (l u : ℝ) (lu : l ≤ u+4) (inside : ∀ p ∈ T, l ≤ z p ∧ z p ≤ u) :
    (T.card:ℝ) ≤ u-l+4 := by
  classical
  refine packet T z ?_ l u lu inside
  intro W inc tight x hx y hy ne lt
  have diff : ¬(U x ↔ U y) := fun eq => lt.not_ge (same _ (inc hx) _ (inc hy) ne eq)
  obtain ⟨a,ha,b,hb,up,low⟩ : ∃ a ∈ W, ∃ b ∈ W, U a ∧ ¬U b := by
    by_cases h : U x
    · exact ⟨x,hx,y,hy,h,fun t => diff (iff_of_true h t)⟩
    exact ⟨y,hy,x,hx,Classical.byContradiction fun n => diff (iff_of_false h n),h⟩
  have c := opposite_count sep (((filter_subset U W).trans inc).trans sub) circ rp
    (sub (inc hb)) (by
      intro q hq
      obtain ⟨k,h⟩ := mem_filter.mp hq
      rw [dist_comm]
      exact cross q (inc k) b (inc hb) h low (tight q k b hb))
  have d := opposite_count sep (((filter_subset (fun t => ¬U t) W).trans inc).trans sub) circ rp
    (sub (inc ha)) (by
      intro q hq
      obtain ⟨k,h⟩ := mem_filter.mp hq
      exact cross a (inc ha) q (inc k) up h (tight a ha q k))
  have split := card_filter_add_card_filter_not (s:=W) U
  omega

lemma same_gap {S T : Finset ℝ²} (sep : DistancesSeparated S) (sub : T ⊆ S)
    {a b R : ℝ} (pa : 0 < a) (pb : 0 ≤ b)
    {X Y d z : ℝ² → ℝ} {U : ℝ² → Prop} (px : ∀ p, 0 ≤ X p)
    (upper : ∀ p ∈ T, X p ≤ a) (bot : ∀ p ∈ T, b ≤ Y p)
    (circ : ∀ p ∈ T, X p^2+Y p^2=R^2)
    (pd : ∀ p, 0 ≤ d p) (ch : ∀ p ∈ T, d p^2=2*R^2+2*a*X p-2*b*Y p)
    (ze : ∀ p, z p=d p+(X p-Y p)/1000)
    (met : ∀ p ∈ T, ∀ q ∈ T, (U p ↔ U q) →
      dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (pin : ∀ p ∈ T, ∀ q ∈ T, (U p ↔ U q) → ∃ B ∈ S, ∃ t : ℝ, -b ≤ t ∧ t ≤ b ∧
      dist p B^2=2*R^2+2*a*X p-2*t*Y p ∧ dist q B^2=2*R^2+2*a*X q-2*t*Y q)
    (p) (hp : p ∈ T) (q) (hq : q ∈ T) (ne : p ≠ q) (h : U p ↔ U q) :
    1 ≤ |z p-z q| := by
  have step (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hh : U x ↔ U y)
      (lt : X x < X y) : 1 ≤ |z y-z x| := by
    obtain ⟨B,hB,t,lo,hi,l,r⟩ := pin x hx y hy hh
    obtain ⟨f,g⟩ := compression pa pb lo hi (px x) lt (upper y hy) (bot x hx) (bot y hy)
      (circ x hx) (circ y hy) (pd x) (pd y) dist_nonneg dist_nonneg (ch x hx) (ch y hy) l r
    have bnd := sep _ _ _ _ (sub hy) hB (sub hx) hB f.ne'
    rw [abs_of_pos (sub_pos.mpr f)] at bnd
    rw [ze,ze]
    exact (bnd.trans g).trans (le_abs_self _)
  rcases lt_trichotomy (X p) (X q) with lt|eq|gt
  · rw [abs_sub_comm]
    exact step p hp q hq h lt
  · have cy := circ p hp
    rw [eq] at cy
    have y : Y p=Y q := (sq_eq_sq₀ (pb.trans (bot p hp)) (pb.trans (bot q hq))).mp
      (by linarith only [cy,circ q hq])
    have w := met p hp q hq h
    rw [eq,y,sub_self,sub_self] at w
    exact False.elim ((sq_pos_of_pos (dist_pos.mpr ne)).ne' (by simpa using w))
  exact step q hq p hp h.symm gt


/-- Project distances on one opposite pair of quadrants. Including the
small monotone correction means points with nearly equal records on
different branches are almost opposite. -/
lemma folded_count {S T : Finset ℝ²} (sep : DistancesSeparated S) (sub : T ⊆ S)
    {o : ℝ²} {a b R : ℝ} (pa : 0 < a) (pb : 0 ≤ b)
    (rad : a^2+b^2=R^2) (big : R ≤ 2*a) (rp : 10^8 ≤ R)
    (cir : ∀ x ∈ S, dist x o=R) (top : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 2*a)
    (X Y : ℝ² → ℝ) (U : ℝ² → Prop) (px : ∀ p, 0 ≤ X p)
    (upper : ∀ p ∈ T, X p ≤ a) (bot : ∀ p ∈ T, b ≤ Y p)
    (circ : ∀ p ∈ T, X p^2+Y p^2=R^2)
    (met : ∀ p ∈ T, ∀ q ∈ T, (U p ↔ U q) →
      dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (opp : ∀ p ∈ T, ∀ q ∈ T, U p → ¬U q →
      dist p q^2=(X p+X q)^2+(Y p+Y q)^2)
    (pin : ∀ p ∈ T, ∀ q ∈ T, (U p ↔ U q) → ∃ B ∈ S, ∃ t : ℝ, -b ≤ t ∧ t ≤ b ∧
      dist p B^2=2*R^2+2*a*X p-2*t*Y p ∧ dist q B^2=2*R^2+2*a*X q-2*t*Y q) :
    (T.card:ℝ) ≤ a-R/1000+4 := by
  have pr : 0 < R := by linarith only [rp]
  obtain ⟨ar,mg⟩ := margin pr pa pb rad big
  let d := fun p => Real.sqrt ((X p+a)^2+(Y p-b)^2)
  let z := fun p => d p+(X p-Y p)/1000
  have pd (p) : 0 ≤ d p := Real.sqrt_nonneg _
  have py p hp := pb.trans (bot p hp)
  have ch (p) (hp : p ∈ T) : d p^2=2*R^2+2*a*X p-2*b*Y p := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    linarith only [circ p hp,rad]
  have nears (p) (hp : p ∈ T) (q) (hq : q ∈ T) (close : |z p-z q| ≤ 4)
      (le : X p ≤ X q) : (X p-X q)^2+(Y p-Y q)^2 ≤ 32000000 :=
    folded_near pa pb (px p) le (py p hp) (py q hq) (circ p hp) (circ q hq)
      (pd p) (pd q) (ch p hp) (ch q hq) (show z q-z p ≤ 4 by linarith only [(abs_le.mp close).1])
  have cross (p) (hp : p ∈ T) (q) (hq : q ∈ T) (u : U p) (v : ¬U q) (lt : |z p-z q| ≤ 4) :
      4*R^2-dist p q^2 ≤ 32000000 := by
    have w := opp p hp q hq u v
    rcases le_total (X p) (X q) with h|h
    · linarith only [w,circ p hp,circ q hq,nears p hp q hq lt h]
    rw [abs_sub_comm] at lt
    linarith only [w,circ p hp,circ q hq,nears q hq p hp lt h]
  have ins (p) (hp : p ∈ T) : a+2*R/1000 ≤ z p ∧ z p ≤ 2*a+R/1000 := by
    have small : Y p ≤ R := (sq_le_sq₀ (py _ hp) pr.le).mp
      (by linarith only [circ p hp,sq_nonneg (X p)])
    have lo : a+3*R/1000 ≤ d p := by
      apply mg.trans
      rw [Real.sqrt_le_iff]
      exact ⟨pd p,by linarith only [ch p hp,mul_nonneg pa.le (px p),
        mul_le_mul_of_nonneg_left small pb]⟩
    have hi : d p ≤ 2*a := by
      obtain ⟨B,hB,t,_,ht,c,_⟩ := pin p hp p hp Iff.rfl
      apply le_trans _ (top p (sub hp) B hB)
      rw [←sq_le_sq₀ (pd p) dist_nonneg]
      linarith only [c,ch p hp,mul_le_mul_of_nonneg_right ht (py p hp)]
    unfold z
    constructor <;> linarith only [lo,hi,small,upper p hp,px p,py p hp,ar]
  have same := same_gap sep sub pa pb px upper bot circ pd ch
    (show ∀ p, z p=d p+(X p-Y p)/1000 from fun _ => rfl) met pin
  have v := paired sep sub cir rp z U same cross (a+2*R/1000) (2*a+R/1000)
    (by linarith only [big,pa]) ins
  linarith only [v]


lemma side_count {S T : Finset ℝ²} (sep : DistancesSeparated S) (sub : T ⊆ S)
    {A B o : ℝ²} {a b R : ℝ} (pa : 0 < a) (pb : 0 ≤ b)
    (rad : a^2+b^2=R^2) (big : R ≤ 2*a) (rp : 10^8 ≤ R)
    (cir : ∀ x ∈ S, dist x o=R) (top : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 2*a)
    (ha : A ∈ S) (hb : B ∈ S) (X Y : ℝ² → ℝ)
    (xa : X A=a) (xb : X B= -a) (ya : Y A=b) (yb : Y B=b)
    (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (co : ∀ p, dist p o^2=(X p)^2+(Y p)^2)
    (side : ∀ p ∈ T, (0 ≤ Y p → 0 ≤ X p) ∧ (Y p < 0 → X p ≤ 0)) :
    (T.card:ℝ) ≤ a-R/1000+4 := by
  have circ (p) (hp : p ∈ T) : X p^2+Y p^2=R^2 := by rw [←co,cir p (sub hp)]
  have upper (p) (hp : p ∈ T) : |X p| ≤ a := by
    have l := pow_le_pow_left₀ dist_nonneg (top p (sub hp) A ha) 2
    have r := pow_le_pow_left₀ dist_nonneg (top p (sub hp) B hb) 2
    rw [xy,xa,ya] at l
    rw [xy,xb,yb] at r
    have lo : |X p-a| ≤ 2*a := by
      rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      linarith only [l,sq_nonneg (Y p-b)]
    have hi : |X p- -a| ≤ 2*a := by
      rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      linarith only [r,sq_nonneg (Y p-b)]
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp lo).1,(abs_le.mp hi).2])
  have bot (p) (hp : p ∈ T) : b ≤ |Y p| := by
    have ux := pow_le_pow_left₀ (abs_nonneg _) (upper p hp) 2
    rw [sq_abs] at ux
    rw [←sq_le_sq₀ pb (abs_nonneg _),sq_abs]
    linarith only [circ p hp,rad,ux]
  have right (p) (hp : p ∈ T) (yn : 0 ≤ Y p) :
      dist p B^2=2*R^2+2*a*|X p|-2*b*|Y p| := by
    rw [xy,xb,yb,abs_of_nonneg ((side p hp).1 yn),abs_of_nonneg yn]
    linarith only [circ p hp,rad]
  have left (p) (hp : p ∈ T) (yn : Y p < 0) :
      dist p A^2=2*R^2+2*a*|X p|-2*(-b)*|Y p| := by
    rw [xy,xa,ya,abs_of_nonpos ((side p hp).2 yn),abs_of_neg yn]
    linarith only [circ p hp,rad]
  refine folded_count sep sub pa pb rad big rp cir top (fun p => |X p|) (fun p => |Y p|)
    (fun p => 0 ≤ Y p) (fun p => abs_nonneg _) upper bot ?_ ?_ ?_ ?_
  · intro p hp
    rw [sq_abs,sq_abs]
    exact circ p hp
  · intro p hp q hq h
    by_cases t : 0 ≤ Y p
    · rw [xy,abs_of_nonneg ((side p hp).1 t),abs_of_nonneg t,
        abs_of_nonneg ((side q hq).1 (h.mp t)),abs_of_nonneg (h.mp t)]
    have e := lt_of_not_ge t
    have g := lt_of_not_ge (mt h.mpr t)
    rw [xy,abs_of_nonpos ((side p hp).2 e),abs_of_neg e,
      abs_of_nonpos ((side q hq).2 g),abs_of_neg g]
    ring
  · intro p hp q hq t w
    have e := lt_of_not_ge w
    rw [xy,abs_of_nonneg ((side p hp).1 t),abs_of_nonneg t,
      abs_of_nonpos ((side q hq).2 e),abs_of_neg e]
    ring
  intro p hp q hq h
  by_cases t : 0 ≤ Y p
  · exact ⟨B,hb,b,by linarith only [pb],le_rfl,right p hp t,right q hq (h.mp t)⟩
  exact ⟨A,ha,-b,le_rfl,by linarith only [pb],left p hp (lt_of_not_ge t),
    left q hq (lt_of_not_ge (mt h.mpr t))⟩


lemma full_bound {S : Finset ℝ²} (sep : DistancesSeparated S)
    {A B o : ℝ²} {a R : ℝ} (rp : 10^8 ≤ R) (big : R ≤ 2*a)
    (cir : ∀ x ∈ S, dist x o=R) (top : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 2*a)
    (ha : A ∈ S) (hb : B ∈ S) (ab : dist A B=2*a) :
    (S.card:ℝ) ≤ 2*a-R/500+8 := by
  classical
  have pa : 0 < a := by linarith only [rp,big]
  obtain ⟨X,Y,b,pb,rad,xa,xb,ya,yb,xy,co⟩ := frame pa (cir A ha) (cir B hb) ab
  let right := fun p => (0 ≤ Y p → 0 ≤ X p) ∧ (Y p < 0 → X p ≤ 0)
  have r := side_count sep (filter_subset right S) pa pb rad big rp cir top ha hb X Y xa xb ya yb
    xy co (fun _ hp => (mem_filter.mp hp).2)
  have nx : -X B=a := by rw [xb,neg_neg]
  have mx : -X A= -a := by rw [xa]
  have q := side_count sep (filter_subset (fun p => ¬right p) S) pa pb rad big rp cir top hb ha
    (fun p => -X p) Y nx mx yb ya (by intro p q; rw [xy]; ring)
    (by intro p; rw [co,neg_sq]) (by
      intro p hp
      have no := (mem_filter.mp hp).2
      constructor
      · intro y
        exact neg_nonneg.mpr (le_of_not_gt (fun lt => no ⟨fun _ => lt.le,fun l => False.elim (l.not_ge y)⟩))
      · intro y
        exact neg_nonpos.mpr (le_of_not_gt (fun lt => no ⟨fun l => False.elim (y.not_ge l),fun _ => lt.le⟩)))
  conv_lhs => rw [←card_filter_add_card_filter_not (s:=S) right,Nat.cast_add]
  linarith only [r,q]

lemma pin_size {S : Finset ℝ²} (sep : DistancesSeparated S)
    {D : ℝ} (top : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D)
    {p : ℝ²} (hp : p ∈ S) : ((S.image (dist p)).card:ℝ) ≤ D+1 := by
  have h := interval (S.image (dist p)) id one_pos (by
    intro x hx y hy ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    exact sep p q p r hp hq hp hr ne) 0 D
    (by linarith only [dist_nonneg.trans (top p hp p hp)]) (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact ⟨dist_nonneg,top p hp q hq⟩)
  linarith only [h]

/-- A single circle together with a possible central point satisfies
the sharp diameter bound. No restriction on the angular extent is needed. -/
theorem single_circle {A : Finset ℝ²} (s : DistancesSeparated A) (size : 10^10 ≤ A.card)
    {o : ℝ²} {R : ℝ} (circ : ∀ p ∈ A, p=o ∨ dist p o=R) :
    diam (A : Set ℝ²) ≥ (A.card:ℝ)-1 := by
  classical
  let S := A.erase o
  have sub : S ⊆ A := erase_subset _ _
  have count : A.card ≤ S.card+1 := by
    unfold S
    rw [card_erase_eq_ite]
    split <;> omega
  have ns : S.Nonempty := card_pos.mp (by omega)
  have sep : DistancesSeparated S := fun p q x y hp hq hx hy =>
    s p q x y (sub hp) (sub hq) (sub hx) (sub hy)
  have cir (p) (hp : p ∈ S) : dist p o=R := (circ p (sub hp)).resolve_left (mem_erase.mp hp).1
  obtain ⟨⟨p,q⟩,hpq,mx⟩ := (S ×ˢ S).exists_max_image (fun t => dist t.1 t.2) (ns.product ns)
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  let D := dist p q
  have top (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist x y ≤ D :=
    mx (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have dn : D ≤ diam (A : Set ℝ²) := dist_le_diam_of_mem A.finite_toSet.isBounded (sub hp) (sub hq)
  by_cases big : D < R
  · obtain ⟨x,hx,inj⟩ := arc_endpoint ns big cir top
    have f := pin_size sep top hx
    rw [inj] at f
    by_cases ho : o ∈ A
    · have r : R ≤ diam (A : Set ℝ²) :=
        (cir p hp).symm.le.trans (dist_le_diam_of_mem A.finite_toSet.isBounded (sub hp) ho)
      have cnt : (A.card:ℝ) ≤ S.card+1 := by exact_mod_cast count
      have gap := s p o p q (sub hp) ho (sub hp) (sub hq)
        (by rw [cir p hp]; exact big.ne')
      rw [cir p hp] at gap
      change 1 ≤ |R-D| at gap
      rw [abs_of_pos (sub_pos.mpr big)] at gap
      linarith only [gap,r,cnt,f]
    rw [show S=A by exact erase_eq_of_notMem ho] at f
    linarith only [dn,f]
  have pr : 0 < dist o p := dist_pos.mpr (mem_erase.mp hp).1.symm
  have cnt : (S.card:ℝ) ≤ 2*(S.image (dist p)).card := by exact_mod_cast circle_list cir pr
  have cap := pin_size sep top hp
  have tm := dist_triangle p o q
  rw [dist_comm o q,cir p hp,cir q hq] at tm
  change D ≤ R+R at tm
  have sz : (10:ℝ)^10 ≤ A.card := by exact_mod_cast size
  have cm : (A.card:ℝ) ≤ S.card+1 := by exact_mod_cast count
  have rp : 10^8 ≤ R := by linarith only [cnt,cap,tm,sz,cm]
  let a := D/2
  have eq : D = 2*a := by unfold a; ring
  have h := full_bound sep rp ((le_of_not_gt big).trans eq.le) cir
    (fun x hx y hy => (top x hx y hy).trans eq.le) hp hq eq
  linarith only [dn,h,rp,eq,cm]


lemma secant_count (F : Finset ℝ) (f : ℝ → ℝ)
    {L M C E a b u v : ℝ} (pl : 0 < L) (pe : 0 < E) (pc : 0 < C) 
    (ne : a=b → E*L=C*M → E*u=C*v → False)
    (records : ∀ x ∈ F, 0 ≤ x ∧ x < f x ∧
      C*(x^2-(f x)^2)^2+L*(x^2+(f x)^2-a)^2 = u ∧
      E*(x^2-(f x)^2)^2+M*(x^2+(f x)^2-b)^2 = v) :
    F.card ≤ 2 := by
  let g := fun x => x^2+(f x)^2
  have inj (x) (hx : x ∈ F) (y) (hy : y ∈ F) (d : x ≠ y) : g x ≠ g y := by
    obtain ⟨px,l,h,_⟩ := records x hx
    obtain ⟨py,m,k,_⟩ := records y hy
    exact fun e => d (chord_unique pc px py l m h k e)
  have sec (x) (hx : x ∈ F) (y) (hy : y ∈ F) (d : x ≠ y) :
      E*L*(g x+g y-2*a) = C*M*(g x+g y-2*b) := by
    obtain ⟨_,_,h,k⟩ := records x hx
    obtain ⟨_,_,r,s⟩ := records y hy
    exact chord_secant (inj x hx y hy d) h k r s
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp many
  have h := sec x hx y hy xy
  have t : E*L=C*M := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (inj y hy z hz yz))
    linarith only [h,sec x hx z hz xz]
  rw [← t] at h
  have ab : a=b := by linarith only [mul_left_cancel₀ (mul_pos pe pl).ne' h]
  apply False.elim (ne ab t ?_)
  obtain ⟨_,_,i,j⟩ := records x hx
  rw [ab] at i
  rw [←i,←j]
  linear_combination (x^2+(f x)^2-b)^2*t

lemma rigid_radii {R W p q L M : ℝ}
    (pr : 0 ≤ R) (pw : 0 ≤ W) (ps : 0 ≤ p) (pq : 0 ≤ q)
    (pm : 0 < M) (pc : 0 < 4*R^2-L) (pe : 0 < 4*W^2-M)
    (ne : R^2+p^2 ≠ W^2+q^2 ∨ R*p ≠ W*q)
    (ab : 2*(R^2+p^2)=2*(W^2+q^2))
    (shape : (4*W^2-M)*L=(4*R^2-L)*M)
    (constants : (4*W^2-M)*(4*p^2*L*(4*R^2-L))=(4*R^2-L)*(4*q^2*M*(4*W^2-M))) :
    False := by
  have cr : W^2*L=R^2*M := by linarith only [shape]
  have cp : p^2*L=q^2*M := by
    apply mul_left_cancel₀ (mul_pos pc pe).ne'
    linarith only [constants]
  rcases ne with h|h
  · exact h (by linarith only [ab])
  apply h
  apply (sq_eq_sq₀ (mul_nonneg pr ps) (mul_nonneg pw pq)).mp
  apply mul_right_cancel₀ pm.ne'
  linear_combination W^2*cp-p^2*cr


lemma arc_pair (F B : Finset ℝ) (a b : ℝ → ℝ²) (g : ℝ → ℝ)
    {o p q : ℝ²} {R W n T : ℝ} (hn : 0 ≤ n) (pt : 0 < T) (rt : T < 2*R) (wt : T < 2*W)
    (ne : R^2+dist o p^2 ≠ W^2+dist o q^2 ∨ R*dist o p ≠ W*dist o q) (ps : 0 < dist o p) (pq : 0 < dist o q)
    (short : ∀ z ∈ B, 0 < z ∧ z ≤ T)
    (rec : ∀ x ∈ F, dist (a x) o=R ∧ dist (b x) o=W ∧ dist (a x) p=x ∧ dist (b x) q=x)
    (inc : ∀ x ∈ F, ∀ y ∈ F, x < y → 0 ≤ g y-g x ∧ g y-g x ≤ 4*n ∧
      (g y-g x ≤ T → dist (a x) (a y) ∈ B ∧ dist (b x) (b y) ∈ B)) :
    T*F.card ≤ 4*n+T*(1+2*(B.card : ℝ)^2) := by
  classical
  let close := fun x => ∃ y ∈ F, x < y ∧ g y-g x ≤ T
  let D := F.filter close
  let G := F.filter (fun x => ¬close x)
  have sum : (D.card : ℝ)+G.card = F.card := by
    exact_mod_cast (show D.card+G.card=F.card from card_filter_add_card_filter_not close)
  have near (x) (hx : x ∈ D) : ∃ y ∈ F, x < y ∧
      (dist (a x) (a y),dist (b x) (b y)) ∈ B ×ˢ B := by
    obtain ⟨hx',y,hy,lt,h⟩ := mem_filter.mp hx
    exact ⟨y,hy,lt,mem_product.mpr ((inc x hx' y hy lt).2.2 h)⟩
  choose! f hf lt ok using near
  let code := fun x => (dist (a x) (a (f x)),dist (b x) (b (f x)))
  have dc : (D.card : ℝ) ≤ (B ×ˢ B).card*(2:ℝ) := by
    refine count_bins D _ code ok ?_
    rintro ⟨d,e⟩ hi
    obtain ⟨pd,dt⟩ := short d (mem_product.mp hi).1
    obtain ⟨pe,et⟩ := short e (mem_product.mp hi).2
    have right (u Z : ℝ) (pu : 0 < u) (ut : u ≤ T) (tz : T < 2*Z) : 0 < 4*Z^2-u^2 := by
      have h := (sq_lt_sq₀ pu.le (pu.le.trans (ut.trans tz.le))).mpr (ut.trans_lt tz)
      linarith only [h]
    have pc := right d R pd dt rt
    have px := right e W pe et wt
    norm_cast
    refine secant_count _ f (sq_pos_of_pos pd) px pc
      (rigid_radii (by linarith only [rt,pt]) (by linarith only [wt,pt]) ps.le pq.le
        (sq_pos_of_pos pe) pc px ne) ?_
    intro x hx
    obtain ⟨hd,he⟩ := mem_filter.mp hx
    obtain ⟨ex,ey⟩ := Prod.mk.inj he
    obtain ⟨ra,rb,xa,xb⟩ := rec x (mem_filter.mp hd).1
    obtain ⟨sa,sb,ya,yb⟩ := rec (f x) (hf x hd)
    have one := chord_record ps rfl ra sa
    have two := chord_record pq rfl rb sb
    rw [ex,xa,ya] at one
    rw [ey,xb,yb] at two
    exact ⟨xa ▸ dist_nonneg,lt x hd,one,two⟩
  have step (x) (hx : x ∈ G) (y) (hy : y ∈ G) (l : x < y) :
      T ≤ g y-g x ∧ g y-g x ≤ 4*n :=
    ⟨le_of_not_gt (fun h => (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,l,h.le⟩),
      (inc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 l).2.1⟩
  have gc := pack G g pt (show 0 ≤ 4*n by positivity) (by
    intro x hx y hy h
    rcases h.lt_or_gt with l|l
    · exact le_abs.mpr (Or.inr (by linarith only [(step x hx y hy l).1]))
    exact le_abs.mpr (Or.inl (step y hy x hx l).1)) (by
    intro x hx y hy
    rcases lt_trichotomy x y with l|l|l
    · obtain ⟨r,s⟩ := step x hx y hy l
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [l,sub_self,abs_zero]; positivity
    obtain ⟨r,s⟩ := step y hy x hx l
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [card_product,Nat.cast_mul] at dc
  rw [← sum]
  linarith only [gc,mul_le_mul_of_nonneg_left dc pt.le]


/-- A common distance to two arbitrary radius pairs gives a record
on each circle. If the unordered radius pairs differ the number of
such records is bounded independently of their separation. -/
theorem overlap {P S U : Finset ℝ²} (sep : DistancesSeparated P)
    (sub : S ⊆ P) (inc : U ⊆ P) {o p q : ℝ²} {R W n T : ℝ}
    (hn : 0 ≤ n) (pt : 1 ≤ T) (rt : T < 2*R) (wt : T < 2*W)
    (cir : ∀ x ∈ S, dist x o=R) (alt : ∀ x ∈ U, dist x o=W)
    (top : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ n)
    (ne : R^2+dist o p^2 ≠ W^2+dist o q^2 ∨ R*dist o p ≠ W*dist o q)
    (ps : 0 < dist o p) (pq : 0 < dist o q) :
    T*((S.image (dist p) ∩ U.image (dist q)).card : ℝ) ≤ 16*(4*n+T*(1+2*T^2)) := by
  classical
  let B := ((finite_spectrum P).toFinset).filter (· ≤ T)
  have tp : 0 < T := by linarith
  have inside (z) (hz : z ∈ B) : 1 ≤ z ∧ z ≤ T := by
    obtain ⟨h,l⟩ := mem_filter.mp hz
    rw [Set.Finite.mem_toFinset] at h
    obtain ⟨a,ha,b,hb,d,rfl⟩ := h
    exact ⟨positive_gap sep ha hb d,l⟩
  have bn : (B.card : ℝ) ≤ T := by
    have h := interval B id zero_lt_one (by
      intro x hx y hy d
      have h := (mem_filter.mp hx).1
      have k := (mem_filter.mp hy).1
      rw [Set.Finite.mem_toFinset] at h k
      obtain ⟨a,ha,b,hb,_,rfl⟩ := h
      obtain ⟨z,hz,w,hw,_,rfl⟩ := k
      exact sep a b z w ha hb hz hw d) 1 T (by linarith) inside
    linarith only [h]
  have mem (x) (hx : x ∈ P) (y) (hy : y ∈ P) (d : x ≠ y) (l : dist x y ≤ T) :
      dist x y ∈ B := by
    refine mem_filter.mpr ⟨?_,l⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,d,rfl⟩
  obtain ⟨X,Y,xy,c1,l1⟩ := chart o p rfl
  obtain ⟨U₀,V,uv,c2,l2⟩ := chart o q rfl
  let F := S.image (dist p) ∩ U.image (dist q)
  have source (x) (hx : x ∈ F) : ∃ a ∈ S, ∃ b ∈ U, dist a p=x ∧ dist b q=x := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_inter.mp hx).2
    exact ⟨a,ha,b,hb,by rw [dist_comm,ea],by rw [dist_comm,eb]⟩
  choose! a ha b hb d using source
  let tag := fun x => (decide (X (a x)<0),decide (Y (a x)<0),
    decide (U₀ (b x)<0),decide (V (b x)<0))
  obtain ⟨G,subG,num,i,_,same⟩ := bucket F univ univ_nonempty tag (fun x _ => mem_univ _)
  have count : (F.card : ℝ) ≤ 16*G.card := by
    norm_num at num
    exact_mod_cast num
  let u := fun x => (X (a x)+(if X (a x)<0 then |Y (a x)| else -|Y (a x)|))/dist o p
  let v := fun x => (U₀ (b x)+(if U₀ (b x)<0 then |V (b x)| else -|V (b x)|))/dist o q
  have main := arc_pair G B a b (fun x => u x+v x) hn tp rt wt ne ps pq
    (fun z hz => ⟨zero_lt_one.trans_le (inside z hz).1,(inside z hz).2⟩)
    (fun x hx => ⟨cir _ (ha x (subG hx)),alt _ (hb x (subG hx)),d x (subG hx)⟩) (by
      intro x hx y hy lt
      have h := (same x hx).trans (same y hy).symm
      unfold tag at h
      simp only [Prod.mk.injEq,decide_eq_decide] at h
      have ax := ha x (subG hx)
      have ay := ha y (subG hy)
      have bx := hb x (subG hx)
      have by' := hb y (subG hy)
      have e : dist (a x) p < dist (a y) p := by rw [(d x (subG hx)).1,(d y (subG hy)).1]; exact lt
      have f : dist (b x) q < dist (b y) q := by rw [(d x (subG hx)).2,(d y (subG hy)).2]; exact lt
      have r : dist (a x) (a y) ≤ u y-u x ∧ u y-u x ≤ 2*n :=
        circle_order ps hn xy c1 l1 _ _ (cir _ ax) (cir _ ay) (top _ (sub ax) _ (sub ay)) h.1 h.2.1 e
      have t : dist (b x) (b y) ≤ v y-v x ∧ v y-v x ≤ 2*n :=
        circle_order pq hn uv c2 l2 _ _ (alt _ bx) (alt _ by') (top _ (inc bx) _ (inc by')) h.2.2.1 h.2.2.2 f
      have ra := dist_nonneg.trans r.1
      have rb := dist_nonneg.trans t.1
      refine ⟨by linarith only [ra,rb],by linarith only [r.2,t.2],?_⟩
      intro step
      exact ⟨mem _ (sub ax) _ (sub ay) (fun j => e.ne (by rw [j])) (by linarith only [step,r.1,rb]),
        mem _ (inc bx) _ (inc by') (fun j => f.ne (by rw [j])) (by linarith only [step,t.1,ra])⟩)
  change T*(F.card : ℝ) ≤ _
  linarith only [main,mul_le_mul_of_nonneg_left count tp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) bn 2) tp.le]


lemma translate_cost {n m F G : ℕ} {a : ℝ}
    (pa : 0 < a) (size : (n:ℝ)=a^600) (mass : a^575 ≤ (m:ℝ))
    (c : m^3*F ≤ (2*n)^3*G) : (F:ℝ) ≤ 8*a^75*G := by
  have cr : (m:ℝ)^3*F ≤ (2*(n:ℝ))^3*G := by exact_mod_cast c
  have eq : 2*(n:ℝ)=2*a^25*a^575 := by rw [size,mul_assoc,←pow_add]
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos pa 575) 3)
  calc
    _ ≤ (m:ℝ)^3*F := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) mass 3)
      (Nat.cast_nonneg _)
    _ ≤ (2*(n:ℝ))^3*G := cr
    _ = _ := by
      rw [eq,mul_pow,mul_pow,show 75=25*3 by decide,pow_mul a 25 3,
        show (2:ℝ)^3=8 by norm_num]
      ac_rfl

lemma overlap_cost {a F : ℝ} (ha : 1 ≤ a)
    (h : a^200*F ≤ 16*(4*a^600+a^200*(1+2*(a^200)^2))) :
    F ≤ 112*a^400 := by
  have pa := zero_lt_one.trans_le ha
  have sq : (a^200)^2=a^400 := (pow_mul a 200 2).symm
  have e : a^600=a^200*a^400 := pow_add a 200 400
  have ge : 1 ≤ a^400 := one_le_pow₀ ha
  rw [sq,e] at h
  apply le_of_mul_le_mul_left _ (pow_pos pa 200)
  linarith only [h,mul_le_mul_of_nonneg_left ge (pow_pos pa 200).le]

lemma overlap_bound {P S U : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (inc : U ⊆ P) (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o p q : ℝ²} {R W a : ℝ} (base : 10^10 ≤ a) (size : (P.card:ℝ)=a^600)
    (rt : a^200 < 2*R) (wt : a^200 < 2*W)
    (cir : ∀ x ∈ S, dist x o=R) (alt : ∀ x ∈ U, dist x o=W)
    (ne : R^2+dist o p^2 ≠ W^2+dist o q^2 ∨ R*dist o p ≠ W*dist o q)
    (ps : 0 < dist o p) (pq : 0 < dist o q) :
    ((S.image (dist p) ∩ U.image (dist q)).card:ℝ) ≤ 112*a^400 := by
  have ha : 1 ≤ a := by linarith only [base]
  have pa := zero_lt_one.trans_le ha
  have top (x) (hx : x ∈ P) (y) (hy : y ∈ P) : dist x y ≤ a^600 :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded hx hy).trans (by linarith only [bad,size])
  exact overlap_cost ha (overlap sep sub inc (pow_pos pa 600).le
    (one_le_pow₀ ha) rt wt cir alt top ne ps pq)


lemma pinned_core {P S U : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (inc : U ⊆ P) (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o : ℝ²} {R W a : ℝ} (base : 10^10 ≤ a) (size : (P.card:ℝ)=a^600)
    (rt : a^200 < 2*R) (wt : a^200 < 2*W)
    (cir : ∀ x ∈ S, dist x o=R) (alt : ∀ x ∈ U, dist x o=W)
    (ms : a^575 ≤ (S.card:ℝ))
    (F : Finset ℝ) (left : ∀ d ∈ F, ∃ x ∈ S, ∃ y ∈ S, dist x y=d)
    {p : ℝ²} (pos : 0 < dist o p) (ne : dist o p ≠ W ∨ R ≠ W) (right : F ⊆ U.image (dist p)) :
    (F.card:ℝ) ≤ 896*a^475 := by
  classical
  have pa : 0 < a := by linarith only [base]
  rcases F.eq_empty_or_nonempty with h|non
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have pr : 0 < R := by linarith only [rt,pow_pos pa 200]
  obtain ⟨q,eq,hu⟩ := E100Group.circle_translate sep sub bad pr cir non left
  have diff : R^2+dist o q^2 ≠ W^2+dist o p^2 ∨ R*dist o q ≠ W*dist o p := by
    by_contra! h
    rw [eq] at h
    have e : dist o p=W := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [h.1,h.2]
    rcases ne with d|d
    · exact d e
    rw [e] at h
    apply d
    apply (sq_eq_sq₀ pr.le (show 0 ≤ W by rw [←e]; exact pos.le)).mp
    linarith only [h.1]
  have h := overlap_bound sep sub inc bad base size rt wt cir alt diff
    (by rw [eq]; exact pr) pos
  have sub' : F ∩ S.image (dist q) ⊆ S.image (dist q) ∩ U.image (dist p) :=
    fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,right (mem_inter.mp hx).1⟩
  calc
    _ ≤ 8*a^75*((F ∩ S.image (dist q)).card:ℝ) := translate_cost pa size ms hu
    _ ≤ 8*a^75*(112*a^400) := mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (card_le_card sub')).trans h) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm,←pow_add,show (8:ℝ)*112=896 by norm_num]

theorem pinned_list {P S U : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (inc : U ⊆ P) (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o : ℝ²} {R W a : ℝ} (base : 10^10 ≤ a) (size : (P.card:ℝ)=a^600)
    (rt : a^200 < 2*R) (wt : a^200 < 2*W)
    (cir : ∀ x ∈ S, dist x o=R) (alt : ∀ x ∈ U, dist x o=W)
    (ms : a^575 ≤ (S.card:ℝ)) (mu : a^575 ≤ (U.card:ℝ))
    (F : Finset ℝ) (left : ∀ d ∈ F, ∃ x ∈ S, ∃ y ∈ S, dist x y=d)
    {p : ℝ²} (pos : 0 < dist o p) (ne : dist o p ≠ W) (right : F ⊆ U.image (dist p)) :
    (F.card:ℝ) ≤ a^551 := by
  have ha : 1 ≤ a := by linarith only [base]
  have h := pinned_core sep sub inc bad base size rt wt cir alt ms F left pos (Or.inl ne) right
  calc
    _ ≤ 896*a^475 := h
    _ ≤ a*a^550 := mul_le_mul (by linarith only [base])
      (pow_le_pow_right₀ ha (by decide)) (by positivity) (zero_le_one.trans ha)
    _ = _ := by rw [mul_comm,←pow_succ]

theorem both_lists {P S U : Finset ℝ²} (sep : DistancesSeparated P) (sub : S ⊆ P)
    (inc : U ⊆ P) (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {o : ℝ²} {R W a : ℝ} (base : 10^10 ≤ a) (size : (P.card:ℝ)=a^600)
    (rt : a^200 < 2*R) (wt : a^200 < 2*W)
    (cir : ∀ x ∈ S, dist x o=R) (alt : ∀ x ∈ U, dist x o=W)
    (ms : a^575 ≤ (S.card:ℝ)) (mu : a^575 ≤ (U.card:ℝ))
    (F : Finset ℝ) (left : ∀ d ∈ F, ∃ x ∈ S, ∃ y ∈ S, dist x y=d)
    (ne : R ≠ W) (right : ∀ d ∈ F, ∃ x ∈ U, ∃ y ∈ U, dist x y=d) :
    (F.card:ℝ) ≤ a^551 := by
  classical
  have pa : 0 < a := by linarith only [base]
  rcases F.eq_empty_or_nonempty with h|non
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have pr : 0 < R := by linarith only [rt,pow_pos pa 200]
  obtain ⟨p,eq,hp⟩ := E100Group.circle_translate sep sub bad pr cir non left
  have h := pinned_core sep inc sub bad base size wt rt alt cir mu (F ∩ S.image (dist p))
    (fun d hd => right d (mem_inter.mp hd).1) (p:=p) (by rw [eq]; exact pr)
    (Or.inr ne.symm) inter_subset_right
  calc
    _ ≤ 8*a^75*((F ∩ S.image (dist p)).card:ℝ) := translate_cost pa size ms hp
    _ ≤ 8*a^75*(896*a^475) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 7168*a^550 := by
      rw [mul_mul_mul_comm,←pow_add,show (8:ℝ)*896=7168 by norm_num]
    _ ≤ a*a^550 := mul_le_mul_of_nonneg_right (by linarith only [base]) (by positivity)
    _ = _ := by rw [mul_comm,←pow_succ]

end E100Single
namespace E100Mass

/-- Subtract the overlaps of a family of lists and one extra list. -/
lemma incidence {α : Type*} (I : Finset α) (L : α → Finset ℝ) (F X : Finset ℝ)
    {B : ℝ} (b : 0 ≤ B) (sub : ∀ r ∈ I, L r ⊆ F) (xs : X ⊆ F)
    (cross : ∀ r ∈ I, ((L r ∩ X).card : ℝ) ≤ B)
    (pair : ∀ r ∈ I, ∀ w ∈ I, r ≠ w → ((L r ∩ L w).card : ℝ) ≤ B) :
    (∑ r ∈ I, ((L r).card:ℝ)) + X.card ≤ F.card+I.card*(I.card+1:ℝ)*B := by
  classical
  induction I using Finset.induction_on generalizing F with
  | empty =>
    have h : (X.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card xs
    simpa using h
  | @insert r I hr ih =>
    have rs := mem_insert_self r I
    have mem (x) (hx : x ∈ I) : x ∈ insert r I := mem_insert_of_mem hx
    have ss := sub r rs
    have ol : (((I.biUnion L) ∩ L r).card : ℝ) ≤ I.card*B := by
      have inc : (I.biUnion L) ∩ L r ⊆ I.biUnion (fun i => L i ∩ L r) := by
        intro z hz
        obtain ⟨o,oz⟩ := mem_inter.mp hz
        obtain ⟨i,hi,ui⟩ := mem_biUnion.mp o
        exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨ui,oz⟩⟩
      have m := (card_le_card inc).trans card_biUnion_le
      have c : (((I.biUnion L) ∩ L r).card : ℝ) ≤ ∑ i ∈ I, ((L i ∩ L r).card:ℝ) := by
        exact_mod_cast m
      refine c.trans ((sum_le_sum (g:=fun _ => B) ?_).trans (by simp))
      intro i hi
      exact pair i (mem i hi) r rs (by rintro rfl; contradiction)
    let A := (I.biUnion L) ∪ X
    have subA : A ⊆ F := union_subset (biUnion_subset.mpr fun i h => sub i (mem i h)) xs
    have arg := ih (F:=A) (fun i hi => fun z hz => mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i,hi,hz⟩))) subset_union_right
      (fun i h => cross i (mem _ h)) (fun i h j k => pair i (mem _ h) j (mem _ k))
    have vs : (A ∩ L r).card ≤ (I.biUnion L ∩ L r).card+(L r ∩ X).card := by
      rw [inter_comm (L r) X]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro z hz
      obtain ⟨u,v⟩ := mem_inter.mp hz
      exact mem_union.mpr ((mem_union.mp u).imp (fun h => mem_inter.mpr ⟨h,v⟩)
        (fun h => mem_inter.mpr ⟨h,v⟩))
    have v : ((A ∩ L r).card:ℝ) ≤ ((I.biUnion L ∩ L r).card:ℝ)+(L r ∩ X).card := by exact_mod_cast vs
    have u : ((A ∪ L r).card:ℝ) ≤ F.card := by exact_mod_cast card_le_card (union_subset subA ss)
    have q : ((A ∪ L r).card:ℝ)+(A ∩ L r).card = (A.card:ℝ)+(L r).card := by
      exact_mod_cast card_union_add_card_inter A (L r)
    rw [sum_insert hr,card_insert_of_notMem hr,Nat.cast_add,Nat.cast_one]
    nlinarith only [v,u,q,ol,cross r rs,arg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) b,b]
end E100Mass

namespace E100Mass

lemma spectrum_room (I : Finset ℝ) (L : ℝ → Finset ℝ) (F X : Finset ℝ)
    (m : ℝ → ℕ) {a : ℝ} (base : 10^10 ≤ a)
    (cols : (I.card:ℝ) ≤ 10*a^12)
    (full : (∑ r ∈ I, (m r:ℝ)) = a^600)
    (cap : (F.card:ℝ) ≤ a^600)
    (mass : ∀ r ∈ I, (m r:ℝ) ≤ (L r).card+a^575)
    (sub : ∀ r ∈ I, L r ⊆ F) (xs : X ⊆ F)
    (cross : ∀ r ∈ I, ((L r ∩ X).card : ℝ) ≤ a^551)
    (pair : ∀ r ∈ I, ∀ w ∈ I, r ≠ w → ((L r ∩ L w).card : ℝ) ≤ a^551) :
    2*(X.card:ℝ) < a^588 := by
  have pa : 1 ≤ a := by linarith
  have h := incidence I L F X (by positivity : 0 ≤ a^551) sub xs cross pair
  have big := sum_le_sum mass
  rw [full,sum_add_distrib,sum_const,nsmul_eq_mul] at big
  have up : (I.card:ℝ)+1 ≤ 11*a^12 := by linarith [one_le_pow₀ pa (n:=12)]
  have r : (I.card:ℝ)*(I.card+1:ℝ)*a^551 ≤ 110*a^575 := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul cols up (by positivity) (by positivity))
      (show 0 ≤ a^551 by positivity))
    exact le_of_eq (by ring)
  have v : (I.card:ℝ)*a^575 ≤ 10*a^587 := by
    apply le_trans (mul_le_mul_of_nonneg_right cols (show 0 ≤ a^575 by positivity))
    exact le_of_eq (by ring)
  have z : 240*a^587 < a^588 := by
    rw [show 588=587+1 by rfl,pow_succ,mul_comm (240:ℝ)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith only [pow_le_pow_right₀ pa (show 575 ≤ 587 by decide),v,r,h,big,z,cap]

lemma all_on_circle {P S : Finset ℝ²} (s : DistancesSeparated P) (sub : S ⊆ P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) {o : ℝ²} {R a : ℝ}
    (base : 10^10 ≤ a) (size : (P.card : ℝ)=a^600) (many : a^588 ≤ (S.card : ℝ))
    (circ : ∀ x ∈ S, dist x o=R)
    (p : ℝ²) (hp : p ∈ P) (ne : p ≠ o) : dist p o = R := by
  classical
  by_contra diff
  have pa : 1 ≤ a := by linarith
  have ms := (pow_le_pow_right₀ pa (show 575 ≤ 588 by decide)).trans many
  have rt := E100Group.big_radius s sub bad base size ms circ
  have pos := dist_pos.mpr (Ne.symm ne)
  have ne' : dist o p ≠ R := by rwa [dist_comm]
  let I := P.image (dist o)
  let B := fun r => P.filter (fun x => dist o x=r)
  let L := fun r => if a^575 ≤ ((B r).card:ℝ) then
      ((B r) ×ˢ (B r)).image (fun e => dist e.1 e.2) else ∅
  have bs (r) : B r ⊆ P := filter_subset _ _
  have alt (r) : ∀ x ∈ B r, dist x o=r := by
    intro x hx
    rw [dist_comm]
    exact (mem_filter.mp hx).2
  have get (r) (d) (hd : d ∈ L r) : ∃ x ∈ B r, ∃ y ∈ B r, dist x y=d := by
    unfold L at hd
    split at hd
    · obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hd
      exact ⟨x,(mem_product.mp h).1,y,(mem_product.mp h).2,rfl⟩
    · exact False.elim (notMem_empty _ hd)
  have mass (r) (_ : r ∈ I) : ((B r).card:ℝ) ≤ (L r).card+a^575 := by
    by_cases m : a^575 ≤ ((B r).card:ℝ)
    · have wr := E100Group.big_radius s (bs r) bad base size m (alt r)
      have w := E100Group.internal_chords s (bs r) bad (R:=r)
        (by linarith only [wr,show 0 < a^200 by positivity]) (alt r) (F:=L r) (by
          intro x hx y hy _
          dsimp only [L]
          rw [if_pos m]
          exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
      have sqr : Real.sqrt P.card = a^300 := by
        rw [size,show a^600=(a^300)^2 by ring,Real.sqrt_sq (by positivity)]
      rw [sqr] at w
      have high : 18*a^300 ≤ a^301 := by
        rw [show 301=300+1 by rfl,pow_succ,mul_comm (18:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith only [w,high,pow_le_pow_right₀ pa (show 301 ≤ 575 by decide)]
    · linarith [Nat.cast_nonneg (α:=ℝ) (L r).card]
  obtain ⟨F,small,allF,_⟩ := distance_records s bad
  let X := S.image (dist p)
  have xbig : (S.card:ℝ) ≤ 2*(X.card:ℝ) := by
    exact_mod_cast circle_list circ pos
  apply (many.trans xbig).not_gt
  refine spectrum_room I L F X (fun r => (B r).card) base
    (E100Group.radius_scarcity s sub bad base size many circ) ?_ ?_ mass ?_ ?_ ?_ ?_
  · rw [←size,← Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=P) (t:=I) (fun x hx => show dist o x ∈ I from mem_image_of_mem _ hx)).symm
  · rw [←size]; exact_mod_cast small
  · intro r _ d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := get r d hd
    exact allF _ (bs _ hx) _ (bs _ hy)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact allF _ hp _ (sub hx)
  · intro r _
    by_cases m : a^575 ≤ ((B r).card:ℝ)
    · exact E100Single.pinned_list s (bs r) sub bad base size
        (E100Group.big_radius s (bs r) bad base size m (alt r)) rt (alt r) circ m ms _
        (fun d h => get r d (mem_inter.mp h).1) pos ne' inter_subset_right
    · simp only [L,if_neg m,empty_inter,card_empty,Nat.cast_zero]; positivity
  · intro r _ w _ neq
    by_cases m : a^575 ≤ ((B r).card:ℝ)
    · by_cases u : a^575 ≤ ((B w).card:ℝ)
      · exact E100Single.both_lists s (bs r) (bs w) bad base size
          (E100Group.big_radius s (bs r) bad base size m (alt r))
          (E100Group.big_radius s (bs w) bad base size u (alt w))
          (alt r) (alt w) m u _ (fun d h => get r d (mem_inter.mp h).1) neq
          (fun d h => get w d (mem_inter.mp h).2)
      · simp only [L,if_neg u,inter_empty,card_empty,Nat.cast_zero]; positivity
    · simp only [L,if_neg m,empty_inter,card_empty,Nat.cast_zero]; positivity
end E100Mass

namespace E100Mass
/-- At all radii, in all counterexamples beyond the explicit threshold,
the number on one circle is strictly less than n to the power 49/50. -/
theorem circle_power {P S : Finset ℝ²} (s : DistancesSeparated P)
    (large : 10^6000 ≤ P.card) (bad : diam (P : Set ℝ²) < (P.card:ℝ)-1)
    (sub : S ⊆ P) {o : ℝ²} {R : ℝ} (circ : ∀ x ∈ S, dist x o=R) :
    S.card^50 < P.card^49 := by
  let a := (P.card:ℝ) ^ ((600:ℝ)⁻¹)
  have pa : 0 ≤ a := by positivity
  have size : (P.card:ℝ)=a^600 := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_inv_natCast_pow
      (x:=(P.card:ℝ)) (Nat.cast_nonneg _) (show (600:ℕ) ≠ 0 by decide)).symm
  have base : 10^10 ≤ a := by
    by_contra! sm
    have h := pow_lt_pow_left₀ sm pa (show 600 ≠ (0:ℕ) by decide)
    rw [←pow_mul,show 10*600=6000 by rfl,←size] at h
    exact h.not_ge (by exact_mod_cast large)
  by_contra! fail
  have k : (P.card:ℝ)^49 ≤ (S.card:ℝ)^50 := by exact_mod_cast fail
  have many : a^588 ≤ (S.card:ℝ) := by
    by_contra! sm
    have h := pow_lt_pow_left₀ sm (Nat.cast_nonneg _) (show 50 ≠ (0:ℕ) by decide)
    rw [size,←pow_mul] at k
    rw [←pow_mul] at h
    exact h.not_ge k
  apply bad.not_ge
  have big : 10^10 ≤ P.card := le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 6000)) large
  exact E100Single.single_circle s big (o:=o) (R:=R) (fun p hp =>
    or_iff_not_imp_left.mpr (all_on_circle s sub bad base size many circ p hp))
end E100Mass


namespace E100Ref
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100 E100Proj

lemma mirror_close_edges {P : Finset ℝ²} (s : DistancesSeparated P)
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

lemma mirror_det_core {x y u v c d : ℝ}
    (h : (x+u)*c+(y+v)*d=0)
    (e : 2*((u-x)*c+(v-y)*d)=c^2+d^2) (non : c^2+d^2 ≠ 0) :
    4*(x*v-y*u)=(x+u)*d-(y+v)*c := by
  apply mul_right_cancel₀ non
  linear_combination ((x+u)*d-(y+v)*c)*e+2*(c*(v-y)-d*(u-x))*h

/-- For two distinct nearby displacements, reflecting the second edge
places the midpoint of the first on the perpendicular bisector of their
difference through the center. -/
lemma mirror_det {P : Finset ℝ²} (s : DistancesSeparated P)
    {o : ℝ²} (central : ∀ x ∈ P, o+o-x ∈ P)
    {p q a b : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : q-p ≠ b-a) (small : dist (q-p) (b-a)<1) :
    4*((p 0-o 0)*(q 1-o 1)-(p 1-o 1)*(q 0-o 0))^2 ≤ (max (dist p o) (dist q o))^2 := by
  let c := (q-p) 0-(b-a) 0
  let d := (q-p) 1-(b-a) 1
  obtain ⟨len,_,first⟩ := mirror_close_edges s hp hq ha hb small
  have swap : (o+o-a)-(o+o-b)=b-a := by abel
  have second := (mirror_close_edges s hp hq (central b hb) (central a ha)
    (by rw [swap]; exact small)).2.2
  rw [swap] at second
  simp only [PiLp.sub_apply,PiLp.add_apply] at first second
  have bc : ((p 0-o 0)+(q 0-o 0))*c+((p 1-o 1)+(q 1-o 1))*d=0 := by
    unfold c d
    simp only [PiLp.sub_apply]
    linarith only [first,second]
  have diff : 2*(((q 0-o 0)-(p 0-o 0))*c+((q 1-o 1)-(p 1-o 1))*d)=c^2+d^2 := by
    have e := congrArg (fun t : ℝ => t^2) len
    rw [sqdist,sqdist] at e
    unfold c d
    simp only [PiLp.sub_apply]
    linear_combination e
  have nz : c^2+d^2 ≠ 0 := by
    have h := (sq_pos_of_pos (dist_pos.mpr ne)).ne'
    rw [sqdist] at h
    exact h
  have eq := mirror_det_core bc diff nz
  have tiny : c^2+d^2 ≤ 1 := by
    have h := pow_le_pow_left₀ dist_nonneg small.le 2
    rw [sqdist,one_pow] at h
    exact h
  let t := max (dist p o) (dist q o)
  have l := pow_le_pow_left₀ dist_nonneg (le_max_left (dist p o) (dist q o)) 2
  have r := pow_le_pow_left₀ dist_nonneg (le_max_right (dist p o) (dist q o)) 2
  rw [sqdist] at l r
  let x := (p 0-o 0)+(q 0-o 0)
  let y := (p 1-o 1)+(q 1-o 1)
  have side : x^2+y^2 ≤ 4*t^2 := by
    unfold x y t
    linarith only [l,r,sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1)]
  have bound : (x*d-y*c)^2 ≤ 4*t^2 := by
    linarith only [mul_le_mul_of_nonneg_left tiny (add_nonneg (sq_nonneg x) (sq_nonneg y)),
      side,sq_nonneg (x*c+y*d)]
  change _ = x*d-y*c at eq
  rw [←eq] at bound
  unfold t at bound
  linarith only [bound]

lemma axis_strip {o x : ℝ²} (ne : x ≠ o) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ y : ℝ², 4*((x 0-o 0)*(y 1-o 1)-(x 1-o 1)*(y 0-o 0))^2 ≤ dist x o^2 →
      |Y y| ≤ 1/2 := by
  let a := x 0-o 0
  let b := x 1-o 1
  let r := dist x o
  have pr : 0 < r := dist_pos.mpr ne
  have e : r^2=a^2+b^2 := sqdist x o
  refine ⟨fun y => (a*(y 0-o 0)+b*(y 1-o 1))/r,
    fun y => (a*(y 1-o 1)-b*(y 0-o 0))/r,?_,?_⟩
  · intro p q
    rw [sqdist]
    field_simp
    linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*e
  intro y h
  change 4*(a*(y 1-o 1)-b*(y 0-o 0))^2 ≤ r^2 at h
  rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),sq_abs,div_pow,
    div_le_iff₀ (by positivity)]
  linarith only [h]

lemma up_not_rev {x y : ℝ²} (h : (x 1 < y 1 ∨ x 1 = y 1 ∧ x 0 < y 0)) : ¬(y 1 < x 1 ∨ y 1 = x 1 ∧ y 0 < x 0) := by
  rintro (a|a) <;> rcases h with h|h <;> linarith

/-- Collect up-oriented edges by their farther endpoint. The other
endpoint belongs to a strip of width one through that endpoint and o. -/
lemma central_cover {P : Finset ℝ²} (o : ℝ²) {L : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L) :
    ∃ C : Finset (ℝ² × ℝ²), C.card ≤ P.card*L ∧
      ∀ p ∈ P, ∀ q ∈ P, (p 1 < q 1 ∨ p 1 = q 1 ∧ p 0 < q 0) →
      4*((p 0-o 0)*(q 1-o 1)-(p 1-o 1)*(q 0-o 0))^2 ≤
        (max (dist p o) (dist q o))^2 → (p,q) ∈ C := by
  classical
  let close := fun e : ℝ² × ℝ² => e.1 ≠ o ∧
    4*((e.1 0-o 0)*(e.2 1-o 1)-(e.1 1-o 1)*(e.2 0-o 0))^2 ≤ dist e.1 o^2
  let B := (P ×ˢ P).filter close
  let orient := fun e : ℝ² × ℝ² => if (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) then e else (e.2,e.1)
  refine ⟨B.image orient,card_image_le.trans ?_,?_⟩
  · rw [mul_comm]
    apply card_le_mul_card_image_of_maps_to
      (fun e (he : e ∈ B) => (mem_product.mp (mem_filter.mp he).1).1)
    intro x _
    let T := B.filter (fun e => e.1=x)
    change T.card ≤ L
    rcases T.eq_empty_or_nonempty with eq|⟨w,hw⟩
    · rw [eq,card_empty]; exact Nat.zero_le _
    have ne : x ≠ o := by
      rw [←(mem_filter.mp hw).2]
      exact (mem_filter.mp (mem_filter.mp hw).1).2.1
    obtain ⟨X,Y,xy,bound⟩ := axis_strip ne
    have inj : Set.InjOn Prod.snd (T : Set (ℝ² × ℝ²)) := by
      intro p hp q hq eq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
    rw [←card_image_of_injOn inj]
    apply strip X Y xy
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    apply bound
    rw [←(mem_filter.mp hp).2]
    exact (mem_filter.mp (mem_filter.mp hp).1).2.2
  intro p hp q hq dir det
  have pn : p ≠ q := by intro eq; simp [eq] at dir
  have top : 0 < max (dist p o) (dist q o) := by
    have t := dist_triangle p o q
    rw [dist_comm o q] at t
    linarith only [t,dist_pos.mpr pn,le_max_left (dist p o) (dist q o),
      le_max_right (dist p o) (dist q o)]
  rcases le_total (dist q o) (dist p o) with h|h
  · rw [max_eq_left h] at top det
    refine mem_image.mpr ⟨(p,q),mem_filter.mpr
      ⟨mem_product.mpr ⟨hp,hq⟩,dist_pos.mp top,det⟩,?_⟩
    exact if_pos dir
  rw [max_eq_right h] at top det
  refine mem_image.mpr ⟨(q,p),mem_filter.mpr
    ⟨mem_product.mpr ⟨hq,hp⟩,dist_pos.mp top,?_⟩,?_⟩
  · change 4*((q 0-o 0)*(p 1-o 1)-(q 1-o 1)*(p 0-o 0))^2 ≤ dist q o^2
    linarith only [det]
  exact if_neg (up_not_rev dir)

/-- Every edge of a nonconstant group lies near the line through the
center and its farther endpoint. Every edge of a constant group of size
at least three has an equal-displacement alternative beyond its central
mate. Counting all edges retains the full factor b+1. -/
theorem central_bound {P : Finset ℝ²} (s : DistancesSeparated P)
    {o : ℝ²} (central : ∀ x ∈ P, o+o-x ∈ P)
    {U : Finset (ℝ² × ℝ²)}
    (extra : ∀ e ∈ P ×ˢ P, (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) → ∀ f ∈ P ×ˢ P, (f.1 1 < f.2 1 ∨ f.1 1 = f.2 1 ∧ f.1 0 < f.2 0) →
      f ≠ e → f ≠ (o+o-e.2,o+o-e.1) → f.2-f.1=e.2-e.1 → e ∈ U)
    {L : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L)
    {b : ℕ} (big : 2 ≤ b) {G : Finset (Finset (ℝ² × ℝ²))}
    (g : ((∀ T ∈ G, (∀ e ∈ T, e ∈ P ×ˢ P ∧ (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) ∧ T.card = b+1 ∧ (∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)) ∧
      ∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U)) : (b+1)*G.card ≤ U.card+P.card*L := by
  classical
  obtain ⟨C,cap,cover⟩ := central_cover o strip
  have contained : G.biUnion id ⊆ U ∪ C := by
    intro e he
    obtain ⟨T,hT,et⟩ := mem_biUnion.mp he
    change e ∈ T at et
    obtain ⟨inside,cnt,cl⟩ := g.1 T hT
    obtain ⟨hp,dir⟩ := inside e et
    obtain ⟨px,py⟩ := mem_product.mp hp
    by_cases equal : ∀ f ∈ T, f.2-f.1=e.2-e.1
    · apply mem_union_left
      by_contra miss
      have two : T.card ≤ 2 := by
        refine le_trans ?_ (card_le_two (a:=e) (b:=(o+o-e.2,o+o-e.1)))
        apply card_le_card
        intro f hf
        obtain ⟨u,v⟩ := inside f hf
        by_cases eq : f=e
        · rw [eq]; exact mem_insert_self _ _
        by_cases mate : f=(o+o-e.2,o+o-e.1)
        · exact mem_insert_of_mem (mem_singleton.mpr mate)
        exact (miss (extra e hp dir f u v eq mate (equal f hf))).elim
      omega
    push Not at equal
    obtain ⟨f,hf,n⟩ := equal
    obtain ⟨fa,fb⟩ := mem_product.mp (inside f hf).1
    exact mem_union_right _ (cover _ px _ py dir
      (mirror_det s central px py fa fb n.symm (cl e et f hf)))
  have cnt : (G.biUnion id).card = (b+1)*G.card := by
    rw [card_biUnion]
    · simp only [id_eq]
      rw [sum_congr rfl (g:=fun _ => b+1) (fun T hT => (g.1 T hT).2.1),
        sum_const,smul_eq_mul,mul_comm]
    intro T hT V hV ne
    exact g.2 T hT V hV ne
  exact cnt.symm.le.trans ((card_le_card contained).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left cap U.card)))

theorem central_triples {P : Finset ℝ²} (s : DistancesSeparated P)
    (top : diam (P : Set ℝ²) ≤ (P.card:ℝ))
    (few : 5*{d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ P.card)
    {o : ℝ²} (central : ∀ x ∈ P, o+o-x ∈ P)
    {U : Finset (ℝ² × ℝ²)}
    (extra : ∀ e ∈ P ×ˢ P, (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) → ∀ f ∈ P ×ˢ P, (f.1 1 < f.2 1 ∨ f.1 1 = f.2 1 ∧ f.1 0 < f.2 0) →
      f ≠ e → f ≠ (o+o-e.2,o+o-e.1) → f.2-f.1=e.2-e.1 → e ∈ U)
    {L : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L) :
    (P.card : ℝ)^2/1800-P.card/2 ≤ U.card+(P.card:ℝ)*L := by
  obtain ⟨G,g,rich⟩ := triples P s top few
  have ct : (3:ℝ)*G.card ≤ U.card+(P.card:ℝ)*L := by
    exact_mod_cast central_bound s central extra strip le_rfl g
  linarith only [ct,rich]

/-- In the sparse regime with large minimum spacing, quadratically many
up-oriented edges have a copy other than their central mate. -/
theorem extra_edges {P : Finset ℝ²} (s : DistancesSeparated P)
    (top : diam (P : Set ℝ²) ≤ (P.card:ℝ))
    (few : 5*{d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ P.card)
    {o : ℝ²} (central : ∀ x ∈ P, o+o-x ∈ P)
    (large : 10000 ≤ P.card)
    (spacing : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 10001 ≤ dist p q) :
    P.card^2 ≤ 3600*((P ×ˢ P).filter (fun e => (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) ∧
      ∃ f ∈ P ×ˢ P, (f.1 1 < f.2 1 ∨ f.1 1 = f.2 1 ∧ f.1 0 < f.2 0) ∧ f ≠ e ∧ f ≠ (o+o-e.2,o+o-e.1) ∧ f.2-f.1=e.2-e.1)).card := by
  classical
  let U := (P ×ˢ P).filter (fun e => (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) ∧
      ∃ f ∈ P ×ˢ P, (f.1 1 < f.2 1 ∨ f.1 1 = f.2 1 ∧ f.1 0 < f.2 0) ∧ f ≠ e ∧ f ≠ (o+o-e.2,o+o-e.1) ∧ f.2-f.1=e.2-e.1)
  let L := P.card/5000
  have strip (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
      (S) (sub : S ⊆ P) (thin : ∀ y ∈ S, |Y y| ≤ 1/2) : S.card ≤ L := by
    have low : 10000*(S.card:ℝ) ≤ (P.card:ℝ)+10000 := by
      refine pack S X (by norm_num) (by positivity) ?_ ?_
      · intro p hp q hq ne
        have w : |Y p-Y q| ≤ 1 := (abs_sub _ _).trans
          (by linarith only [thin p hp,thin q hq])
        rw [←sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 10000) (abs_nonneg _),sq_abs]
        have a := pow_le_pow_left₀ (abs_nonneg _) w 2
        rw [sq_abs] at a
        have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10001)
          (spacing p (sub hp) q (sub hq) ne) 2
        linarith only [a,b,xy p q]
      intro p hp q hq
      refine le_trans ?_ ((dist_le_diam_of_mem P.finite_toSet.isBounded
        (sub hp) (sub hq)).trans top)
      rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,xy]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have t : 10000*S.card ≤ P.card+10000 := by exact_mod_cast low
    unfold L
    omega
  have out := central_triples s top few central (U:=U)
    (fun e he h f hf hf' a b c => mem_filter.mpr ⟨he,h,f,hf,hf',a,b,c⟩) strip
  have ll : (5000:ℝ)*L ≤ P.card := by
    exact_mod_cast (show 5000*L ≤ P.card by unfold L; omega)
  have ss : (10000:ℝ) ≤ P.card := by exact_mod_cast large
  have hit : (P.card:ℝ)^2 ≤ 3600*U.card := by
    linarith only [out,mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg P.card),
      mul_le_mul_of_nonneg_left ss (Nat.cast_nonneg P.card),sq_nonneg (P.card:ℝ)]
  exact_mod_cast hit

end E100Ref

namespace E100Sym
open scoped Pointwise Classical

lemma mates_mem {A : Finset ℝ²} {s x : ℝ²} :
    x ∈ (A.filter (fun ρ => s-ρ ∈ A)) ↔ x ∈ A ∧ s-x ∈ A := mem_filter

lemma starts_mem {A : Finset ℝ²} {v x : ℝ²} :
    x ∈ (A.filter (fun ρ => ρ+v ∈ A)) ↔ x ∈ A ∧ x+v ∈ A := mem_filter

lemma mates_card (A : Finset ℝ²) (s : ℝ²) :
    ((A.filter (fun ρ => s-ρ ∈ A))).card = ((A ×ˢ A).filter (fun p => p.1+p.2=s)).card := by
  let E := (A ×ˢ A).filter (fun p => p.1+p.2=s)
  have e : (A.filter (fun ρ => s-ρ ∈ A))=E.image Prod.fst := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,b⟩ := mates_mem.mp hx
      exact mem_image.mpr ⟨(x,s-x),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,add_sub_cancel _ _⟩,rfl⟩
    intro hx
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨k,f⟩ := mem_filter.mp h
    change x+y=s at f
    rw [←f]
    exact mates_mem.mpr ⟨(mem_product.mp k).1,by simpa using (mem_product.mp k).2⟩
  rw [e]
  refine card_image_of_injOn ?_
  intro p hp q hq eq
  have t := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  rw [eq] at t
  exact Prod.ext eq (add_left_cancel t)

lemma starts_card (A : Finset ℝ²) (v : ℝ²) :
    ((A.filter (fun ρ => ρ+v ∈ A))).card = ((A ×ˢ A).filter (fun p => p.1-p.2=v)).card := by
  let E := (A ×ˢ A).filter (fun p => p.1-p.2=v)
  have e : (A.filter (fun ρ => ρ+v ∈ A))=E.image Prod.snd := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,b⟩ := starts_mem.mp hx
      exact mem_image.mpr ⟨(x+v,x),mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,add_sub_cancel_left _ _⟩,rfl⟩
    intro hx
    obtain ⟨⟨y,x⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨k,f⟩ := mem_filter.mp h
    change y-x=v at f
    rw [←f]
    exact starts_mem.mpr ⟨(mem_product.mp k).2,by simpa using (mem_product.mp k).1⟩
  rw [e]
  refine card_image_of_injOn ?_
  intro p hp q hq eq
  have t := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  rw [eq] at t
  exact Prod.ext (sub_left_inj.mp t) eq

lemma starts_card' (A : Finset ℝ²) (v : ℝ²) :
    ((A.filter (fun ρ => ρ+v ∈ A))).card = ((A ×ˢ A).filter (fun p => p.2-p.1=v)).card := by
  rw [starts_card]
  exact card_equiv (Equiv.prodComm _ _) (by intro p; simp [and_comm])

theorem sum_mates (A : Finset ℝ²) :
    ∑ s ∈ A+A, ((A.filter (fun ρ => s-ρ ∈ A))).card = A.card^2 := by
  simp only [mates_card]
  rw [←card_eq_sum_card_fiberwise (f:=fun p : ℝ² × ℝ² => p.1+p.2) (s:=A ×ˢ A) (t:=A+A)
    (fun p hp => add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2),card_product,sq]

theorem sum_starts (A : Finset ℝ²) :
    ∑ v ∈ A-A, ((A.filter (fun ρ => ρ+v ∈ A))).card = A.card^2 := by
  simp only [starts_card]
  rw [←card_eq_sum_card_fiberwise (f:=fun p : ℝ² × ℝ² => p.1-p.2) (s:=A ×ˢ A) (t:=A-A)
    (fun p hp => sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2),card_product,sq]

theorem mates_energy (A : Finset ℝ²) :
    ∑ s ∈ A+A, ((A.filter (fun ρ => s-ρ ∈ A))).card^2 = Finset.addEnergy A A := by
  simp only [mates_card,Finset.addEnergy_eq_sum_sq']

theorem starts_energy (A : Finset ℝ²) :
    ∑ v ∈ A-A, ((A.filter (fun ρ => ρ+v ∈ A))).card^2 = Finset.addEnergy A A := by
  let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun t => t.1.1+t.2.1=t.1.2+t.2.2)
  let f := fun t : (ℝ² × ℝ²) × (ℝ² × ℝ²) => t.1.1-t.1.2
  have maps (t) (ht : t ∈ E) : f t ∈ A-A := by
    obtain ⟨h,k⟩ := mem_product.mp (mem_product.mp (mem_filter.mp ht).1).1
    exact sub_mem_sub h k
  change _ = E.card
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl ?_
  intro v _
  rw [sq,starts_card]
  conv_lhs => rhs; rw [←starts_card,starts_card']
  rw [←card_product]
  congr 1
  ext t
  simp only [E,f,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨a,e⟩,⟨b,k⟩⟩
    have same : t.1.1-t.1.2=t.2.2-t.2.1 := e.trans k.symm
    exact ⟨⟨⟨a,b⟩,(sub_eq_sub_iff_add_eq_add.mp same).trans (add_comm _ _)⟩,e⟩
  rintro ⟨⟨⟨a,b⟩,eq⟩,e⟩
  exact ⟨⟨a,e⟩,⟨b,(sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))).symm.trans e⟩⟩

theorem common_center_bound (A : Finset ℝ²) (s t : ℝ²) :
    ((A.filter (fun ρ => s-ρ ∈ A)) ∩ (A.filter (fun ρ => t-ρ ∈ A))).card ≤ ((A.filter (fun ρ => ρ+(t-s) ∈ A))).card := by
  apply card_le_card_of_injOn (fun x => s-x)
  · intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    change s-x ∈ (A.filter (fun ρ => ρ+(t-s) ∈ A))
    rw [starts_mem,show s-x+(t-s)=t-x by abel]
    exact ⟨(mates_mem.mp a).2,(mates_mem.mp b).2⟩
  exact fun _ _ _ _ eq => sub_right_inj.mp eq

lemma exceptional_mem {x s t : ℝ²} {A H : Finset ℝ²} (hs : s ∈ H) (ht : t ∈ H)
    (ne : s ≠ t) (a : x ∈ (A.filter (fun ρ => s-ρ ∈ A))) (b : x ∈ (A.filter (fun ρ => t-ρ ∈ A))) : x ∈ (A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A)))) :=
  mem_filter.mpr ⟨(mates_mem.mp a).1,s,hs,t,ht,ne,a,b⟩

theorem one_center {x s t : ℝ²} {A H : Finset ℝ²} (hx : x ∉ (A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A)))))
    (hs : s ∈ H) (ht : t ∈ H) (a : x ∈ (A.filter (fun ρ => s-ρ ∈ A))) (b : x ∈ (A.filter (fun ρ => t-ρ ∈ A))) : s=t := by
  by_contra ne
  exact hx (exceptional_mem hs ht ne a b)

theorem exceptional_bound (A H : Finset ℝ²) {m : ℕ}
    (cap : ∀ v : ℝ², v ≠ 0 → ((A.filter (fun ρ => ρ+v ∈ A))).card ≤ m) :
    ((A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A))))).card ≤ H.card^2*m := by
  let W := fun p : ℝ² × ℝ² => if p.1=p.2 then ∅ else (A.filter (fun ρ => p.1-ρ ∈ A)) ∩ (A.filter (fun ρ => p.2-ρ ∈ A))
  have cov : (A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A)))) ⊆ (H ×ˢ H).biUnion W := by
    intro x hx
    obtain ⟨s,hs,t,ht,ne,a,b⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,by
      simpa only [W,if_neg ne] using mem_inter.mpr ⟨a,b⟩⟩
  rw [sq,←card_product]
  refine (card_le_card cov).trans (card_biUnion_le_card_mul _ _ _ ?_)
  rintro ⟨s,t⟩ _
  by_cases h : s=t
  · simp [W,h]
  simp only [W,if_neg h]
  exact (common_center_bound A s t).trans (cap _ (sub_ne_zero.mpr (Ne.symm h)))

/-- The first two moments of center membership, retaining the exact
diagonal term. -/
lemma center_moments (A H : Finset ℝ²) {m : ℕ}
    (cap : ∀ v : ℝ², v ≠ 0 → ((A.filter (fun ρ => ρ+v ∈ A))).card ≤ m) :
    (∑ s ∈ H, (((A.filter (fun ρ => s-ρ ∈ A))).card:ℝ))^2 ≤
      A.card*((∑ s ∈ H, (((A.filter (fun ρ => s-ρ ∈ A))).card:ℝ)) + (H.card:ℝ)^2*m) := by
  let I := fun s x => if x ∈ (A.filter (fun ρ => s-ρ ∈ A)) then (1:ℝ) else 0
  let f := fun x => ∑ s ∈ H, I s x
  have count (B : Finset ℝ²) (sub : B ⊆ A) :
      (∑ x ∈ A, if x ∈ B then (1:ℝ) else 0) = (B.card:ℝ) := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    simp
  have mass : (∑ x ∈ A, f x)=∑ s ∈ H, (((A.filter (fun ρ => s-ρ ∈ A))).card:ℝ) := by
    unfold f
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => count _ (filter_subset _ _))
  have expn : (∑ x ∈ A, f x ^ 2) = ∑ s ∈ H, ∑ t ∈ H, ∑ x ∈ A, I s x * I t x := by
    simp only [f,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have cross (s t : ℝ²) :
      (∑ x ∈ A, I s x * I t x) ≤ (if s=t then (((A.filter (fun ρ => s-ρ ∈ A))).card:ℝ) else 0) + m := by
    have e : (∑ x ∈ A, I s x * I t x) = (((A.filter (fun ρ => s-ρ ∈ A)) ∩ (A.filter (fun ρ => t-ρ ∈ A))).card:ℝ) := by
      rw [←count ((A.filter (fun ρ => s-ρ ∈ A)) ∩ (A.filter (fun ρ => t-ρ ∈ A))) (inter_subset_left.trans (filter_subset _ _))]
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ (A.filter (fun ρ => s-ρ ∈ A)) <;> by_cases k : x ∈ (A.filter (fun ρ => t-ρ ∈ A)) <;> simp [I,h,k,-mem_filter]
    rw [e]
    by_cases eq : s=t
    · subst t
      rw [if_pos rfl,inter_self]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [if_neg eq,zero_add]
    exact_mod_cast (common_center_bound A s t).trans (cap _ (sub_ne_zero.mpr (Ne.symm eq)))
  rw [←mass]
  refine (sq_sum_le_card_mul_sum_sq (s:=A) (f:=f)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [expn,mass]
  have row (s) (hs : s ∈ H) :
      (∑ t ∈ H, ∑ x ∈ A, I s x * I t x) ≤ (((A.filter (fun ρ => s-ρ ∈ A))).card:ℝ) + H.card*m := by
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hs] using
      sum_le_sum (s:=H) (fun t _ => cross s t)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sq,mul_assoc] using sum_le_sum row

/-- If each selected center covers an η fraction of the points and no
translation covers over η²/2, at most 2/η centers can be selected.
Outside at most 4m/η² points their domains are pairwise disjoint. -/
theorem rich_centers (A H : Finset ℝ²) (non : A.Nonempty)
    {η : ℝ} (pos : 0 < η)
    (rich : ∀ s ∈ H, η*A.card ≤ ((A.filter (fun ρ => s-ρ ∈ A))).card)
    {m : ℕ} (cap : ∀ v : ℝ², v ≠ 0 → ((A.filter (fun ρ => ρ+v ∈ A))).card ≤ m)
    (small : 2*(m:ℝ) ≤ η^2*A.card) :
    η*H.card ≤ 2 ∧ η^2*((A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A))))).card ≤ 4*(m:ℝ) := by
  let M := ∑ s ∈ H, (((A.filter (fun ρ => s-ρ ∈ A))).card:ℝ)
  have pn : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr non
  have lo : (H.card:ℝ)*(η*A.card) ≤ M := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum rich
  have high : M^2 ≤ A.card*(M+(H.card:ℝ)^2*m) := center_moments A H cap
  have mm : M^2 ≤ M*(2*A.card) := by
    have s := pow_le_pow_left₀ (show 0 ≤ (H.card:ℝ)*(η*A.card) by positivity) lo 2
    have u := mul_le_mul_of_nonneg_left small (show 0 ≤ (A.card:ℝ)*H.card^2 by positivity)
    linarith only [s,u,high]
  have many : η*H.card ≤ 2 := by
    by_contra! h
    have gt : 2*A.card < M := by
      linarith only [lo,mul_lt_mul_of_pos_right h pn]
    have pm := lt_trans (show 0 < 2*(A.card:ℝ) by positivity) gt
    exact mm.not_gt (by rw [sq]; exact mul_lt_mul_of_pos_left gt pm)
  refine ⟨many,?_⟩
  have ex : (((A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A))))).card:ℝ) ≤ (H.card:ℝ)^2*m := by
    exact_mod_cast exceptional_bound A H cap
  have bd := pow_le_pow_left₀ (show 0 ≤ η*H.card by positivity) many 2
  linarith only [mul_le_mul_of_nonneg_left ex (sq_nonneg η),
    mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg m)]

lemma paired_mem {A : Finset ℝ²} {s : ℝ²} {e : ℝ² × ℝ²} :
    e ∈ (((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s)) ↔
      (e.1 ∈ (A.filter (fun ρ => s-ρ ∈ A)) ∧ e.2 ∈ (A.filter (fun ρ => s-ρ ∈ A)) ∧ e.1 ≠ e.2) ∧ e.1+e.2 ≠ s := by
  simp only [mem_filter,mem_offDiag]

lemma paired_subset (A : Finset ℝ²) (s : ℝ²) : (((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s)) ⊆ A.offDiag := by
  intro e he
  obtain ⟨⟨x,y,ne⟩,_⟩ := paired_mem.mp he
  exact mem_offDiag.mpr ⟨(mates_mem.mp x).1,(mates_mem.mp y).1,ne⟩

lemma self_count (A : Finset ℝ²) (s : ℝ²) :
    ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag).filter (fun e => e.1+e.2=s)).card =
      (((A.filter (fun ρ => s-ρ ∈ A))).filter (fun x => ¬x+x=s)).card := by
  let E := (((A.filter (fun ρ => s-ρ ∈ A))).offDiag).filter (fun e => e.1+e.2=s)
  have eq : ((A.filter (fun ρ => s-ρ ∈ A))).filter (fun x => ¬x+x=s) = E.image Prod.fst := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,no⟩ := mem_filter.mp h
      have hy : s-x ∈ (A.filter (fun ρ => s-ρ ∈ A)) := by
        rw [mates_mem,sub_sub_cancel]
        exact ⟨(mates_mem.mp hx).2,(mates_mem.mp hx).1⟩
      have ne : x ≠ s-x := by
        intro e
        exact no ((congrArg (x+·) e).trans (add_sub_cancel _ _))
      exact mem_image.mpr ⟨(x,s-x),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,ne⟩,add_sub_cancel _ _⟩,rfl⟩
    intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨e,k⟩ := mem_filter.mp hp
    obtain ⟨a,_,ne⟩ := mem_offDiag.mp e
    exact mem_filter.mpr ⟨a,fun bad => ne (add_left_cancel (bad.trans k.symm))⟩
  rw [eq,card_image_of_injOn]
  intro p hp q hq e
  have d := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  rw [e] at d
  exact Prod.ext e (add_left_cancel d)

theorem paired_count (A : Finset ℝ²) (s : ℝ²) :
    ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s))).card + 2*((A.filter (fun ρ => s-ρ ∈ A))).card =
      ((A.filter (fun ρ => s-ρ ∈ A))).card^2 + (A.filter (fun x => x+x=s)).card := by
  have fixed : ((A.filter (fun ρ => s-ρ ∈ A))).filter (fun x => x+x=s)=A.filter (fun x => x+x=s) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [←h.2,add_sub_cancel_left];exact h.1⟩,h.2⟩⟩
  have sk := card_filter_add_card_filter_not (s:=(A.filter (fun ρ => s-ρ ∈ A))) (fun x => x+x=s)
  rw [fixed] at sk
  have q := card_filter_add_card_filter_not (s:=((A.filter (fun ρ => s-ρ ∈ A))).offDiag) (fun e => e.1+e.2=s)
  rw [self_count,offDiag_card] at q
  have le : ((A.filter (fun ρ => s-ρ ∈ A))).card ≤ ((A.filter (fun ρ => s-ρ ∈ A))).card*((A.filter (fun ρ => s-ρ ∈ A))).card := Nat.le_mul_self _
  rw [sq]
  change _ + ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s))).card = _ at q
  omega

theorem light_mass (A H : Finset ℝ²) :
    (∑ s ∈ H, ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s))).card) + 2*(∑ s ∈ H, ((A.filter (fun ρ => s-ρ ∈ A))).card) =
      (∑ s ∈ H, ((A.filter (fun ρ => s-ρ ∈ A))).card^2) + (A.filter (fun x => x+x ∈ H)).card := by
  have h := sum_congr (s₁:=H) rfl (fun s _ => paired_count A s)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_card_fiberwise_eq_card_filter A H (fun x => x+x)] at h
  exact h

theorem all_pairs (A : Finset ℝ²) :
    (∑ s ∈ A+A, ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s))).card) + 2*A.card^2 = Finset.addEnergy A A + A.card := by
  have h := light_mass A (A+A)
  rw [sum_mates,mates_energy,filter_eq_self.mpr (fun x hx => add_mem_add hx hx)] at h
  exact h

lemma double_subset (A H : Finset ℝ²) :
    (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) ⊆ ((A.filter (fun ξ => ∃ σ ∈ H, ∃ τ ∈ H, σ ≠ τ ∧ ξ ∈ (A.filter (fun ρ => σ-ρ ∈ A)) ∧ ξ ∈ (A.filter (fun ρ => τ-ρ ∈ A))))).offDiag := by
  intro e he
  obtain ⟨t,ht,k⟩ := mem_biUnion.mp he
  obtain ⟨s,u,n⟩ := mem_offDiag.mp ht
  obtain ⟨a,b,m⟩ := mem_offDiag.mp k
  exact mem_offDiag.mpr ⟨exceptional_mem s u n (mem_inter.mp a).1 (mem_inter.mp a).2,
    exceptional_mem s u n (mem_inter.mp b).1 (mem_inter.mp b).2,m⟩

lemma double_count (A H : Finset ℝ²) {m : ℕ}
    (cap : ∀ v : ℝ², v ≠ 0 → ((A.filter (fun ρ => ρ+v ∈ A))).card ≤ m) :
    ((H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag))).card ≤ H.card^2*m^2 := by
  have h : H.offDiag.card ≤ H.card^2 := by rw [offDiag_card,sq]; exact Nat.sub_le _ _
  refine le_trans (card_biUnion_le_card_mul _ _ (m^2) ?_) (Nat.mul_le_mul_right _ h)
  intro t ht
  have le := (common_center_bound A t.1 t.2).trans
    (cap _ (sub_ne_zero.mpr (mem_offDiag.mp ht).2.2.symm))
  rw [offDiag_card]
  exact (Nat.sub_le _ _).trans (by rw [sq]; exact Nat.mul_le_mul le le)

lemma weight_swap (A H : Finset ℝ²) (e : ℝ² × ℝ²) :
    (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e.swap=(fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e := by
  have single (s) : e.swap ∈ (((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s)) ↔ e ∈ (((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s)) := by
    simp only [paired_mem,Prod.fst_swap,Prod.snd_swap]
    rw [add_comm e.2,ne_comm (a:=e.2)]
    tauto
  have db : e.swap ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) ↔ e ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) := by
    simp only [mem_biUnion,mem_offDiag,Prod.fst_swap,Prod.snd_swap]
    simp only [ne_comm (a:=e.2)]
    simp only [and_left_comm (a:=e.2 ∈ _)]
  dsimp only
  simp only [single,db]

lemma weight_sum (A H : Finset ℝ²) :
    ∑ e ∈ A.offDiag, (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e ≤
      (∑ s ∈ (A+A) \ H, ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s))).card)+2*((H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag))).card := by
  dsimp only
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro s _
    rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (paired_subset A s),←card_filter]
  rw [←sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)

lemma two_votes {A H : Finset ℝ²} {s t : ℝ²} {e : ℝ² × ℝ²}
    (hs : s ∈ A+A) (ht : t ∈ A+A) (a : e ∈ (((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s)))
    (b : e ∈ (((A.filter (fun ρ => t-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ t))) (ne : s ≠ t) :
    1 ≤ (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e ∧ ((s ∈ H ↔ t ∈ H) → 2 ≤ (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e) := by
  let F := ((A+A) \ H).filter (fun z => e ∈ (((A.filter (fun ρ => z-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ z)))
  have st (h : s ∉ H) : s ∈ F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,h⟩,a⟩
  have tt (h : t ∉ H) : t ∈ F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,h⟩,b⟩
  have plus : F.card ≤ (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e := Nat.le_add_right _ _
  have rich (u : s ∈ H) (v : t ∈ H) : 2 ≤ (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e := by
    obtain ⟨⟨a₁,a₂,n⟩,_⟩ := paired_mem.mp a
    obtain ⟨⟨b₁,b₂,_⟩,_⟩ := paired_mem.mp b
    have d : e ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) := mem_biUnion.mpr
      ⟨(s,t),mem_offDiag.mpr ⟨u,v,ne⟩,mem_offDiag.mpr
        ⟨mem_inter.mpr ⟨a₁,b₁⟩,mem_inter.mpr ⟨a₂,b₂⟩,n⟩⟩
    dsimp only
    rw [if_pos d]
    omega
  constructor
  · by_cases u : s ∈ H
    · by_cases v : t ∈ H
      · exact le_trans (by decide : 1 ≤ 2) (rich u v)
      exact (card_pos.mpr ⟨_,tt v⟩).trans_le plus
    exact (card_pos.mpr ⟨_,st u⟩).trans_le plus
  intro h
  by_cases u : s ∈ H
  · exact rich u (h.mp u)
  exact (one_lt_card.mpr ⟨s,st u,t,tt (mt h.mpr u),ne⟩).trans_le plus

lemma parallel_pair {A : Finset ℝ²} {e f : ℝ² × ℝ²} (he : e ∈ A.offDiag)
    (hf : f ∈ A.offDiag) (ne : e ≠ f) (eq : e.2-e.1=f.2-f.1) :
    e.1+f.2=f.1+e.2 ∧ e.1+f.2 ∈ A+A ∧ e ∈ (((A.filter (fun ρ => (e.1+f.2)-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ (e.1+f.2))) ∧
    f ∈ (((A.filter (fun ρ => (e.1+f.2)-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ (e.1+f.2))) := by
  have c : e.1+f.2=f.1+e.2 := by
    calc
      _ = e.1+(f.2-f.1)+f.1 := by abel
      _ = _ := by rw [←eq]; abel
  obtain ⟨a,b,k⟩ := mem_offDiag.mp he
  obtain ⟨x,y,l⟩ := mem_offDiag.mp hf
  have np : e.1 ≠ f.1 := by
    intro h
    rw [h] at eq
    exact ne (Prod.ext h (sub_left_inj.mp eq))
  have nq : e.2 ≠ f.2 := by
    intro h
    rw [h] at eq
    exact np (sub_right_inj.mp eq)
  refine ⟨c,add_mem_add a y,paired_mem.mpr ⟨⟨mates_mem.mpr ⟨a,?_⟩,
    mates_mem.mpr ⟨b,?_⟩,k⟩,?_⟩,paired_mem.mpr ⟨⟨mates_mem.mpr ⟨x,?_⟩,
    mates_mem.mpr ⟨y,?_⟩,l⟩,?_⟩⟩
  · rwa [add_sub_cancel_left]
  · rwa [c,add_sub_cancel_right]
  · exact fun t => nq (add_left_cancel t)
  · rwa [c,add_sub_cancel_left]
  · rwa [add_sub_cancel_right]
  exact fun t => np (add_right_cancel t.symm)

lemma parallel_distinct {e f g : ℝ² × ℝ²} (ne : f ≠ g) (eq : f.2-f.1=g.2-g.1) :
    e.1+f.2 ≠ e.1+g.2 := by
  intro h
  have hg := add_left_cancel h
  rw [hg] at eq
  exact ne (Prod.ext (sub_right_inj.mp eq) hg)

lemma triangle_labels (P Q R : Prop) : (P ↔ Q) ∨ (P ↔ R) ∨ (Q ↔ R) := by
  by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> simp [p,q,r]

lemma triple_weight {A : Finset ℝ²} (H : Finset ℝ²)
    {T : Finset (ℝ² × ℝ²)} (inc : T ⊆ A.offDiag) (count : 3 ≤ T.card)
    (parallel : ∀ e ∈ T, ∀ f ∈ T, e.2-e.1=f.2-f.1) :
    4 ≤ ∑ e ∈ T, (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e := by
  obtain ⟨e,he,f,hf,g,hg,ef,eg,fg⟩ := two_lt_card.mp count
  obtain ⟨x,s,a,b⟩ := parallel_pair (inc he) (inc hf) ef (parallel e he f hf)
  obtain ⟨y,t,c,d⟩ := parallel_pair (inc he) (inc hg) eg (parallel e he g hg)
  obtain ⟨z,u,i,j⟩ := parallel_pair (inc hf) (inc hg) fg (parallel f hf g hg)
  have st : e.1+f.2 ≠ e.1+g.2 := parallel_distinct fg (parallel f hf g hg)
  have su : e.1+f.2 ≠ f.1+g.2 := by
    rw [x]
    exact parallel_distinct eg (parallel e he g hg)
  have tu : e.1+g.2 ≠ f.1+g.2 := by
    rw [y,z]
    exact parallel_distinct ef (parallel e he f hf)
  obtain ⟨ae,be⟩ := two_votes (H:=H) s t a c st
  obtain ⟨af,bf⟩ := two_votes (H:=H) s u b i su
  obtain ⟨ag,bg⟩ := two_votes (H:=H) t u d j tu
  have lim : (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e+(fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) f+(fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) g ≤ ∑ w ∈ T, (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) w := by
    have sub : ({e,f,g} : Finset (ℝ² × ℝ²)) ⊆ T := by
      exact insert_subset_iff.mpr ⟨he,insert_subset_iff.mpr ⟨hf,singleton_subset_iff.mpr hg⟩⟩
    have h := sum_le_sum_of_subset_of_nonneg (f:=(fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0)) sub (fun _ _ _ => Nat.zero_le _)
    simp only [sum_insert (by simp [ef,eg] : e ∉ ({f,g} : Finset (ℝ² × ℝ²))),
      sum_insert (by simp [fg] : f ∉ ({g} : Finset (ℝ² × ℝ²))),sum_singleton] at h
    rw [add_assoc]
    exact h
  have eq : (e.1+f.2 ∈ H ↔ e.1+g.2 ∈ H) ∨ (e.1+f.2 ∈ H ↔ f.1+g.2 ∈ H) ∨
      (e.1+g.2 ∈ H ↔ f.1+g.2 ∈ H) := triangle_labels _ _ _
  rcases eq with r|r|r
  · have := be r; omega
  · have := bf r; omega
  have := bg r; omega

/-- For a family of edge-disjoint groups of at least three equal
displacements, count interactions from centers outside H and from
pairs of centers inside H. The family uses at most one orientation
of each edge. -/
theorem matching_bound (A H : Finset ℝ²) (G : Finset (Finset (ℝ² × ℝ²)))
    (edge : ∀ T ∈ G, T ⊆ A.offDiag)
    (once : ∀ T ∈ G, ∀ e ∈ T, ∀ U ∈ G, e.swap ∉ U)
    (dis : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U)
    (num : ∀ T ∈ G, 3 ≤ T.card)
    (same : ∀ T ∈ G, ∀ e ∈ T, ∀ f ∈ T, e.2-e.1=f.2-f.1) :
    8*G.card ≤ (∑ s ∈ (A+A) \ H, ((((A.filter (fun ρ => s-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ s))).card)+2*((H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag))).card := by
  let E := G.biUnion id
  have sub : E ⊆ A.offDiag := by
    intro e he
    obtain ⟨T,hT,k⟩ := mem_biUnion.mp he
    exact edge T hT k
  have div : Disjoint E (E.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨f,fx,rfl⟩ := mem_image.mp hf
    obtain ⟨T,hT,k⟩ := mem_biUnion.mp fx
    obtain ⟨U,hU,l⟩ := mem_biUnion.mp he
    exact once T hT f k U hU l
  have both : E ∪ E.image Prod.swap ⊆ A.offDiag := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact sub h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,n⟩ := mem_offDiag.mp (sub hf)
    exact mem_offDiag.mpr ⟨b,a,n.symm⟩
  have low : G.card*4 ≤ ∑ e ∈ E, (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e := by
    have d : (G : Set (Finset (ℝ² × ℝ²))).PairwiseDisjoint id := by
      intro T hT U hU n
      exact dis T hT U hU n
    unfold E
    rw [sum_biUnion d]
    simpa only [sum_const,smul_eq_mul,id_eq] using
      sum_le_sum (s:=G) (fun T hT => triple_weight H (edge T hT) (num T hT) (same T hT))
  have dup : (∑ e ∈ E.image Prod.swap, (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e) = ∑ e ∈ E, (fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0) e := by
    rw [sum_image (fun e _ f _ h => Prod.swap_injective h)]
    exact sum_congr rfl (fun _ _ => weight_swap A H _)
  have w := (sum_le_sum_of_subset_of_nonneg (f:=(fun ξ : ℝ² × ℝ² =>
      (((A+A) \ H).filter (fun σ => ξ ∈ (((A.filter (fun ρ => σ-ρ ∈ A))).offDiag.filter (fun ω => ω.1+ω.2 ≠ σ)))).card +
        if ξ ∈ (H.offDiag.biUnion (fun τ => ((A.filter (fun ρ => τ.1-ρ ∈ A)) ∩ (A.filter (fun ρ => τ.2-ρ ∈ A))).offDiag)) then 2 else 0)) both
    (fun _ _ _ => Nat.zero_le _)).trans (weight_sum A H)
  rw [sum_union div,dup] at w
  rw [show 8*G.card=G.card*4+G.card*4 by omega]
  exact (Nat.add_le_add low low).trans w

theorem light_bound (A H : Finset ℝ²) (G : Finset (Finset (ℝ² × ℝ²)))
    (edge : ∀ T ∈ G, T ⊆ A.offDiag)
    (once : ∀ T ∈ G, ∀ e ∈ T, ∀ U ∈ G, e.swap ∉ U)
    (dis : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U)
    (num : ∀ T ∈ G, 3 ≤ T.card)
    (same : ∀ T ∈ G, ∀ e ∈ T, ∀ f ∈ T, e.2-e.1=f.2-f.1)
    {m : ℕ} (cap : ∀ v : ℝ², v ≠ 0 → ((A.filter (fun ρ => ρ+v ∈ A))).card ≤ m) :
    8*G.card + 2*(∑ s ∈ (A+A) \ H, ((A.filter (fun ρ => s-ρ ∈ A))).card) ≤
      (∑ s ∈ (A+A) \ H, ((A.filter (fun ρ => s-ρ ∈ A))).card^2) + A.card + 2*H.card^2*m^2 := by
  have a := matching_bound A H G edge once dis num same
  have b := double_count A H cap
  have c := light_mass A ((A+A) \ H)
  have d := card_filter_le A (fun x => x+x ∈ (A+A) \ H)
  rw [mul_assoc 2 (H.card^2)]
  omega


/-- Once the square of each selected population is at least twice the
product of the translation bound and the population of A, the total
number of selected incidences is at most twice the population of A. -/
theorem high_mass (A H : Finset ℝ²) (non : A.Nonempty) {m : ℕ}
    (cap : ∀ v : ℝ², v ≠ 0 → (A.filter (fun x => x+v ∈ A)).card ≤ m)
    (large : ∀ s ∈ H, 2*m*A.card ≤ (A.filter (fun x => s-x ∈ A)).card^2) :
    (∑ s ∈ H, (A.filter (fun x => s-x ∈ A)).card) ≤ 2*A.card ∧
      H.card^2*m ≤ 2*A.card := by
  rcases H.eq_empty_or_nonempty with h|ne
  · subst H; simp
  let c := fun s => (A.filter (fun x => s-x ∈ A)).card
  let M := ∑ s ∈ H, (c s:ℝ)
  have pn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr non
  obtain ⟨s,hs,mn⟩ := H.exists_min_image c ne
  have big : 2*(m:ℝ)*A.card ≤ (c s:ℝ)^2 := by exact_mod_cast large _ hs
  have lo : (H.card:ℝ)*c s ≤ M := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=H) (fun t ht => Nat.cast_le.mpr (mn t ht) : ∀ t ∈ H, (c s:ℝ) ≤ c t)
  have hi : M^2 ≤ A.card*(M+(H.card:ℝ)^2*m) := center_moments A H cap
  have sqr : 2*((H.card:ℝ)^2*m)*A.card ≤ M^2 := by
    linarith only [mul_le_mul_of_nonneg_left big (sq_nonneg (H.card:ℝ)),
      pow_le_pow_left₀ (show 0 ≤ (H.card:ℝ)*c s by positivity) lo 2]
  have up : M ≤ 2*A.card := by
    by_contra! h
    have pm := lt_trans (show 0 < 2*(A.card:ℝ) by positivity) h
    linarith only [sqr,hi,mul_lt_mul_of_pos_left h pm]
  have cnt : (H.card:ℝ)^2*m ≤ 2*A.card := by
    apply le_of_mul_le_mul_right _ pn
    linarith only [sqr,hi,mul_le_mul_of_nonneg_left up pn.le]
  refine ⟨?_,by exact_mod_cast cnt⟩
  unfold M c at up
  rw [←Nat.cast_sum] at up
  exact_mod_cast up

theorem medium_energy (A H : Finset ℝ²) (non : A.Nonempty) {m : ℕ}
    (cap : ∀ v : ℝ², v ≠ 0 → (A.filter (fun x => x+v ∈ A)).card ≤ m)
    (large : ∀ s ∈ H, 2*m*A.card ≤ (A.filter (fun x => s-x ∈ A)).card^2)
    {η : ℝ} (pos : 0 ≤ η)
    (small : ∀ s ∈ H, ((A.filter (fun x => s-x ∈ A)).card:ℝ) ≤ η*A.card) :
    (∑ s ∈ H, ((A.filter (fun x => s-x ∈ A)).card:ℝ)^2) ≤ 2*η*A.card^2 := by
  let c := fun s => (A.filter (fun x => s-x ∈ A)).card
  have h : (∑ s ∈ H, (c s:ℝ)) ≤ 2*A.card := by
    rw [←Nat.cast_sum]
    exact_mod_cast (high_mass A H non cap large).1
  calc
    _ ≤ ∑ s ∈ H, η*A.card*(c s:ℝ) := by
      apply sum_le_sum
      intro s hs
      rw [sq]
      exact mul_le_mul_of_nonneg_right (small _ hs) (Nat.cast_nonneg _)
    _ = η*A.card*(∑ s ∈ H, (c s:ℝ)) := by rw [mul_sum]
    _ ≤ η*A.card*(2*A.card) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Only centers below the variable square-root threshold can account
for a quadratic family of disjoint equal-vector triples when m=o(n). -/
theorem light_tail (A : Finset ℝ²) (non : A.Nonempty) (G : Finset (Finset (ℝ² × ℝ²)))
    (edge : ∀ T ∈ G, T ⊆ A.offDiag)
    (once : ∀ T ∈ G, ∀ e ∈ T, ∀ U ∈ G, e.swap ∉ U)
    (dis : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → Disjoint T U)
    (num : ∀ T ∈ G, 3 ≤ T.card)
    (same : ∀ T ∈ G, ∀ e ∈ T, ∀ f ∈ T, e.2-e.1=f.2-f.1)
    {m : ℕ} (cap : ∀ v : ℝ², v ≠ 0 → (A.filter (fun x => x+v ∈ A)).card ≤ m) :
    let c := fun s => (A.filter (fun x => s-x ∈ A)).card
    let L := (A+A).filter (fun s => c s^2 < 2*m*A.card)
    8*G.card + 2*(∑ s ∈ L, c s) ≤ (∑ s ∈ L, c s^2) + A.card + 4*m*A.card := by
  intro c L
  let H := (A+A).filter (fun s => 2*m*A.card ≤ c s^2)
  have large (s) (hs : s ∈ H) : 2*m*A.card ≤ c s^2 := (mem_filter.mp hs).2
  have cnt := (high_mass A H non cap large).2
  have eq : (A+A) \ H=L := by
    ext s
    simp only [H,L,mem_sdiff,mem_filter,not_and,not_le]
    tauto
  have b := light_bound A H G edge once dis num same cap
  rw [eq] at b
  refine b.trans (Nat.add_le_add_left ?_ _)
  calc
    _ = 2*m*(H.card^2*m) := by ring
    _ ≤ 2*m*(2*A.card) := Nat.mul_le_mul_left _ cnt
    _ = _ := by ring

end E100Sym


namespace E100Ref
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100 E100Proj


/-- For two distinct nearby displacements, reflecting the second edge
places the midpoint of the first on the perpendicular bisector of their
difference through the center. -/
lemma local_mirror_det {P : Finset ℝ²} (s : DistancesSeparated P)
    {o : ℝ²}
    {p q a b : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    (ra : o+o-a ∈ P) (rb : o+o-b ∈ P)
    (ne : q-p ≠ b-a) (small : dist (q-p) (b-a)<1) :
    4*((p 0-o 0)*(q 1-o 1)-(p 1-o 1)*(q 0-o 0))^2 ≤ (max (dist p o) (dist q o))^2 := by
  let c := (q-p) 0-(b-a) 0
  let d := (q-p) 1-(b-a) 1
  obtain ⟨len,_,first⟩ := mirror_close_edges s hp hq ha hb small
  have swap : (o+o-a)-(o+o-b)=b-a := by abel
  have second := (mirror_close_edges s hp hq rb ra
    (by rw [swap]; exact small)).2.2
  rw [swap] at second
  simp only [PiLp.sub_apply,PiLp.add_apply] at first second
  have bc : ((p 0-o 0)+(q 0-o 0))*c+((p 1-o 1)+(q 1-o 1))*d=0 := by
    unfold c d
    simp only [PiLp.sub_apply]
    linarith only [first,second]
  have diff : 2*(((q 0-o 0)-(p 0-o 0))*c+((q 1-o 1)-(p 1-o 1))*d)=c^2+d^2 := by
    have e := congrArg (fun t : ℝ => t^2) len
    rw [sqdist,sqdist] at e
    unfold c d
    simp only [PiLp.sub_apply]
    linear_combination e
  have nz : c^2+d^2 ≠ 0 := by
    have h := (sq_pos_of_pos (dist_pos.mpr ne)).ne'
    rw [sqdist] at h
    exact h
  have eq := mirror_det_core bc diff nz
  have tiny : c^2+d^2 ≤ 1 := by
    have h := pow_le_pow_left₀ dist_nonneg small.le 2
    rw [sqdist,one_pow] at h
    exact h
  let t := max (dist p o) (dist q o)
  have l := pow_le_pow_left₀ dist_nonneg (le_max_left (dist p o) (dist q o)) 2
  have r := pow_le_pow_left₀ dist_nonneg (le_max_right (dist p o) (dist q o)) 2
  rw [sqdist] at l r
  let x := (p 0-o 0)+(q 0-o 0)
  let y := (p 1-o 1)+(q 1-o 1)
  have side : x^2+y^2 ≤ 4*t^2 := by
    unfold x y t
    linarith only [l,r,sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1)]
  have bound : (x*d-y*c)^2 ≤ 4*t^2 := by
    linarith only [mul_le_mul_of_nonneg_left tiny (add_nonneg (sq_nonneg x) (sq_nonneg y)),
      side,sq_nonneg (x*c+y*d)]
  change _ = x*d-y*c at eq
  rw [←eq] at bound
  unfold t at bound
  linarith only [bound]

lemma selected_cover {P : Finset ℝ²} (sep : DistancesSeparated P) (H : Finset ℝ²)
    {L : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L) :
    ∃ C : Finset (ℝ² × ℝ²), C.card ≤ H.card*(P.card*L) ∧
      ∀ s ∈ H, ∀ e ∈ P ×ˢ P, (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) →
      ∀ f ∈ P ×ˢ P, s-f.1 ∈ P → s-f.2 ∈ P → e.2-e.1 ≠ f.2-f.1 →
      dist (e.2-e.1) (f.2-f.1) < 1 → e ∈ C := by
  classical
  let o := fun s : ℝ² => (!₂[s 0/2,s 1/2] : ℝ²)
  have twice (s : ℝ²) : o s+o s=s := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change s 0/2+s 0/2=s 0
      ring
    change s 1/2+s 1/2=s 1
    ring
  choose C cap hit using fun s => central_cover (o s) strip
  refine ⟨H.biUnion C,card_biUnion_le_card_mul _ _ _ (fun s _ => cap s),?_⟩
  intro s hs e he dir f hf x y ne near
  obtain ⟨hp,hq⟩ := mem_product.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hf
  refine mem_biUnion.mpr ⟨s,hs,hit s _ hp _ hq dir ?_⟩
  exact local_mirror_det sep hp hq ha hb (by rw [twice]; exact x)
    (by rw [twice]; exact y) ne near

/-- Charge two orientations for each allowed edge. The contribution of a
sum having only one unordered representation vanishes. -/
lemma label_pool (P H X : Finset ℝ²) :
    ∃ U : Finset (ℝ² × ℝ²), 2*U.card ≤ X.card^2 +
      ∑ s ∈ (P+P) \ H, (((P.filter (fun x => s-x ∈ P)).offDiag).filter
        (fun e => e.1+e.2 ≠ s)).card ∧
      (∀ e : ℝ² × ℝ², (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) →
         e.1 ∈ X → e.2 ∈ X → e ∈ U) ∧
      (∀ s ∈ (P+P) \ H, ∀ e ∈ P ×ˢ P, (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) →
         s-e.1 ∈ P → s-e.2 ∈ P → e.1+e.2 ≠ s → e ∈ U) := by
  classical
  let I := (P+P) \ H
  let E := fun s : ℝ² => ((P.filter (fun x => s-x ∈ P)).offDiag).filter
    (fun e => e.1+e.2 ≠ s)
  let B := (X ×ˢ X) ∪ I.biUnion E
  let U := B.filter (fun e => (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0) ∧ e.swap ∈ B)
  refine ⟨U,?_,?_,?_⟩
  · have d : Disjoint U (U.image Prod.swap) := by
      refine disjoint_left.mpr ?_
      intro e he hg
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
      exact up_not_rev (mem_filter.mp hf).2.1 (mem_filter.mp he).2.1
    have sub : U ∪ U.image Prod.swap ⊆ B := by
      intro e he
      rcases mem_union.mp he with h|h
      · exact (mem_filter.mp h).1
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hf).2.2
    have cnt := card_le_card sub
    rw [card_union_of_disjoint d,card_image_of_injective _ Prod.swap_injective,←two_mul] at cnt
    refine cnt.trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le))
    rw [card_product,sq]
  · intro e dir a b
    exact mem_filter.mpr ⟨mem_union_left _ (mem_product.mpr ⟨a,b⟩),dir,
      mem_union_left _ (mem_product.mpr ⟨b,a⟩)⟩
  intro s hs e he dir a b ne
  obtain ⟨p,q⟩ := mem_product.mp he
  have nn : e.1 ≠ e.2 := by
    intro h
    simp [h] at dir
  have y : e.1 ∈ P.filter (fun x => s-x ∈ P) := mem_filter.mpr ⟨p,a⟩
  have z : e.2 ∈ P.filter (fun x => s-x ∈ P) := mem_filter.mpr ⟨q,b⟩
  refine mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨s,hs,?_⟩),dir,
    mem_union_right _ (mem_biUnion.mpr ⟨s,hs,?_⟩)⟩
  · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨y,z,nn⟩,ne⟩
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨z,y,nn.symm⟩,(add_comm e.2 e.1).trans_ne ne⟩

lemma matching_charges {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (U C : Finset α)
    (dis : ∀ T ∈ G, ∀ V ∈ G, T ≠ V → Disjoint T V)
    (cost : ∀ T ∈ G, 2 ≤ (T ∩ U).card ∨ (T ∩ C).Nonempty) :
    2*G.card ≤ U.card+2*C.card := by
  have cap (D : Finset α) : (∑ T ∈ G, (T ∩ D).card) ≤ D.card := by
    have d : (G : Set (Finset α)).PairwiseDisjoint (fun T => T ∩ D) := by
      intro T hT V hV ne
      exact (dis T hT V hV ne).mono inter_subset_left inter_subset_left
    rw [←card_biUnion d]
    apply card_le_card
    intro e he
    obtain ⟨T,_,h⟩ := mem_biUnion.mp he
    exact (mem_inter.mp h).2
  have each (T) (hT : T ∈ G) : 2 ≤ (T ∩ U).card+2*(T ∩ C).card := by
    rcases cost T hT with h|h
    · omega
    have z := card_pos.mpr h
    omega
  have bound := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_comm _,sum_add_distrib,←Finset.mul_sum] at bound
  exact bound.trans (Nat.add_le_add (cap U) (Nat.mul_le_mul_left 2 (cap C)))

lemma common_label {P : Finset ℝ²} {e f : ℝ² × ℝ²}
    (he : e ∈ P ×ˢ P) (hf : f ∈ P ×ˢ P)
    (ne : e ≠ f) (eq : e.2-e.1=f.2-f.1) :
    let s := e.1+f.2
    s=f.1+e.2 ∧ s ∈ P+P ∧ s-e.1 ∈ P ∧ s-e.2 ∈ P ∧ e.1+e.2 ≠ s := by
  obtain ⟨a,b⟩ := mem_product.mp he
  obtain ⟨c,d⟩ := mem_product.mp hf
  have h : e.1+f.2=f.1+e.2 := by
    calc
      _ = e.1+(f.2-f.1)+f.1 := by abel
      _ = _ := by rw [←eq]; abel
  refine ⟨h,add_mem_add a d,by simpa using d,?_,?_⟩
  · rw [h,add_sub_cancel_right]; exact c
  intro k
  have t := add_left_cancel k
  rw [t] at eq
  exact ne (Prod.ext (sub_right_inj.mp eq) t)

/-- Bound all matched groups of size at least three containing a repeated
vector, with no assumptions about distinct endpoints. A low-multiplicity
label pays for its two edges in both orientations. A selected label forces
a different displacement into a strip through its center. The remaining
all-parallel groups consist of edges between exceptional points. -/
theorem two_vector_bound {P : Finset ℝ²} (sep : DistancesSeparated P) (H X : Finset ℝ²)
    (exceptional : ∀ x ∈ P, ∀ s ∈ H, ∀ t ∈ H, s ≠ t → s-x ∈ P → t-x ∈ P → x ∈ X)
    {L : ℕ}
    (strip : ∀ W Y : ℝ² → ℝ, (∀ p q, dist p q^2=(W p-W q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L)
    {G : Finset (Finset (ℝ² × ℝ²))}
    (form : ∀ T ∈ G, (∀ e ∈ T, e ∈ P ×ˢ P ∧
        (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) ∧
      3 ≤ T.card ∧ ∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)
    (dis : ∀ T ∈ G, ∀ V ∈ G, T ≠ V → Disjoint T V)
    (repeated : ∀ T ∈ G, ∃ e ∈ T, ∃ f ∈ T, e ≠ f ∧ e.2-e.1=f.2-f.1) :
    4*G.card ≤ X.card^2 +
      (∑ s ∈ (P+P) \ H, (((P.filter (fun x => s-x ∈ P)).offDiag).filter
        (fun e => e.1+e.2 ≠ s)).card) + 4*(H.card*(P.card*L)) := by
  classical
  obtain ⟨C,cc,cover⟩ := selected_cover sep H strip
  obtain ⟨U,cu,inside,light⟩ := label_pool P H X
  have charge (T) (hT : T ∈ G) : 2 ≤ (T ∩ U).card ∨ (T ∩ C).Nonempty := by
    obtain ⟨ok,cnt,close⟩ := form T hT
    have pay (e) (he : e ∈ T) (f) (hf : f ∈ T) (ne : e ≠ f)
        (eq : e.2-e.1=f.2-f.1) (lt : e.1+f.2 ∉ H) : e ∈ U := by
      obtain ⟨_,mem,a,b,d⟩ := common_label (ok _ he).1 (ok _ hf).1 ne eq
      exact light _ (mem_sdiff.mpr ⟨mem,lt⟩) e (ok _ he).1 (ok _ he).2 a b d
    obtain ⟨a,ha,b,hb,ne,eq⟩ := repeated T hT
    obtain ⟨ab,_,p,q,_⟩ := common_label (ok _ ha).1 (ok _ hb).1 ne eq
    by_cases hs : a.1+b.2 ∈ H
    · by_cases same : ∀ e ∈ T, e.2-e.1=a.2-a.1
      · left
        have sub : T ⊆ U := by
          intro e he
          have ct : 1 < (T.erase e).card := by rw [card_erase_of_mem he]; omega
          obtain ⟨f,hf,g,hg,fg⟩ := one_lt_card.mp ct
          obtain ⟨fe,hf⟩ := mem_erase.mp hf
          obtain ⟨ge,hg⟩ := mem_erase.mp hg
          have ef := (same _ he).trans (same _ hf).symm
          have eg := (same _ he).trans (same _ hg).symm
          by_cases st : e.1+f.2 ∈ H
          · by_cases tt : e.1+g.2 ∈ H
            · obtain ⟨_,_,x,y,_⟩ := common_label (ok _ he).1 (ok _ hf).1 fe.symm ef
              obtain ⟨_,_,z,w,_⟩ := common_label (ok _ he).1 (ok _ hg).1 ge.symm eg
              have diff : e.1+f.2 ≠ e.1+g.2 := by
                intro match'
                have h := add_left_cancel match'
                have k := ef.symm.trans eg
                rw [h] at k
                exact fg (Prod.ext (sub_right_inj.mp k) h)
              obtain ⟨first,last⟩ := mem_product.mp (ok _ he).1
              exact inside e (ok _ he).2 (exceptional _ first _ st _ tt diff x z)
                (exceptional _ last _ st _ tt diff y w)
            exact pay e he g hg ge.symm eg tt
          exact pay e he f hf fe.symm ef st
        rw [inter_eq_left.mpr sub]
        omega
      push Not at same
      obtain ⟨e,he,diff⟩ := same
      exact Or.inr ⟨e,mem_inter.mpr ⟨he,cover _ hs e (ok _ he).1 (ok _ he).2
        a (ok _ ha).1 p q diff (close e he a ha)⟩⟩
    have h1 := pay a ha b hb ne eq hs
    have h2 := pay b hb a ha ne.symm eq.symm (by rwa [←ab])
    exact Or.inl (one_lt_card.mpr ⟨a,mem_inter.mpr ⟨ha,h1⟩,b,mem_inter.mpr ⟨hb,h2⟩,ne⟩)
  have cost := matching_charges G U C dis charge
  omega

end E100Ref


namespace E100Ref
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100 E100Proj

lemma midpoint_normal {P : Finset ℝ²} (sep : DistancesSeparated P)
    {p q a b : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    (small : dist (p+q) (a+b) < 1) :
    (p 0-q 0)*((p+q) 0-(a+b) 0)+(p 1-q 1)*((p+q) 1-(a+b) 1)=0 := by
  have c : dist (p-a) (b-q) < 1 := by
    rw [dist_eq_norm, show p-a-(b-q)=p+q-(a+b) by abel, ←dist_eq_norm]
    exact small
  obtain ⟨u,v,_⟩ := mirror_close_edges sep ha hp hq hb c
  have e := congrArg (fun t : ℝ => t^2) u
  have f := congrArg (fun t : ℝ => t^2) v
  rw [sqdist,sqdist] at e f
  simp only [PiLp.add_apply]
  linarith only [e,f]

lemma midpoint_strip {P : Finset ℝ²} (sep : DistancesSeparated P)
    (y : ℝ²) {a b c d : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (ne : a+b ≠ c+d) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ p ∈ P, ∀ q ∈ P, dist (p+q) (y+y)<1 → dist (p+q) (a+b)<1 →
        dist (p+q) (c+d)<1 → |Y p| ≤ 1/2 := by
  let u := (a+b) 0-(c+d) 0
  let v := (a+b) 1-(c+d) 1
  let r := dist (a+b) (c+d)
  have pr : 0 < r := dist_pos.mpr ne
  have e : r^2=u^2+v^2 := sqdist _ _
  refine ⟨fun p => (v*(p 0-y 0)-u*(p 1-y 1))/r,
    fun p => (u*(p 0-y 0)+v*(p 1-y 1))/r,?_,?_⟩
  · intro p q
    rw [sqdist]
    field_simp
    linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*e
  intro p hp q hq small close₁ close₂
  have h : (p 0-q 0)*u+(p 1-q 1)*v=0 := by
    unfold u v
    linarith only [midpoint_normal sep hp hq ha hb close₁,
      midpoint_normal sep hp hq hc hd close₂]
  let s := (p+q) 0-(y+y) 0
  let t := (p+q) 1-(y+y) 1
  have eq : 2*(u*(p 0-y 0)+v*(p 1-y 1))=u*s+v*t := by
    unfold s t
    simp only [PiLp.add_apply]
    linarith only [h]
  have norm : s^2+t^2 ≤ 1 := by
    have z := pow_le_pow_left₀ dist_nonneg small.le 2
    rw [sqdist,one_pow] at z
    exact z
  have le : (u*s+v*t)^2 ≤ r^2 := by
    linarith only [mul_le_mul_of_nonneg_left norm (add_nonneg (sq_nonneg u) (sq_nonneg v)),
      sq_nonneg (u*t-v*s),e]
  rw [←eq] at le
  rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),sq_abs,div_pow,
    div_le_iff₀ (by positivity)]
  linarith only [le]
lemma midpoint_bins (y : ℝ²) :
    ∃ (B : Finset (ℤ × ℤ)) (f : ℝ² → ℤ × ℤ), B.card = 16 ∧
      (∀ x, dist x (y+y)<1 → f x ∈ B) ∧
      ∀ x z, f x = f z → dist x z < 1 := by
  let I := Icc (-2:ℤ) 1
  let c := fun (x : ℝ²) (i : Fin 2) => ⌊2*(x i-(y+y) i)⌋
  have code {t : ℝ} (h : t^2 < 1) : ⌊2*t⌋ ∈ I := by
    have low : (-2:ℤ) ≤ ⌊2*t⌋ := Int.le_floor.mpr (by push_cast; nlinarith)
    have high : ⌊2*t⌋ < (2:ℤ) := Int.floor_lt.mpr (by push_cast; nlinarith)
    exact mem_Icc.mpr ⟨low,by omega⟩
  have tiny {a b t : ℝ} (h : ⌊2*(a-t)⌋=⌊2*(b-t)⌋) : (a-b)^2 ≤ 1/4 := by
    have l := Int.floor_le (2*(a-t))
    have u := Int.lt_floor_add_one (2*(a-t))
    rw [h] at l u
    have l' := Int.floor_le (2*(b-t))
    have u' := Int.lt_floor_add_one (2*(b-t))
    have sm : |a-b| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith only [sq_abs (a-b),pow_le_pow_left₀ (abs_nonneg _) sm 2]
  refine ⟨I ×ˢ I, fun x => (c x 0,c x 1),?_,?_,?_⟩
  · rw [card_product]
    norm_num [I, Int.card_Icc]
    decide
  · intro x hx
    have h := pow_lt_pow_left₀ hx dist_nonneg (by decide : 2 ≠ 0)
    rw [sqdist,one_pow] at h
    exact mem_product.mpr ⟨code (by linarith [sq_nonneg (x 1-(y+y) 1)]),
      code (by linarith [sq_nonneg (x 0-(y+y) 0)])⟩
  intro x z eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  unfold c at a b
  nlinarith only [tiny a,tiny b,sqdist x z]
lemma midpoint_pin {P : Finset ℝ²} (sep : DistancesSeparated P) {H : Finset ℝ²}
    {L m : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L)
    (light : ∀ s ∈ (P+P) \ H, (P.filter (fun x => s-x ∈ P)).card ≤ m)
    (y : ℝ²) (thin : ∀ s ∈ H, ¬dist s (y+y)<1)
    {α : Type*} (T : Finset α) (x z : α → ℝ²)
    (points : ∀ e ∈ T, x e ∈ P ∧ z e ∈ P ∧ dist (x e+z e) (y+y)<1)
    (inj : Set.InjOn x (T : Set α)) : T.card ≤ 16*max L m := by
  obtain ⟨B,f,cnt,mem,close⟩ := midpoint_bins y
  let s := fun e => x e+z e
  have map (e) (he : e ∈ T) : f (s e) ∈ B := mem _ (points e he).2.2
  rw [← cnt,mul_comm]
  apply card_le_mul_card_image_of_maps_to (f := fun e => f (s e)) map
  intro i _
  let V := T.filter fun e => f (s e)=i
  change V.card ≤ max L m
  have vt : V ⊆ T := filter_subset _ _
  have nearby (e) (he : e ∈ V) (g) (hg : g ∈ V) : dist (s e) (s g)<1 :=
    close _ _ ((mem_filter.mp he).2.trans (mem_filter.mp hg).2.symm)
  have one : Set.InjOn x (V : Set α) := inj.mono vt
  rw [←card_image_of_injOn one]
  by_cases same : ∀ e ∈ V, ∀ g ∈ V, s e=s g
  · rcases V.eq_empty_or_nonempty with em|⟨a,ha⟩
    · rw [em,image_empty,card_empty]; exact Nat.zero_le _
    obtain ⟨p,q,h⟩ := points a (vt ha)
    have low := light (s a) (mem_sdiff.mpr ⟨add_mem_add p q,fun hs => thin _ hs h⟩)
    refine le_trans ?_ (low.trans (le_max_right _ _))
    apply card_le_card
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨xe,ze,_⟩ := points e (vt he)
    refine mem_filter.mpr ⟨xe,?_⟩
    rw [same _ ha _ he]
    simpa [s] using ze
  push Not at same
  obtain ⟨a,ha,b,hb,ne⟩ := same
  obtain ⟨ap,aq,_⟩ := points a (vt ha)
  obtain ⟨bp,bq,_⟩ := points b (vt hb)
  obtain ⟨X,Y,xy,bound⟩ := midpoint_strip sep y ap aq bp bq ne
  refine le_trans ?_ (le_max_left _ _)
  apply strip X Y xy
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (points _ (vt he)).1
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨pe,qe,sm⟩ := points e (vt he)
  exact bound _ pe _ qe sm (nearby _ he _ ha) (nearby _ he _ hb)
lemma midpoint_unique {P : Finset ℝ²} (sep : DistancesSeparated P) {p q s : ℝ²}
    (hp : p ∈ P) (hq : q ∈ P) (h : dist s (p+p)<1) (k : dist s (q+q)<1) : p=q := by
  by_contra ne
  have z := positive_gap sep hp hq ne
  have t : dist (p+p) (q+q)<2 := by
    rw [dist_comm] at h
    linarith only [h,k,dist_triangle (p+p) s (q+q)]
  have d := pow_lt_pow_left₀ t dist_nonneg (by decide : 2 ≠ 0)
  have b := pow_le_pow_left₀ (by norm_num) z 2
  rw [sqdist] at b d
  simp only [PiLp.add_apply] at d
  linarith only [b,d]

lemma midpoint_total {P : Finset ℝ²} (sep : DistancesSeparated P) {H : Finset ℝ²}
    {L m : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L)
    (light : ∀ s ∈ (P+P) \ H, (P.filter (fun x => s-x ∈ P)).card ≤ m)
    {α : Type*} (T : Finset α) (x y z : α → ℝ²)
    (points : ∀ t ∈ T, x t ∈ P ∧ y t ∈ P ∧ z t ∈ P ∧ dist (x t+z t) (y t+y t)<1)
    (inj : ∀ t ∈ T, ∀ u ∈ T, x t=x u → y t=y u → t=u) :
    T.card ≤ P.card*(16*max L m+H.card) := by
  let good := fun t => ∀ s ∈ H, ¬dist s (y t+y t)<1
  let A := T.filter good
  let B := T.filter (fun t => ¬good t)
  have ha : A ⊆ T := filter_subset _ _
  have hb : B ⊆ T := filter_subset _ _
  have card : A.card+B.card=T.card := card_filter_add_card_filter_not _
  rw [←card,mul_add]
  apply Nat.add_le_add
  · rw [mul_comm]
    apply card_le_mul_card_image_of_maps_to (f:=y)
      (fun t (ht : t ∈ A) => (points _ (ha ht)).2.1)
    intro p _
    let V := A.filter (fun t => y t=p)
    change V.card ≤ 16*max L m
    rcases V.eq_empty_or_nonempty with em|⟨a,ha'⟩
    · rw [em,card_empty]; exact Nat.zero_le _
    have thin : ∀ s ∈ H, ¬dist s (p+p)<1 := by
      rw [←(mem_filter.mp ha').2]
      exact (mem_filter.mp (mem_filter.mp ha').1).2
    apply midpoint_pin sep strip light p thin V x z
    · intro t ht
      obtain ⟨ta,eq⟩ := mem_filter.mp ht
      obtain ⟨xp,_,zp,k⟩ := points _ (ha ta)
      exact ⟨xp,zp,by rwa [eq] at k⟩
    intro t ht u hu eq
    obtain ⟨ta,h⟩ := mem_filter.mp ht
    obtain ⟨ua,k⟩ := mem_filter.mp hu
    exact inj t (ha ta) u (ha ua) eq (h.trans k.symm)
  have exists_label (t) (ht : t ∈ B) : ∃ s ∈ H, dist s (y t+y t)<1 := by
    by_contra! no
    exact (mem_filter.mp ht).2 (fun s hs => (no s hs).not_gt)
  choose! f hf small using exists_label
  rw [←card_product]
  apply card_le_card_of_injOn (fun t => (x t,f t))
  · intro t ht
    exact mem_product.mpr ⟨(points _ (hb ht)).1,hf t ht⟩
  intro t ht u hu eq
  obtain ⟨e,k⟩ := Prod.mk.inj eq
  apply inj t (hb ht) u (hb hu) e
  exact midpoint_unique sep (points _ (hb ht)).2.1 (points _ (hb hu)).2.1 (small t ht)
    (by rw [k]; exact small u hu)
lemma midpoint_endpoints {P : Finset ℝ²} (sep : DistancesSeparated P)
    (T : Finset (ℝ² × ℝ²)) (inside : ∀ e ∈ T, e ∈ P ×ˢ P)
    (close : ∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)
    (shared : ∃ e ∈ T, ∃ f ∈ T, e ≠ f ∧
      (e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2)) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, (x,y) ∈ T ∧ (y,z) ∈ T ∧ dist (x+z) (y+y)<1 := by
  have chain (a b : ℝ² × ℝ²) (ha : a ∈ T) (hb : b ∈ T) (eq : a.2=b.1) :
      ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, (x,y) ∈ T ∧ (y,z) ∈ T ∧ dist (x+z) (y+y)<1 := by
    obtain ⟨ap,aq⟩ := mem_product.mp (inside a ha)
    refine ⟨a.1,ap,a.2,aq,b.2,(mem_product.mp (inside b hb)).2,ha,by rw [eq]; exact hb,?_⟩
    have h := close b hb a ha
    rw [dist_eq_norm,←eq,show b.2-a.2-(a.2-a.1)=a.1+b.2-(a.2+a.2) by abel,←dist_eq_norm] at h
    exact h
  obtain ⟨e,he,f,hf,ne,h⟩ := shared
  obtain ⟨ep,eq⟩ := mem_product.mp (inside e he)
  obtain ⟨fp,fq⟩ := mem_product.mp (inside f hf)
  have v := close e he f hf
  rcases h with a|b|c|d
  · rw [a,dist_sub_right] at v
    exact False.elim (v.not_ge (positive_gap sep eq fq (fun h => ne (Prod.ext a h))))
  · exact chain f e hf he b.symm
  · exact chain e f he hf c
  rw [d,dist_sub_left] at v
  exact False.elim (v.not_ge (positive_gap sep ep fp (fun h => ne (Prod.ext h d))))

/-- A family of edge-disjoint matched groups, each containing two edges
sharing an endpoint, gives two charges per group. Each ordinary common
endpoint contributes at most sixteen times the larger of the strip and
mate bounds. Each selected label can explain at most one common endpoint. -/
theorem degenerate_bound {P : Finset ℝ²} (sep : DistancesSeparated P) {H : Finset ℝ²}
    {L m : ℕ}
    (strip : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ S ⊆ P, (∀ y ∈ S, |Y y| ≤ 1/2) → S.card ≤ L)
    (light : ∀ s ∈ (P+P) \ H, (P.filter (fun x => s-x ∈ P)).card ≤ m)
    {G : Finset (Finset (ℝ² × ℝ²))}
    (form : ∀ T ∈ G, (∀ e ∈ T, e ∈ P ×ˢ P ∧
        (e.1 1 < e.2 1 ∨ e.1 1 = e.2 1 ∧ e.1 0 < e.2 0)) ∧
      ∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)
    (dis : ∀ T ∈ G, ∀ V ∈ G, T ≠ V → Disjoint T V)
    (shared : ∀ T ∈ G, ∃ e ∈ T, ∃ f ∈ T, e ≠ f ∧
      (e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2)) :
    2*G.card ≤ P.card*(16*max L m+H.card) := by
  have pick (T) (hT : T ∈ G) :=
    midpoint_endpoints sep T (fun e he => ((form _ hT).1 e he).1) (form _ hT).2 (shared T hT)
  choose! x hx y hy z hz a b near using pick
  let A := G ×ˢ (univ : Finset Bool)
  let X := fun t : Finset (ℝ² × ℝ²) × Bool => if t.2 then x t.1 else z t.1
  let Y := fun t : Finset (ℝ² × ℝ²) × Bool => y t.1
  let Z := fun t : Finset (ℝ² × ℝ²) × Bool => if t.2 then z t.1 else x t.1
  have card : A.card=2*G.card := by simp [A,mul_comm]
  rw [←card]
  apply midpoint_total sep strip light A X Y Z
  · rintro ⟨T,i⟩ ht
    have hT := (mem_product.mp ht).1
    cases i
    · simpa only [X,Y,Z,Bool.false_eq_true,if_false,add_comm (z T) (x T)] using
        And.intro (hz T hT) ⟨hy T hT,hx T hT,near T hT⟩
    simpa only [X,Y,Z,if_true] using And.intro (hx T hT) ⟨hy T hT,hz T hT,near T hT⟩
  rintro ⟨T,i⟩ ht ⟨V,j⟩ hv eq same
  have hT := (mem_product.mp ht).1
  have hV := (mem_product.mp hv).1
  change y T=y V at same
  have uniq {e} (he : e ∈ T) (hf : e ∈ V) : T=V := by
    by_contra ne
    exact disjoint_left.mp (dis T hT V hV ne) he hf
  cases i <;> cases j <;> simp only [X, Bool.false_eq_true,if_false,if_true] at eq
  · have bt := b T hT
    rw [eq,same] at bt
    exact Prod.ext (uniq bt (b V hV)) rfl
  · have bt := b T hT
    rw [eq,same] at bt
    exact False.elim (up_not_rev ((form T hT).1 _ bt).2 ((form V hV).1 _ (a V hV)).2)
  · have at' := a T hT
    rw [eq,same] at at'
    exact False.elim (up_not_rev ((form T hT).1 _ at').2 ((form V hV).1 _ (b V hV)).2)
  have at' := a T hT
  rw [eq,same] at at'
  exact Prod.ext (uniq at' (a V hV)) rfl

end E100Ref

namespace E100Spread
open scoped Pointwise Classical
/-- A cluster of short oriented edges is controlled by at most two
translation populations or a single circle population. -/
lemma spread_bin {P : Finset ℝ²} {T : Finset (ℝ² × ℝ²)} {L C : ℕ}
    (sep : DistancesSeparated P) (inc : T ⊆ P.offDiag)
    (len : ∀ e ∈ T, dist e.1 e.2 ≤ L)
    (small : ∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1)
    (trans : ∀ v : ℝ², v ≠ 0 → dist v 0 ≤ L → ∀ U ⊆ P,
      (∀ p ∈ U, p+v ∈ P) → C*U.card < P.card)
    (circ : ∀ U ⊆ P, ∀ o : ℝ², ∀ R : ℝ, 0 < R →
      (∀ p ∈ U, dist p o=R) → C*U.card < P.card) :
    C*T.card < 2*P.card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · have h := circ ∅ (empty_subset _) 0 1 zero_lt_one (by simp)
    rw [card_empty,mul_zero]
    omega
  have ij (U : Finset (ℝ² × ℝ²)) (sub : U ⊆ T) :
      (U.image Prod.fst).card = U.card := by
    apply card_image_of_injOn
    intro e he f hf eq
    have me := mem_offDiag.mp (inc (sub he))
    have mf := mem_offDiag.mp (inc (sub hf))
    have h := (close_edges sep me.1 me.2.1 mf.1 mf.2.1 (small e (sub he) f (sub hf))).2.1
    exact Prod.ext eq (dist_eq_zero.mp (h.symm.trans (dist_eq_zero.mpr eq)))
  have subP (U : Finset (ℝ² × ℝ²)) (sub : U ⊆ T) : U.image Prod.fst ⊆ P := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (mem_offDiag.mp (inc (sub he))).1
  have same (U : Finset (ℝ² × ℝ²)) (sub : U ⊆ T) (b : ℝ² × ℝ²) (hb : b ∈ T)
      (eq : ∀ e ∈ U, e.2-e.1=b.2-b.1) : C*U.card < P.card := by
    have ne := sub_ne_zero.mpr (mem_offDiag.mp (inc hb)).2.2.symm
    have bound : dist (b.2-b.1) 0 ≤ L := by
      rw [dist_zero_right,←dist_eq_norm,dist_comm]
      exact len b hb
    rw [← ij U sub]
    apply trans _ ne bound _ (subP U sub)
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    rw [← eq e he,add_sub_cancel]
    exact (mem_offDiag.mp (inc (sub he))).2.1
  rcases displacement_cluster (ι:=↥T) sep ⟨a,ha⟩ (fun i => i.val.1) (fun i => i.val.2)
    (fun i => (mem_offDiag.mp (inc i.property)).1)
    (fun i => (mem_offDiag.mp (inc i.property)).2.1)
    (fun i j => small _ i.property _ j.property) with one | ⟨b,_,two,_⟩ | ⟨o,t,R,pr,hi⟩
  · have h := same T (Subset.refl _) a ha (fun e he => one ⟨e,he⟩)
    omega
  · let D := fun e : ℝ² × ℝ² => e.2-e.1=a.2-a.1
    rw [← card_filter_add_card_filter_not (s:=T) D,Nat.mul_add,two_mul]
    apply Nat.add_lt_add
    · exact same _ (filter_subset _ _) a ha (fun _ he => (mem_filter.mp he).2)
    exact same _ (filter_subset _ _) b.val b.property (fun e he =>
      (two ⟨e,(mem_filter.mp he).1⟩).resolve_left (mem_filter.mp he).2)
  have h : C*(T.image Prod.fst).card < P.card := by
    apply circ _ (subP T (Subset.refl _)) o R pr
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (hi ⟨e,he⟩).2.2.1
  rw [ij T (Subset.refl _)] at h
  omega

lemma spread_pigeon {α β : Type*} (S : Finset α) (B : Finset β) (nb : B.Nonempty)
    (f : α → β) (mem : ∀ p ∈ S, f p ∈ B) :
    ∃ T ⊆ S, S.card ≤ B.card*T.card ∧ ∀ p ∈ T, ∀ q ∈ T, f p = f q := by
  classical
  obtain ⟨b,hb,h⟩ := B.exists_max_image (fun z => (S.filter (fun p => f p=z)).card) nb
  refine ⟨_,filter_subset (fun p => f p=b) S,?_,?_⟩
  · rw [mul_comm]
    exact card_le_mul_card_image_of_maps_to mem _ h
  intro p hp q hq
  exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

lemma spread_bins {L : ℕ} (S : Finset (ℝ² × ℝ²))
    (len : ∀ e ∈ S, dist e.1 e.2 ≤ L) :
    ∃ T ⊆ S, S.card ≤ (4*L+1)^2*T.card ∧
      ∀ e ∈ T, ∀ f ∈ T, dist (e.2-e.1) (f.2-f.1) < 1 := by
  classical
  let B := range (4*L+1)
  let g := fun x : ℝ => ⌊2*(x+L)⌋₊
  let V := fun e : ℝ² × ℝ² => e.2-e.1
  have coord (e) (he : e ∈ S) (i : Fin 2) : |V e i| ≤ L := by
    have h := pow_le_pow_left₀ dist_nonneg ((dist_comm _ _).le.trans (len e he)) 2
    rw [sqdist] at h
    apply (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp
    rw [sq_abs]
    simp only [V,PiLp.sub_apply]
    fin_cases i
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have bound (e) (he : e ∈ S) (i : Fin 2) : g (V e i) ∈ B := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    linarith [(abs_le.mp (coord e he i)).2]
  have nb : (B ×ˢ B).Nonempty := by
    have h0 : 0 ∈ B := mem_range.mpr (Nat.zero_lt_succ _)
    exact ⟨(0,0),mem_product.mpr ⟨h0,h0⟩⟩
  obtain ⟨T,sub,many,eq⟩ := spread_pigeon S _ nb
    (fun e => (g (V e 0),g (V e 1)))
    (fun e he => mem_product.mpr ⟨bound e he 0,bound e he 1⟩)
  rw [card_product,show B.card=4*L+1 from card_range _,← sq] at many
  refine ⟨T,sub,many,?_⟩
  intro e he f hf
  have sm (i : Fin 2) (same : g (V e i)=g (V f i)) :
      (V e i-V f i)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have low (p) (hp : p ∈ T) : (g (V p i):ℝ) ≤ 2*(V p i+L) :=
      Nat.floor_le (by linarith [(abs_le.mp (coord p (sub hp) i)).1])
    have high (p) : 2*(V p i+L) < (g (V p i):ℝ)+1 := Nat.lt_floor_add_one _
    have lo := low e he
    have hi := high e
    rw [same] at lo hi
    apply abs_le.mpr
    constructor <;> linarith only [lo,hi,low f hf,high f]
  have sqSm : dist (V e) (V f)^2 < 1^2 := by
    rw [sqdist]
    linarith only [sm 0 (congrArg Prod.fst (eq e he f hf)),sm 1 (congrArg Prod.snd (eq e he f hf))]
  exact (sq_lt_sq₀ dist_nonneg zero_le_one).mp sqSm

/-- Uniform rarity of a fixed range of short translations and of circles
implies rarity of the entire short-edge graph, counting ordered edges. -/
theorem short_edges (L m : ℕ) (pm : 1 ≤ m) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², DistancesSeparated P →
      (∀ v : ℝ², v ≠ 0 → dist v 0 ≤ L → ∀ U ⊆ P,
        (∀ p ∈ U, p+v ∈ P) → C*U.card < P.card) →
      (∀ U ⊆ P, ∀ o : ℝ², ∀ R : ℝ, 0 < R →
        (∀ p ∈ U, dist p o=R) → C*U.card < P.card) →
      m*(P.offDiag.filter (fun e => dist e.1 e.2 ≤ L)).card < P.card := by
  classical
  let C := 2*m*(4*L+1)^2
  refine ⟨C,show 0 < C by unfold C; positivity,?_⟩
  intro P sep trans circ
  let S := P.offDiag.filter (fun e => dist e.1 e.2 ≤ L)
  have len (e) (he : e ∈ S) : dist e.1 e.2 ≤ L := (mem_filter.mp he).2
  obtain ⟨T,sub,many,small⟩ := spread_bins S len
  have h := spread_bin sep (sub.trans (filter_subset _ _))
    (fun e he => len e (sub he)) small trans circ
  have bound : 2*(m*S.card) < 2*P.card := calc
    _ = 2*m*S.card := (mul_assoc _ _ _).symm
    _ ≤ 2*m*((4*L+1)^2*T.card) := Nat.mul_le_mul_left _ many
    _ = C*T.card := (mul_assoc _ _ _).symm
    _ < _ := h
  exact lt_of_mul_lt_mul_left' bound

/-- After deleting less than a 1/m fraction of the points, every
remaining point is farther than L from every other original point. -/
theorem spread (L m : ℕ) (pm : 1 ≤ m) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², DistancesSeparated P →
      (∀ v : ℝ², v ≠ 0 → dist v 0 ≤ L → ∀ U ⊆ P,
        (∀ p ∈ U, p+v ∈ P) → C*U.card < P.card) →
      (∀ U ⊆ P, ∀ o : ℝ², ∀ R : ℝ, 0 < R →
        (∀ p ∈ U, dist p o=R) → C*U.card < P.card) →
      ∃ A ⊆ P, m*(P.card-A.card) < P.card ∧
        ∀ p ∈ A, ∀ q ∈ P, p ≠ q → L < dist p q := by
  classical
  obtain ⟨C,pc,h⟩ := short_edges L m pm
  refine ⟨C,pc,?_⟩
  intro P sep trans circ
  let E := P.offDiag.filter (fun e => dist e.1 e.2 ≤ L)
  have sub : E.image Prod.fst ⊆ P := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_offDiag.mp (mem_filter.mp he).1).1
  refine ⟨P \ E.image Prod.fst,sdiff_subset,?_,?_⟩
  · apply lt_of_le_of_lt _ (h P sep trans circ)
    apply Nat.mul_le_mul_left
    rw [card_sdiff_of_subset sub,Nat.sub_sub_self (card_le_card sub)]
    exact card_image_le
  intro p hp q hq ne
  by_contra! le
  exact (mem_sdiff.mp hp).2 (mem_image.mpr ⟨(p,q),mem_filter.mpr
    ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp hp).1,hq,ne⟩,le⟩,rfl⟩)

end E100Spread
namespace E100Spread

/-- Many short ordered edges in a counterexample imply a bounded
translation with positive density of starts, uniformly in the set. -/
theorem short_rich (L m : ℕ) (pm : 1 ≤ m) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P:Set ℝ²) < (n:ℝ)-1 →
      n ≤ m*(P.offDiag.filter (fun e => dist e.1 e.2 ≤ L)).card →
      ∃ v : ℝ², v ≠ 0 ∧ dist v 0 < H ∧ ∃ S ⊆ P,
        n ≤ H*S.card ∧ (∀ p ∈ S, p+v ∈ P) := by
  obtain ⟨C,pc,h⟩ := short_edges L m pm
  refine ⟨L+C,by omega,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (10^6000:ℕ),
    Filter.eventually_ge_atTop (C^50)] with n huge large
  intro P eq sep bad many
  subst n
  by_contra! no
  apply not_lt_of_ge many
  apply h P sep
  · intro v nv len U sub hit
    have l : dist v 0 < ((L+C:ℕ):ℝ) := len.trans_lt (by exact_mod_cast (show L < L+C by omega))
    by_contra! big
    obtain ⟨p,hp,miss⟩ := no v nv l U sub (big.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    exact miss (hit _ hp)
  intro U sub o R _ circ
  have c := E100Mass.circle_power sep huge bad sub circ
  by_contra! big
  have b := Nat.pow_le_pow_left big 50
  rw [mul_pow] at b
  have v := Nat.mul_le_mul_right (U.card^50) large
  have w := Nat.mul_lt_mul_of_pos_left c (show 0 < P.card from (by
    exact (show 0 < (10:ℕ)^6000 by positivity).trans_le huge))
  apply (not_lt_of_ge (b.trans v))
  simpa only [←pow_succ'] using w

end E100Spread

namespace E100Forms
open scoped Pointwise Classical

lemma layers {α : Type*} (S : Finset α) (f : α → ℝ) {N : ℕ} (hn : S.card ≤ N) :
    ∑ j ∈ range N, ((S.image f).filter (fun y => j < (S.filter (fun x => f x=y)).card)).card =
      S.card := by
  conv_lhs => arg 2; ext j; rw [card_filter]
  rw [sum_comm,card_eq_sum_card_fiberwise (f:=f) (t:=S.image f) (fun x hx => mem_image_of_mem f hx)]
  refine sum_congr rfl ?_
  intro y _
  rw [←card_filter]
  have h : (range N).filter (fun j => j < (S.filter (fun x => f x=y)).card) =
      range (S.filter (fun x => f x=y)).card := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun e => e.trans_le ((card_filter_le _ _).trans hn))
  rw [h,card_range]

lemma signed_bound {B C : Finset ℝ} (hb : B.Nonempty) (hc : C.Nonempty) :
    B.card+C.card-1 ≤ (B-C).card := by
  simpa only [sub_eq_add_neg,card_neg] using
    (cauchy_davenport_add_of_linearOrder_isCancelAdd hb (show (-C).Nonempty by simpa))

lemma row_read {A B : Finset ℝ²} (X Y : ℝ² → ℝ)
    (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {u v : ℝ} (ha : ∀ p ∈ A, Y p=u) (hb : ∀ p ∈ B, Y p=v)
    {F : Finset ℝ} (all : ∀ p ∈ A, ∀ q ∈ B, dist p q ∈ F)
    {j : ℕ} (ja : j < A.card) (jb : j < B.card) :
    j < F.card := by
  have inject (D : Finset ℝ²) (w : ℝ) (h : ∀ p ∈ D, Y p=w) : (D.image X).card=D.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have r := xy x y
    rw [e,h x hx,h y hy,sub_self,sub_self] at r
    exact dist_eq_zero.mp (by nlinarith)
  have a := inject A _ ha
  have b := inject B _ hb
  let T := A.image X-B.image X
  have low : A.card+B.card-1 ≤ T.card := by
    rw [←a,←b]
    exact signed_bound ((card_pos.mp (Nat.zero_le j |>.trans_lt ja)).image _)
      ((card_pos.mp (Nat.zero_le j |>.trans_lt jb)).image _)
  let g := fun z : ℝ => Real.sqrt (z^2+(u-v)^2)
  have mem (z : ℝ) (hz : z ∈ T) : g z ∈ F := by
    obtain ⟨r,hr,t,ht,rfl⟩ := mem_sub.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have e := xy p q
    rw [ha p hp, hb q hq] at e
    unfold g
    rw [←e, Real.sqrt_sq dist_nonneg]
    exact all _ hp _ hq
  have high : T.card ≤ 2*F.card := by
    refine card_le_mul_card_image_of_maps_to mem 2 ?_
    intro d _
    let t := Real.sqrt (d^2-(u-v)^2)
    have sub : T.filter (fun x => g x=d) ⊆ {t,-t} := by
      intro x hx
      have h := (mem_filter.mp hx).2
      have eq : t=|x| := by
        unfold t
        rw [←h]
        unfold g
        rw [Real.sq_sqrt (by positivity),add_sub_cancel_right,Real.sqrt_sq_eq_abs]
      rw [eq,mem_insert,mem_singleton]
      rcases le_total 0 x with a'|a'
      · exact Or.inl (abs_of_nonneg a').symm
      · exact Or.inr (by rw [abs_of_nonpos a', neg_neg])
    exact (card_le_card sub).trans (card_le_two)
  omega
end E100Forms

namespace E100Forms
open scoped Pointwise Classical

set_option maxHeartbeats 400000 in
/-- If the length determines the absolute gap on one axis, the
spectrum including zero has at least as many members as the point set. -/
theorem projected_spectrum {P : Finset ℝ²} (X Y : ℝ² → ℝ)
    (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (read : ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
      |Y p-Y q|=|Y x-Y y|)
    {F : Finset ℝ} (all : ∀ p ∈ P, ∀ q ∈ P, dist p q ∈ F) :
    P.card ≤ F.card := by
  have pick (d : ℝ) : ∃ z : ℝ, ∀ p ∈ P, ∀ q ∈ P, dist p q=d → |Y p-Y q|=z := by
    by_cases ex : ∃ x ∈ P, ∃ y ∈ P, dist x y=d
    · obtain ⟨x,hx,y,hy,rfl⟩ := ex
      exact ⟨_,fun p hp q hq => read p hp q hq x hx y hy⟩
    exact ⟨0,fun x hx y hy e => False.elim (ex ⟨x,hx,y,hy,e⟩)⟩
  choose g hg using pick
  let N := P.card+F.card
  have a := layers P Y (show P.card ≤ N from Nat.le_add_right _ _)
  have b := layers F g (show F.card ≤ N from Nat.le_add_left _ _)
  rw [←a,←b]
  apply sum_le_sum
  intro j _
  let U := (P.image Y).filter (fun u => j < (P.filter (fun p => Y p=u)).card)
  rcases U.eq_empty_or_nonempty with e|ne
  · exact (card_eq_zero.mpr e).le.trans (Nat.zero_le _)
  let u := U.min' ne
  have low := (mem_filter.mp (U.min'_mem ne)).2
  apply card_le_card_of_injOn (s:=U) (fun v : ℝ => v-u)
  · intro v hv
    have high := (mem_filter.mp hv).2
    have le : u ≤ v := U.min'_le _ hv
    have h := row_read (A:=P.filter (fun p => Y p=v)) (B:=P.filter (fun p => Y p=u)) X Y xy (u:=v) (v:=u)
      (fun p hp => (mem_filter.mp hp).2) (fun p hp => (mem_filter.mp hp).2)
      (F:=F.filter (fun d => g d=v-u)) (by
        intro p hp q hq
        obtain ⟨p',yp⟩ := mem_filter.mp hp
        obtain ⟨q',yq⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨all p p' q q',?_⟩
        rw [←hg _ p p' q q' rfl,yp,yq,abs_of_nonneg (sub_nonneg.mpr le)]) high low
    obtain ⟨d,hd⟩ := card_pos.mp ((Nat.zero_le j).trans_lt h)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2⟩,h⟩
  exact fun x _ y _ h => sub_left_inj.mp h

theorem projected_bound {P : Finset ℝ²} (sep : DistancesSeparated P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (read : ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
      |Y p-Y q|=|Y x-Y y|) :
    diam (P:Set ℝ²) ≥ (P.card:ℝ)-1 := by
  let F := (P ×ˢ P).image (fun e => dist e.1 e.2)
  have low := projected_spectrum X Y xy read (F:=F)
    (fun p hp q hq => mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩)
  have high := interval F id (r:=1) zero_lt_one (by
    intro x hx y hy ne
    obtain ⟨⟨p,q⟩,e,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨a,b⟩,f,rfl⟩ := mem_image.mp hy
    exact sep p q a b (mem_product.mp e).1 (mem_product.mp e).2
      (mem_product.mp f).1 (mem_product.mp f).2 ne)
    0 (diam (P:Set ℝ²)) (by linarith [diam_nonneg (s:=(P:Set ℝ²))]) (by
      intro d hd
      obtain ⟨⟨p,q⟩,e,rfl⟩ := mem_image.mp hd
      exact ⟨dist_nonneg,dist_le_diam_of_mem P.finite_toSet.isBounded
        (mem_product.mp e).1 (mem_product.mp e).2⟩)
  linarith only [high,show (P.card:ℝ) ≤ F.card by exact_mod_cast low]
end E100Forms
namespace E100Forms

/-- An axis for a nonzero traceless real quadratic form. -/
lemma choose_axis {a b : ℝ} (ne : a ≠ 0 ∨ b ≠ 0) :
    ∃ z : ℝ, z ≠ 0 ∧ z^2-b^2=4*a*z := by
  let r := Real.sqrt (4*a^2+b^2)
  have h : 0 < 4*a^2+b^2 := by
    rcases ne with e|e
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have pr : 0 < r := Real.sqrt_pos.mpr h
  have sq : r^2=4*a^2+b^2 := Real.sq_sqrt h.le
  rcases le_or_gt 0 a with ha|ha
  · exact ⟨2*a+r,(show 0 < 2*a+r by linarith only [pr,ha]).ne',by linarith only [sq]⟩
  exact ⟨2*a-r,(show 2*a-r < 0 by linarith only [pr,ha]).ne,by linarith only [sq]⟩

lemma axis_form {a b z : ℝ} (key : z^2-b^2=4*a*z) (x y : ℝ) :
    2*(z*x+b*y)^2=(z^2+b^2)*(x^2+y^2)+4*z*(a*(x^2-y^2)+b*(x*y)) := by
  linear_combination (x^2-y^2)*key

/-- Any non-scalar real quadratic form determined by distance on all
displacements gives an orthonormal coordinate with the same property
for its absolute differences. -/
theorem determine {P : Finset ℝ²} {a b : ℝ} (ne : a ≠ 0 ∨ b ≠ 0)
    (form : ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
      a*((p 0-q 0)^2-(p 1-q 1)^2)+b*((p 0-q 0)*(p 1-q 1)) =
      a*((x 0-y 0)^2-(x 1-y 1)^2)+b*((x 0-y 0)*(x 1-y 1))) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
        |Y p-Y q|=|Y x-Y y| := by
  obtain ⟨z,nz,key⟩ := choose_axis ne
  let D := Real.sqrt (z^2+b^2)
  have pos : 0 < z^2+b^2 := by positivity
  have pd : 0 < D := Real.sqrt_pos.mpr pos
  have sq : D^2=z^2+b^2 := Real.sq_sqrt pos.le
  let X := fun p : ℝ² => (z*p 1-b*p 0)/D
  let Y := fun p : ℝ² => (z*p 0+b*p 1)/D
  have yd (p q : ℝ²) : Y p-Y q=(z*(p 0-q 0)+b*(p 1-q 1))/D := by
    unfold Y
    rw [←sub_div]
    ring
  refine ⟨X,Y,?_,?_⟩
  · intro p q
    unfold X Y
    rw [sqdist,←sub_div,←sub_div,div_pow,div_pow,←add_div,eq_div_iff (by positivity),sq]
    ring
  intro p hp q hq x hx y hy eq
  have value := axis_form key (p 0-q 0) (p 1-q 1)
  rw [←sqdist,eq,sqdist,form p hp q hq x hx y hy eq,←axis_form key] at value
  rw [←sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs,yd,yd,div_pow,div_pow]
  exact congrArg (fun t : ℝ => t/D^2) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) value)

end E100Forms


namespace E100Forms
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100

lemma gram_pencil {A B C : ℝ}
    (irr : ¬ ∃ u v : ℚ, B=(u:ℝ)*A ∧ C=(v:ℝ)*A) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i j k : ℤ,
      (i:ℝ)*A+2*j*B+k*C=0 → a*j+b*k=0 := by
  by_cases h : ∀ i j k : ℤ, (i:ℝ)*A+2*j*B+k*C=0 → j=0
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    intro i j k e
    rw [h i j k e]
    simp
  push Not at h
  obtain ⟨r,s,t,eq,nz⟩ := h
  refine ⟨-(t:ℝ),s,Or.inr (by exact_mod_cast nz),?_⟩
  intro i j k e
  by_contra ne
  have n : (s:ℝ)*k-j*t ≠ 0 := by intro d; apply ne; linarith only [d]
  refine irr ⟨((i:ℚ)*t-r*k)/(2*(s*k-j*t)),((j:ℚ)*r-s*i)/(s*k-j*t),?_,?_⟩
  · push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num) n)]
    linear_combination (k:ℝ)*eq - (t:ℝ)*e
  push_cast
  field_simp
  linear_combination (s:ℝ)*e - (j:ℝ)*eq
lemma form_axes (u v : ℝ) (pos : u^2+v^2 ≠ 0) {a b : ℝ} (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ ∀ x y z w : ℝ, x^2+y^2=z^2+w^2 →
      a*((u*x+v*y)*(u*y-v*x))+b*(u*y-v*x)^2 =
      a*((u*z+v*w)*(u*w-v*z))+b*(u*w-v*z)^2 →
      r*(x^2-y^2)+s*(x*y)=r*(z^2-w^2)+s*(z*w) := by
  let U := u^2-v^2
  let V := 2*u*v
  refine ⟨-a*V-b*U, 2*a*U-2*b*V, ?_, ?_⟩
  · by_contra! h
    obtain ⟨x,y⟩ := h
    have den : U^2+V^2 ≠ 0 := by
      rw [show U^2+V^2=(u^2+v^2)^2 by unfold U V; ring]
      exact pow_ne_zero _ pos
    rcases nz with c|c
    · apply c
      apply mul_right_cancel₀ den
      linear_combination -V*x + (U/2)*y
    apply c
    apply mul_right_cancel₀ den
    linear_combination -U*x - (V/2)*y
  intro x y z w h f
  unfold U V
  linear_combination 2*f-b*(u^2+v^2)*h
lemma gram_coords {P : Finset ℝ²} (o e f : ℝ²)
    (grid : ∀ p ∈ P, ∃ i j : ℤ, p=o+i • e+j • f) {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) :
    ∃ i j : ℤ, dist p q^2 = (i:ℝ)^2*(e 0^2+e 1^2)+
      (2:ℝ)*i*j*(e 0*f 0+e 1*f 1)+(j:ℝ)^2*(f 0^2+f 1^2) ∧
      e 0*(p 0-q 0)+e 1*(p 1-q 1)=(i:ℝ)*(e 0^2+e 1^2)+j*(e 0*f 0+e 1*f 1) ∧
      e 0*(p 1-q 1)-e 1*(p 0-q 0)=(j:ℝ)*(e 0*f 1-e 1*f 0) := by
  obtain ⟨a,b,hp⟩ := grid p hp
  obtain ⟨c,d,hq⟩ := grid q hq
  refine ⟨a-c,b-d,?_⟩
  have coord (m : Fin 2) : p m-q m = ((a-c:ℤ):ℝ)*e m+((b-d:ℤ):ℝ)*f m := by
    rw [hp,hq]
    simp only [PiLp.add_apply,PiLp.smul_apply,zsmul_eq_mul,Int.cast_sub]
    ring
  rw [sqdist,coord,coord]
  exact ⟨by ring,by ring,by ring⟩
/-- A Gram matrix with no nonzero real multiple lying in the rational
matrices admits an independent quadratic invariant of each lattice length. -/
theorem irrational_form {P : Finset ℝ²} (o e f : ℝ²) (ind : e 0*f 1-e 1*f 0 ≠ 0)
    (grid : ∀ p ∈ P, ∃ i j : ℤ, p=o+i • e+j • f)
    (irr : ¬ ∃ u v : ℚ, e 0*f 0+e 1*f 1=(u:ℝ)*(e 0^2+e 1^2) ∧
      f 0^2+f 1^2=(v:ℝ)*(e 0^2+e 1^2)) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P,
      dist p q = dist x y →
        a*((p 0-q 0)^2-(p 1-q 1)^2)+b*((p 0-q 0)*(p 1-q 1)) =
        a*((x 0-y 0)^2-(x 1-y 1)^2)+b*((x 0-y 0)*(x 1-y 1)) := by
  let A := e 0^2+e 1^2
  let B := e 0*f 0+e 1*f 1
  let D := e 0*f 1-e 1*f 0
  have pa : A ≠ 0 := by
    unfold A
    intro h
    have z : e 0=0 := by nlinarith [sq_nonneg (e 1)]
    have w : e 1=0 := by nlinarith [sq_nonneg (e 0)]
    exact ind (by rw [z,w]; ring)
  obtain ⟨u,v,nz,pencil⟩ := gram_pencil irr
  have coeff : u*D ≠ 0 ∨ v*A-u*B ≠ 0 := by
    by_cases h : u=0
    · right
      rw [h,zero_mul,sub_zero]
      exact mul_ne_zero (nz.resolve_left (not_not.mpr h)) pa
    exact Or.inl (mul_ne_zero h ind)
  obtain ⟨a,b,non,axis⟩ := form_axes (e 0) (e 1) pa coeff
  refine ⟨a,b,non,?_⟩
  intro p hp q hq x hx y hy same
  obtain ⟨i,j,len,α,β⟩ := gram_coords o e f grid hp hq
  obtain ⟨k,l,len',γ,δ⟩ := gram_coords o e f grid hx hy
  have r := pencil (i^2-k^2) (i*j-k*l) (j^2-l^2) (by
    push_cast
    rw [same] at len
    linarith only [len,len'])
  push_cast at r
  apply axis
  · rw [←sqdist,←sqdist,same]
  rw [α,β,γ,δ]
  change u*D*((i*A+j*B)*(j*D))+(v*A-u*B)*(j*D)^2 =
    u*D*((k*A+l*B)*(l*D))+(v*A-u*B)*(l*D)^2
  linear_combination A*D^2*r

end E100Forms

namespace E100Forms

/-- Every real quadratic form constant on each represented distance
class of a counterexample is a multiple of the Euclidean one. -/
theorem scalar_only {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P:Set ℝ²) < (P.card:ℝ)-1) (a b : ℝ)
    (form : ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
      a*((p 0-q 0)^2-(p 1-q 1)^2)+b*((p 0-q 0)*(p 1-q 1)) =
      a*((x 0-y 0)^2-(x 1-y 1)^2)+b*((x 0-y 0)*(x 1-y 1))) :
    a=0 ∧ b=0 := by
  by_contra no
  obtain ⟨X,Y,xy,read⟩ := determine (a:=a) (b:=b)
    (or_iff_not_imp_left.mpr (fun z h => no ⟨not_not.mp z,h⟩)) form
  exact bad.not_ge (projected_bound s X Y xy read)

/-- The sharp bound on any subset of an oblique lattice whose Gram
matrix is not proportional to a rational matrix, with no occupancy,
aspect ratio, or cardinality constraint. -/
theorem irrational_lattice {P : Finset ℝ²} (s : DistancesSeparated P)
    (o e f : ℝ²) (ind : e 0*f 1-e 1*f 0 ≠ 0)
    (grid : ∀ p ∈ P, ∃ i j : ℤ, p=o+i • e+j • f)
    (irr : ¬ ∃ u v : ℚ, e 0*f 0+e 1*f 1=(u:ℝ)*(e 0^2+e 1^2) ∧
      f 0^2+f 1^2=(v:ℝ)*(e 0^2+e 1^2)) :
    diam (P:Set ℝ²) ≥ (P.card:ℝ)-1 := by
  obtain ⟨a,b,ne,form⟩ := irrational_form o e f ind grid irr
  obtain ⟨X,Y,xy,read⟩ := determine ne form
  exact projected_bound s X Y xy read
end E100Forms

namespace E100Ref
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100

lemma turn_along {a b c d x y : ℝ} (nz : x ≠ 0 ∨ y ≠ 0)
    (u : x*a+y*b=0) (v : x*c+y*d=0) : a*d-b*c=0 := by
  rcases nz with h|h
  · apply mul_left_cancel₀ h
    linear_combination d*u-b*v
  · apply mul_left_cancel₀ h
    linear_combination a*v-c*u

lemma normal_along {a b c d x y : ℝ} (nz : c ≠ 0 ∨ d ≠ 0)
    (u : a*d-b*c=0) (v : x*c+y*d=0) : x*a+y*b=0 := by
  rcases nz with h|h
  · apply mul_left_cancel₀ h
    linear_combination a*v-y*u
  · apply mul_left_cancel₀ h
    linear_combination b*v+x*u

lemma step_ne {u v : ℝ²} (ne : u ≠ v) :
    u 0-v 0 ≠ 0 ∨ u 1-v 1 ≠ 0 := by
  by_contra! e
  apply ne
  ext i
  fin_cases i
  · exact sub_eq_zero.mp e.1
  · exact sub_eq_zero.mp e.2

/-- Every chain of proper doubled midpoints with successive gaps below
one has a single reflection axis. At each midpoint, every pair of points
with that sum is a reflection pair for this same axis. -/
theorem chain_axis {P : Finset ℝ²} (sep : DistancesSeparated P)
    {s t : ℝ²} (st : s ≠ t) (close : dist s t < 1)
    (mt : ∃ a ∈ P, ∃ b ∈ P, t=a+b) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ u : ℝ², Relation.ReflTransGen
        (fun x y : ℝ² => x ≠ y ∧ dist x y < 1 ∧
          ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ x=a+b ∧ (∃ p ∈ P, ∃ q ∈ P, y=p+q)) s u →
      ∀ p ∈ P, ∀ q ∈ P, u=p+q → X p= -X q ∧ Y p=Y q := by
  let a := s 0-t 0
  let b := s 1-t 1
  let r := dist s t
  have pr : 0 < r := dist_pos.mpr st
  have e : r^2=a^2+b^2 := sqdist _ _
  let X : ℝ² → ℝ := fun p => (b*(p 0-s 0/2)-a*(p 1-s 1/2))/r
  let Y : ℝ² → ℝ := fun p => (a*p 0+b*p 1)/r
  refine ⟨X,Y,?_,?_⟩
  · intro p q
    unfold X Y
    rw [sqdist]
    field_simp
    linear_combination 4*((p 0-q 0)^2+(p 1-q 1)^2)*e
  let aligned := fun u : ℝ² => a*(u 1-s 1)-b*(u 0-s 0)=0 ∧
    ∀ p ∈ P, ∀ q ∈ P, u=p+q → (p 0-q 0)*a+(p 1-q 1)*b=0
  intro u chain
  have good : aligned u := by
    induction chain with
    | refl =>
      refine ⟨by ring,?_⟩
      intro p hp q hq eq
      obtain ⟨z,hz,w,hw,tw⟩ := mt
      unfold a b
      rw [eq,tw]
      exact midpoint_normal sep hp hq hz hw (by rwa [←eq,←tw])
    | @tail i j _ step ih =>
      obtain ⟨ne,sm,x,hx,y,hy,diff,ij,jm⟩ := step
      have h := ih.2 _ hx _ hy ij
      have z : a*(i 1-j 1)-b*(i 0-j 0)=0 := by
        obtain ⟨p,hp,q,hq,je⟩ := jm
        refine turn_along (step_ne diff) h ?_
        rw [ij,je]
        exact midpoint_normal sep hx hy hp hq (by rwa [←ij,←je])
      refine ⟨by linarith only [ih.1,z],?_⟩
      intro p hp q hq je
      refine normal_along (step_ne ne) z ?_
      have f := midpoint_normal sep hp hq hx hy (by rw [←ij,←je,dist_comm]; exact sm)
      rw [←ij,←je] at f
      linarith only [f]
  intro p hp q hq eq
  have v := good.1
  rw [eq] at v
  simp only [PiLp.add_apply] at v
  constructor
  · unfold X
    rw [←neg_div,div_left_inj' pr.ne']
    linarith only [v]
  · unfold Y
    rw [div_left_inj' pr.ne']
    linarith only [good.2 _ hp _ hq eq]
end E100Ref

namespace E100Ref
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100
lemma two_sums {P : Finset ℝ²} (sep : DistancesSeparated P)
    {p b q a : ℝ²} (hp : p ∈ P) (hb : b ∈ P) (hq : q ∈ P) (ha : a ∈ P)
    (ne : p+b ≠ q+a) (close : dist (p+b) (q+a) < 1) (proper : p ≠ b) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      X p= -X b ∧ Y p=Y b ∧ X q= -X a ∧ Y q=Y a := by
  obtain ⟨X,Y,xy,h⟩ := chain_axis sep ne close ⟨q,hq,a,ha,rfl⟩
  obtain ⟨u,v⟩ := h _ .refl _ hp _ hb rfl
  exact ⟨X,Y,xy,u,v,h _ (.single ⟨ne,close,p,hp,b,hb,proper,rfl,q,hq,a,ha,rfl⟩) _ hq _ ha rfl⟩

/-- Reflection in the line X=0 exchanges the two edges with their
orientations reversed. The height gap is exactly half the vector error.
The argument allows shared endpoints. -/
theorem reversed {P : Finset ℝ²} (sep : DistancesSeparated P)
    {p q a b : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    (ne : q-p ≠ b-a) (close : dist (q-p) (b-a)<1) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      X p= -X b ∧ Y p=Y b ∧ X q= -X a ∧ Y q=Y a ∧
      2*|Y q-Y p|=dist (q-p) (b-a) ∧ 0 < |Y q-Y p| ∧ |Y q-Y p|<1/2 := by
  have c : dist (p+b) (q+a)=dist (q-p) (b-a) := by
    rw [dist_comm (p+b),dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  have nd : p+b ≠ q+a := dist_pos.mp (c.symm ▸ dist_pos.mpr ne)
  have less := c.trans_lt close
  have ex : ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      X p= -X b ∧ Y p=Y b ∧ X q= -X a ∧ Y q=Y a := by
    by_cases h : p=b
    · have k : q ≠ a := by
        intro g
        subst b a
        have z : p ≠ q := fun e => nd (by rw [e])
        have d : dist (p+p) (q+q)=2*dist p q := by
          rw [dist_eq_norm,dist_eq_norm,show p+p-(q+q)= (2:ℝ) • (p-q) by rw [two_smul]; abel,
            norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have l := sep p q p p hp hq hp hp (by rw [dist_self];exact dist_ne_zero.mpr z)
        rw [dist_self,sub_zero,abs_of_nonneg dist_nonneg] at l
        linarith only [d,l,less]
      obtain ⟨X,Y,xy,i,j,u,v⟩ := two_sums sep hq ha hp hb nd.symm (by rwa [dist_comm]) k
      exact ⟨X,Y,xy,u,v,i,j⟩
    exact two_sums sep hp hb hq ha nd less h
  obtain ⟨X,Y,xy,u,v,i,j⟩ := ex
  have id : dist (p+b) (q+a)^2 =
      dist p q^2+dist p a^2+dist b q^2+dist b a^2-dist p b^2-dist q a^2 := by
    simp only [sqdist,PiLp.add_apply]
    ring
  rw [c,xy p q,xy p a,xy b q,xy b a,xy p b,xy q a,u,v,i,j] at id
  have eq : 2*|Y q-Y p|=dist (q-p) (b-a) := by
    rw [←sq_eq_sq₀ (by positivity) dist_nonneg,mul_pow,sq_abs,j,v]
    linarith only [id]
  exact ⟨X,Y,xy,u,v,i,j,eq,by linarith only [eq,dist_pos.mpr ne],by linarith only [eq,close]⟩
end E100Ref


/-- Sparse spectrum, with a segment shorter than two. -/
def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ n-3 →
    (∀ S ⊆ P, Collinear ℝ (S : Set ℝ²) → c*S.card < n) →
    (∀ S ⊆ P, ∀ o : ℝ², ∀ R : ℝ, (∀ p ∈ S, dist p o=R) → S.card^50 < n^49) →
    (∀ a b : ℝ, (∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
      a*((p 0-q 0)^2-(p 1-q 1)^2)+b*((p 0-q 0)*(p 1-q 1)) =
      a*((x 0-y 0)^2-(x 1-y 1)^2)+b*((x 0-y 0)*(x 1-y 1))) → a=0 ∧ b=0) →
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
    (∀ S ⊆ P, ∀ o : ℝ², ∀ R : ℝ, (∀ p ∈ S, dist p o=R) → S.card^50 < n^49) →
    (∀ a b : ℝ, (∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, ∀ y ∈ P, dist p q = dist x y →
      a*((p 0-q 0)^2-(p 1-q 1)^2)+b*((p 0-q 0)*(p 1-q 1)) =
      a*((x 0-y 0)^2-(x 1-y 1)^2)+b*((x 0-y 0)*(x 1-y 1))) → a=0 ∧ b=0) →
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
    Filter.eventually_ge_atTop 100000,h1,h2,positive_proportion c hc,positive_proportion d hd,occupied_grid,
    Filter.eventually_ge_atTop (10^6000:ℕ)] with
    n hn small large lines1 lines2 grid huge
  intro P hc s hk
  subst n
  have size : 100000 ≤ (P.card : ℝ) := by exact_mod_cast hn
  by_contra! bad
  have circles : ∀ S ⊆ P, ∀ o : ℝ², ∀ R : ℝ, (∀ p ∈ S, dist p o=R) →
      S.card^50 < P.card^49 := by
    intro S sub o R circ
    exact E100Mass.circle_power s huge bad sub circ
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
  · apply bad.not_ge (small P rfl s hk (lines1 P rfl s bad) circles (E100Forms.scalar_only s bad) holes wide _ short)
    intro p hp q hq ne
    by_contra! near
    exact bad.not_ge (almost_unit s size hp hq ne near)
  · apply bad.not_ge (large P rfl s hk (lines2 P rfl s bad) circles (E100Forms.scalar_only s bad) holes wide _)
    intro p hp q hq ne
    exact le_of_not_gt (fun h => short ⟨p,hp,q,hq,ne,h⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R4_H3_R1
