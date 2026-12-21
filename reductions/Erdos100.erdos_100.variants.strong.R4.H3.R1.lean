import OMAReductions.R_Erdos100_erdos_100_variants_strong_R4

-- Reduction Erdos100.erdos_100.variants.strong.R4.H3.R1 of step Erdos100.erdos_100.variants.strong.R4.H3
-- Credit: @PythonProgrammer77

/-
# Two geometric bounds without a spectrum hypothesis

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

/-- Sparse spectrum, with a segment shorter than two. -/
def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ n-3 →
    (∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, 0 ≤ W → (∀ p ∈ P, l ≤ Y p ∧ Y p ≤ l+W) → (n : ℝ) < W^2*4096) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1/10000000000000 < (n : ℝ)^2*(dist p q-1)) →
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q < 2) →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

/-- Sparse spectrum, with every positive distance at least two. -/
def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard ≤ n-3 →
    (∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, 0 ≤ W → (∀ p ∈ P, l ≤ Y p ∧ Y p ≤ l+W) → (n : ℝ) < W^2*4096) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 ≤ dist p q) →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R4.H3 := by
  classical
  intro h1 h2
  filter_upwards [show ∀ᶠ n : ℕ in Filter.atTop, 100000 ≤ n from
    Filter.eventually_ge_atTop 100000,h1,h2] with n hn small large
  intro P hc s hk
  subst n
  have size : 100000 ≤ (P.card : ℝ) := by exact_mod_cast hn
  by_contra! bad
  have wide : ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, 0 ≤ W → (∀ p ∈ P, l ≤ Y p ∧ Y p ≤ l+W) → (P.card : ℝ) < W^2*4096 := by
    intro X Y xy l W hw band
    by_contra! thin
    exact bad.not_ge (strip_bound s X Y xy hw band (by linarith) thin)
  by_cases short : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q < 2
  · apply bad.not_ge (small P rfl s hk wide _ short)
    intro p hp q hq ne
    by_contra! near
    exact bad.not_ge (almost_unit s size hp hq ne near)
  · apply bad.not_ge (large P rfl s hk wide _)
    intro p hp q hq ne
    exact le_of_not_gt (fun h => short ⟨p,hp,q,hq,ne,h⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R4_H3_R1
