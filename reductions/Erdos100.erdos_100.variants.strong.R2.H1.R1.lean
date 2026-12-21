import OMAReductions.R_Erdos100_erdos_100_variants_strong_R2

-- Reduction Erdos100.erdos_100.variants.strong.R2.H1.R1 of step Erdos100.erdos_100.variants.strong.R2.H1
-- Credit: @PythonProgrammer77

/-
# A quantitative restriction on lines in a counterexample to strong Erdős 100

Suppose m points lie on a line in a noncollinear separated set of
diameter D with k distinct positive distances. Then 6m ≤ D + 4k + 7.

Pin distances at an extremal point of the line subset and at an
off-line point. At most 2(k+1-m) line points give an off-line
distance missing from the first list. On each ray from the foot
of the perpendicular, the remaining points have spacing at least
two by strict contraction and distance separation.
-/
namespace OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1
open scoped EuclideanGeometry RealInnerProductSpace
open Metric Finset Erdos100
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

lemma fiber_bound (P : Finset ℝ²) (f : ℝ² → ℝ) (F : Finset ℝ)
    (hf : ∀ x ∈ P, f x ∈ F) (r : ℕ) :
    2*r*P.card ≤ ((P ×ˢ P).filter (fun t => f t.1=f t.2)).card + F.card*r^2 := by
  classical
  let m := fun d : ℝ => (P.filter (fun x => f x=d)).card
  let B := (P ×ˢ P).filter (fun t => f t.1 = f t.2)
  have count : ∑ d ∈ F, m d = P.card := by
    unfold m
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hf]
  have count2 : ∑ d ∈ F, m d ^ 2 = B.card := by
    have hb : ∀ t ∈ B, f t.1 ∈ F := fun t ht =>
      hf t.1 (mem_product.mp (mem_filter.mp ht).1).1
    have e := sum_card_fiberwise_eq_card_filter B F (fun t => f t.1)
    rw [filter_true_of_mem hb] at e
    rw [← e]
    apply sum_congr rfl
    intro d _
    have sets : B.filter (fun t => f t.1=d) =
        (P.filter (fun x => f x=d)) ×ˢ (P.filter (fun x => f x=d)) := by
      ext t; simp only [B,mem_filter,mem_product]; grind
    rw [sets,card_product,pow_two]
  have h := sum_le_sum (s:=F) (f:=fun d => 2*r*m d) (g:=fun d => m d ^ 2+r^2)
    (fun d _ => by nlinarith [sq_nonneg ((m d:ℤ)-r)])
  rw [← mul_sum,count,sum_add_distrib,count2,sum_const,smul_eq_mul] at h
  exact h

lemma incidence_bound {A : Finset ℝ²} (hn : A.Nonempty) {m : ℕ}
    (cap : ∀ L ⊆ A, Collinear ℝ (L : Set ℝ²) → L.card ≤ m) :
    A.card-1 ≤ (m+1)*{d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard := by
  classical
  let F := (finite_spectrum A).toFinset
  let I := fun p => (A.offDiag.filter (fun t => dist p t.1 = dist p t.2)).card
  have h1 (p : ℝ²) (hp : p ∈ A) :
      2*(m+1)*(A.card-1) ≤ I p + (A.card-1) + F.card*(m+1)^2 := by
    let P := A.erase p
    have cov : ∀ x ∈ P, dist p x ∈ F := by
      intro x hx
      unfold F
      rw [Set.Finite.mem_toFinset]
      exact ⟨p,hp,x,mem_of_mem_erase hx,(mem_erase.mp hx).1.symm,rfl⟩
    have h := fiber_bound P (dist p) F cov (m+1)
    have sub : (P ×ˢ P).filter (fun t => dist p t.1=dist p t.2) ⊆
        (A.offDiag.filter (fun t => dist p t.1=dist p t.2)) ∪ P.diag := by
      intro t ht
      obtain ⟨hxy,eq⟩ := mem_filter.mp ht
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      by_cases e : t.1=t.2
      · exact mem_union_right _ (mem_diag.mpr ⟨hx,e⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_of_mem_erase hx,mem_of_mem_erase hy,e⟩,eq⟩)
    have u := (card_le_card sub).trans (card_union_le _ _)
    rw [diag_card,show P.card=A.card-1 from card_erase_of_mem hp] at u
    rw [show P.card=A.card-1 from card_erase_of_mem hp] at h
    exact h.trans (Nat.add_le_add_right u _)
  have h2 : ∑ p ∈ A, I p ≤ A.offDiag.card*m := by
    unfold I
    simp only [Finset.card_filter]
    rw [sum_comm]
    apply le_trans _ (le_of_eq (sum_const_nat (s:=A.offDiag) (f:=fun _ => m) (fun _ _ => rfl)))
    apply sum_le_sum
    intro t ht
    rw [← Finset.card_filter]
    apply cap _ (filter_subset _ _)
    exact (bisector_line t.1 t.2 (mem_offDiag.mp ht).2.2).subset
      (fun p hp => (mem_filter.mp hp).2)
  have h := sum_le_sum h1
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at h
  rw [offDiag_card, ← Nat.mul_sub_one] at h2
  have endb : (m+1)*(A.card-1) ≤ (m+1)*((m+1)*F.card) := by
    apply Nat.le_of_mul_le_mul_left (c:=A.card) _ (card_pos.mpr hn)
    nlinarith
  rw [Set.ncard_eq_toFinset_card _ (finite_spectrum A)]
  exact Nat.le_of_mul_le_mul_left endb (by omega)


/-- No three collinear. The spectrum has at least (n−1)/3 values. -/
def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    (∀ L ⊆ A, Collinear ℝ (L : Set ℝ²) → L.card ≤ 2) →
    ∀ k : ℕ, k = {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard →
    k < n-1 → n-1 ≤ 3*k → diam (A : Set ℝ²) ≥ (n : ℝ)-1

/-- The largest collinear subset has size m ≥ 3. The two counts
restrict m from opposite sides in terms of the positive spectrum size. -/
def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    ∀ k : ℕ, k = {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard →
    k < n-1 → ∀ m : ℕ, 3 ≤ m →
    (∃ S ⊆ A, Collinear ℝ (S : Set ℝ²) ∧ S.card = m) →
    (∀ L ⊆ A, Collinear ℝ (L : Set ℝ²) → L.card ≤ m) →
    n-1 ≤ (m+1)*k → 6*m < n+4*k+6 →
    diam (A : Set ℝ²) ≥ (n : ℝ)-1

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R2.H1 := by
  classical
  intro first second
  unfold H1 at first
  unfold H2 at second
  filter_upwards [first,second,Filter.eventually_ge_atTop 1] with n a b hn
  intro A ha sep nc spec
  have ne : A.Nonempty := card_pos.mp (by omega)
  let family := A.powerset.filter (fun S : Finset ℝ² => Collinear ℝ (S : Set ℝ²))
  have fam : family.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa using collinear_empty ℝ (ℝ²)⟩⟩
  obtain ⟨S,hS,top⟩ := family.exists_max_image card fam
  have sub := mem_powerset.mp (mem_filter.mp hS).1
  have col : Collinear ℝ (S : Set ℝ²) := (mem_filter.mp hS).2
  have cap : ∀ L ⊆ A, Collinear ℝ (L : Set ℝ²) → L.card ≤ S.card :=
    fun L hL h => top L (mem_filter.mpr ⟨mem_powerset.mpr hL,h⟩)
  by_cases small : S.card ≤ 2
  · have cap2 : ∀ L ⊆ A, Collinear ℝ (L : Set ℝ²) → L.card ≤ 2 :=
      fun L hL h => (cap L hL h).trans small
    apply a A ha sep nc cap2 _ rfl spec
    rw [← ha]
    exact incidence_bound ne cap2
  have lower := incidence_bound ne cap
  rw [ha] at lower
  by_contra! bad
  have upper := line_bound sub sep nc col
  apply bad.not_ge
  apply b A ha sep nc _ rfl spec S.card (by omega) ⟨S,sub,col,rfl⟩ cap lower
  let k := {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard
  change 6*(S.card : ℝ) ≤ diam (A : Set ℝ²)+4*(k : ℝ)+7 at upper
  have h : 6*(S.card : ℝ) < (n : ℝ)+4*(k : ℝ)+6 := by linarith
  exact_mod_cast h

end OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1
