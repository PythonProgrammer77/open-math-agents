import OMAReductions.R_Erdos100_erdos_100_variants_strong_R4

-- Reduction Erdos100.erdos_100.variants.strong.R4.H2.R1 of step Erdos100.erdos_100.variants.strong.R4.H2
-- Credit: @PythonProgrammer77

/-
# Angular concentration for the near-maximal positive spectrum

In any counterexample with k = n - 2 positive distance values and shortest distance
1 + a > 1, we have n a³ < 2³⁰. Order distances by counting the values below or
equal to each of them. The excess above rank is monotone and lies in [a,1).
For most points in one sector at a shortest segment the excess increases very
little across the two radii. Concentration of normalized projections then makes
a long chord too close to an integer to belong to the spectrum.
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R4_H2_R1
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


/-- A rank certificate for any finite unit-separated positive spectrum. -/
lemma ranks (F : Finset ℝ) {a D : ℝ}
    (bounds : ∀ x ∈ F, 1 + a ≤ x ∧ x ≤ D)
    (sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y|) :
    ∃ J : ℝ → ℕ, ∃ E : ℝ → ℝ,
      (∀ x ∈ F, x = J x + E x ∧ a ≤ E x ∧ E x ≤ D - F.card) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≤ y → E x ≤ E y) ∧
      (∀ x ∈ F, ∀ y ∈ F, y < x+2 → y-x-1 ≤ E y-E x) := by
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
    have up : J y ≤ J x + 1 := by
      rcases le_total x y with hxy|hyx
      · have g : J y < J x + 2 := by
          exact_mod_cast (show (J y : ℝ) < J x + 2 by linarith [pair x y hx hy hxy])
        omega
      exact le_trans (card_le_card (show I y ⊆ I x from fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ y).trans hyx⟩)) (Nat.le_succ _)
    have uu : (J y : ℝ) ≤ J x + 1 := by exact_mod_cast up
    dsimp only [E]
    linarith

lemma forbidden {i j k : ℕ} {z a : ℝ}
    (lo : (j : ℝ)-i ≤ z) (hi : z < (j : ℝ)-i+a)
    (klo : (k : ℝ)+a ≤ z) (khi : z < (k : ℝ)+1) : False := by
  have h₁ : k+i < j := by exact_mod_cast (show (k : ℝ)+i < j by linarith)
  have h₂ : j < k+i+1 := by exact_mod_cast (show (j : ℝ) < k+i+1 by linarith)
  omega

/-- Two-dimensional packing in the coordinates (excess, scaled projection).
Each fiber of the first binning has an ordinary one-dimensional packing bound. -/
lemma angular_pair {α : Type*} (S : Finset α) (E Z : α → ℝ) {n a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (size : n ≤ 80 * S.card)
    (big : 1048576 ≤ n*a^2)
    (he : ∀ p ∈ S, 0 ≤ E p ∧ E p < 1)
    (hz : ∀ p ∈ S, n - 256 ≤ Z p ∧ Z p ≤ n + 128) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ |E p-E q| < a/2 ∧ |Z p-Z q| < a/8 := by
  classical
  let f := fun p => ⌊2*E p/a⌋₊
  let B := range (⌊2/a⌋₊ + 1)
  have mem (p) (hp : p ∈ S) : f p ∈ B := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(he p hp).2] : 2*E p ≤ 2) ha.le))
  have cap : (B.card : ℝ)*a ≤ 3 := by
    simp only [B,card_range,Nat.cast_add,Nat.cast_one]
    linarith [(le_div_iff₀ ha).mp (Nat.floor_le (show (0:ℝ) ≤ 2/a by positivity))]
  have large : 1048576 ≤ 80*(S.card : ℝ)*a^2 :=
    big.trans (mul_le_mul_of_nonneg_right size (sq_nonneg _))
  have pc : B.card • ((4000:ℝ)/a) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ ha]
    apply le_of_mul_le_mul_right _ ha
    linarith
  obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to mem
    (show B.Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos _)⟩) pc
  let T := S.filter (fun p => f p = b)
  have lim : (4000:ℝ) ≤ T.card*a := (div_le_iff₀ ha).mp hb
  have et (p) (hp : p ∈ T) : (b : ℝ)*a ≤ 2*E p ∧ 2*E p < (b+1 : ℝ)*a := by
    obtain ⟨hs,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact ⟨(le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg
      (by linarith [(he p hs).1] : 0 ≤ 2*E p) ha.le)),
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)⟩
  by_contra! bad
  have packT := interval T Z (r:=a/8) (by positivity) (by
    intro p hp q hq ne
    apply bad p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne
    apply abs_lt.mpr
    obtain ⟨l,u⟩ := et p hp
    obtain ⟨v,w⟩ := et q hq
    constructor <;> linarith)
    (n-256) (n+128) (by linarith) (fun p hp => hz p (mem_filter.mp hp).1)
  linarith

/-- At least n/80 points in one sector have a large radius and a small radial gap. -/
lemma good_radii {α : Type*} (S : Finset α) (d b : α → ℝ) (E : ℝ → ℝ) {n : ℝ}
    (hn : 1024 ≤ n) (size : n ≤ 32*S.card)
    (info : ∀ p ∈ S, 0 ≤ d p ∧ 0 ≤ E (d p) ∧ E (d p) < 1 ∧ b p < d p+2 ∧
      b p-d p-1 ≤ E (b p)-E (d p))
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ |d p-d q|)
    (mono : ∀ p ∈ S, ∀ q ∈ S, d p < d q → E (b p) ≤ E (d q)) :
    ∃ T ⊆ S, n ≤ 80*T.card ∧
      ∀ p ∈ T, n/128 ≤ d p ∧ n*(b p-d p-1) ≤ 128 := by
  classical
  have pos : 0 < n := by linarith
  let U := S.filter (fun p => d p < n/128)
  have countU := interval U d (r:=1) one_pos (fun p hp q hq =>
    sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1) 0 (n/128) (by linarith)
    (fun p hp => ⟨(info p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.le⟩)
  let V := S.filter (fun p => 128 < n*(b p-d p-1))
  have inc (p) (hp : p ∈ V) (q) (hq : q ∈ V) (lt : d p < d q) :
      128 ≤ n*E (d q)-n*E (d p) := by
    obtain ⟨sp,lg⟩ := mem_filter.mp hp
    have he := (info p sp).2.2.2.2
    have hm := mono p sp q (mem_filter.mp hq).1 lt
    linarith [mul_le_mul_of_nonneg_left (show b p-d p-1 ≤ E (d q)-E (d p) by linarith) pos.le]
  have countV := interval V (fun p => n*E (d p)) (r:=128) (by norm_num) (by
    intro p hp q hq ne
    apply le_abs.mpr
    rcases lt_trichotomy (d p) (d q) with hl|eq|hl
    · right; linarith [inc p hp q hq hl]
    · have h := sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne
      simp [eq] at h; linarith
    · exact Or.inl (inc q hq p hp hl))
    0 n (by linarith) (by
      intro p hp
      obtain ⟨_,l,u,_⟩ := info p (mem_filter.mp hp).1
      exact ⟨mul_nonneg pos.le l,mul_le_of_le_one_right pos.le u.le⟩)
  let T := S \ (U ∪ V)
  refine ⟨T,sdiff_subset,?_,?_⟩
  · have sum := card_sdiff_add_card_eq_card (show U ∪ V ⊆ S from
      union_subset (filter_subset _ _) (filter_subset _ _))
    have c : (S.card : ℝ) ≤ T.card + (U.card + (V.card : ℝ)) := by
      exact_mod_cast (show S.card ≤ T.card + (U.card + V.card) by
        have h := card_union_le U V
        unfold T; omega)
    linarith
  · intro p hp
    obtain ⟨hs,hnot⟩ := mem_sdiff.mp hp
    exact ⟨le_of_not_gt (fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩))),
      le_of_not_gt (fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)))⟩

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

lemma radial_unique {d b d' b' r x y x' y' w : ℝ}
    (lo : 1 ≤ b-d) (hi : b-d < 2) (lo' : 1 ≤ b'-d') (hi' : b'-d' < 2)
    (sep : b ≠ b' → 1 ≤ |b-b'|)
    (cx : 2*x = b^2-d^2-r^2) (cx' : 2*x' = b'^2-d'^2-r^2)
    (cy : x^2 + y^2 = r^2*d^2) (cy' : x'^2 + y'^2 = r^2*d'^2)
    (side : y < 0 ↔ y' < 0)
    (ch : r^2*w^2 = (x-x')^2 + (y-y')^2) (pr : 0 < r) (pw : 0 < w) : d ≠ d' := by
  rintro rfl
  have eq : b = b' := by
    by_contra ne
    rcases le_abs.mp (sep ne) with hh|hh <;> linarith
  subst b'
  have xx : x = x' := by linarith
  subst x'
  have yy : y = y' := abs_inj (by linarith) side
  rw [yy] at ch
  have pos : 0 < r^2*w^2 := by positivity
  linarith

/-- Work at scale n*r. This avoids square roots and inverse trigonometric functions. -/
lemma project {a n d b x y z q : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hn : 1024 ≤ n) (hna : 1024 ≤ n*a)
    (far : n/128 ≤ d) (lo : 1 ≤ b-d) (hi : b-d ≤ 1+a)
    (little : n*(b-d-1) ≤ 128)
    (cx : 2*x = b^2-d^2-(1+a)^2) (cy : x^2+y^2 = (1+a)^2*d^2)
    (ex : z*d = n*x) (ey : q*d = n*y) :
    n-256 ≤ z ∧ z ≤ n+128 ∧ z^2+q^2 = n^2*(1+a)^2 ∧ n^2*a ≤ q^2 := by
  have pn : 0 < n := by linarith
  have pd : 0 < d := by linarith
  have eq : (n*(b-d)-z)*(2*d) = n*((1+a)^2-(b-d)^2) := by
    linear_combination -n*cx - 2*ex
  have rangeD : 0 ≤ (1+a)^2-(b-d)^2 ∧ (1+a)^2-(b-d)^2 ≤ 4 := by
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (b-d)]
  have top : z ≤ n+128 := by
    have h := mul_nonneg pn.le rangeD.1
    rw [← eq] at h
    have h' := nonneg_of_mul_nonneg_left h (by linarith : 0 < 2*d)
    linarith
  have bot : n-256 ≤ z := by
    have h := mul_le_mul_of_nonneg_left rangeD.2 pn.le
    rw [← eq] at h
    have hh : n*(b-d)-z ≤ 256 := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < 2*d)
      linarith
    linarith [mul_le_mul_of_nonneg_left lo pn.le]
  have circ : z^2+q^2 = n^2*(1+a)^2 := by
    apply mul_right_cancel₀ (show d^2 ≠ 0 by positivity)
    linear_combination (z*d+n*x)*ex + (q*d+n*y)*ey + n^2*cy
  refine ⟨bot,top,circ,?_⟩
  have z2 := (sq_le_sq₀ (by linarith : 0 ≤ z) (by linarith : 0 ≤ n+128)).mpr top
  linarith [mul_le_mul_of_nonneg_left hna pn.le, sq_nonneg (n*a)]

lemma direction_close {n a z z' q q' : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hn : 1024 ≤ n)
    (zl : n-256 ≤ z) (zu : z ≤ n+128) (zl' : n-256 ≤ z') (zu' : z' ≤ n+128)
    (c : z^2+q^2 = n^2*(1+a)^2) (c' : z'^2+q'^2 = n^2*(1+a)^2)
    (l : n^2*a ≤ q^2) (side : q < 0 ↔ q' < 0) (distZ : |z-z'| < a/8) :
    (z-z')^2+(q-q')^2 < a := by
  have side' : 0 ≤ q*q' := by
    by_cases h : q < 0
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (side.mp h).le
    exact mul_nonneg (le_of_not_gt h) (le_of_not_gt (mt side.mpr h))
  have low : n^2*a ≤ (q+q')^2 := by linarith [sq_nonneg q']
  have up : (z+z')^2 ≤ (4*n)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have eq : (q-q')^2*(q+q')^2 = (z-z')^2*(z+z')^2 := by
    linear_combination (q^2-q'^2-z^2+z'^2)*(c-c')
  have v : a*(q-q')^2 ≤ 16*(z-z')^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2 from sq_pos_of_pos (by linarith))
    linarith [mul_le_mul_of_nonneg_left low (sq_nonneg (q-q')),
      mul_le_mul_of_nonneg_left up (sq_nonneg (z-z'))]
  have small := (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ a/8)).mpr distZ
  rw [sq_abs] at small
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith [mul_le_mul_of_nonneg_right ha'.le (sq_nonneg (z-z')),sq_pos_of_pos ha]

lemma chord_eq {n r d e x y u v z q w t s : ℝ}
    (h : r^2*s^2 = (x-u)^2+(y-v)^2)
    (cx : z^2+q^2 = n^2*r^2) (cu : w^2+t^2 = n^2*r^2)
    (ex : z*d = n*x) (ey : q*d = n*y) (eu : w*e = n*u) (ev : t*e = n*v) :
    n^2*r^2*(s^2-(e-d)^2) = d*e*((z-w)^2+(q-t)^2) := by
  have g : n^2*r^2*s^2 = (z*d-w*e)^2+(q*d-t*e)^2 := by
    rw [ex,ey,eu,ev]
    linear_combination n^2*h
  linear_combination g + (d^2-d*e)*cx + (e^2-d*e)*cu

lemma chord_small {n a d e s C : ℝ}
    (ha : 0 < a) (pn : 0 < n) (pd : 0 ≤ d) (pd' : 0 ≤ e) (hd : d ≤ n) (he : e ≤ n)
    (gap : 1 ≤ e-d) (close : C < a)
    (ch : n^2*(1+a)^2*(s^2-(e-d)^2) = d*e*C) :
    s < e-d+a/2 := by
  by_contra! bad
  have H : a ≤ s^2-(e-d)^2 := by
    nlinarith [mul_nonneg
      (show 0 ≤ s-(e-d)-a/2 by linarith) (show 0 ≤ s+(e-d) by linarith),
      mul_le_mul_of_nonneg_left (show 2 ≤ s+(e-d) by linarith) ha.le]
  have up : d*e*C < n^2*a := by
    rcases lt_or_eq_of_le (mul_nonneg pd pd') with pos|zero
    · exact (mul_lt_mul_of_pos_left close pos).trans_le (mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_mul hd he pd' pn.le) ha.le)
    rw [← zero,zero_mul]; positivity
  have nn : n^2 ≤ n^2*(1+a)^2 := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  exact up.not_ge (ch ▸ (mul_le_mul nn H ha.le (by positivity)))

set_option maxHeartbeats 1500000 in
theorem angular_bound {P : Finset ℝ²} {u v : ℝ²}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) (s : DistancesSeparated P)
    (hmin : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q)
    (hk : {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = P.card-2)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    (P.card : ℝ)*(dist u v-1)^2 < 1048576 := by
  classical
  let F := (finite_spectrum P).toFinset
  let n := (P.card : ℝ)
  let a := dist u v-1
  let D := diam (P : Set ℝ²)
  have pn0 : 0 ≤ n := by unfold n; positivity
  have ha0 : 0 ≤ a := sub_nonneg.mpr (positive_gap s hu hv hne)
  have hc : 2 ≤ P.card := one_lt_card.mpr ⟨u,hu,v,hv,hne⟩
  have sc : (F.card : ℝ) = n-2 := by
    rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
    change F.card = _ at hk
    rw [hk,Nat.cast_sub hc,Nat.cast_ofNat]
  have loss : D - F.card < 1 := by
    change D < n-1 at bad
    linarith
  have spec {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) : dist p q ∈ F := by
    unfold F
    rw [Set.Finite.mem_toFinset]
    exact ⟨p,hp,q,hq,ne,rfl⟩
  have bounds : ∀ x ∈ F, 1+a ≤ x ∧ x ≤ D := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p,hp,q,hq,ne,rfl⟩ := hx
    exact ⟨by unfold a; linarith [hmin p hp q hq ne],
      dist_le_diam_of_mem P.finite_toSet.isBounded hp hq⟩
  have sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y| := by
    intro x hx y hy ne
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨p,hp,q,hq,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s p q i j hp hq hi hj ne
  obtain ⟨J,E,rank,mono,small⟩ := ranks F bounds sep
  have ha' := (rank _ (spec hu hv hne)).2.1.trans_lt
    ((rank _ (spec hu hv hne)).2.2.trans_lt loss)
  change n*a^2 < 1048576
  by_contra! big
  have ha : 0 < a := by
    rcases ha0.eq_or_lt with e|e
    · rw [← e] at big; norm_num at big
    exact e
  have hna : 1024 ≤ n*a := by
    linarith only [big,mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) pn0]
  have hn : 1024 ≤ n := hna.trans (mul_le_of_le_one_right pn0 ha'.le)
  have pn : 0 < n := by linarith
  obtain ⟨A,hA,B,hB,hAB,S,subS,manyS,closer⟩ := orient hu hv hne s (by unfold n at hn; exact_mod_cast hn) bad
  have hr : dist A B = 1+a := by unfold a; linarith
  obtain ⟨X,Y,metric,circ,proj⟩ := chart A B hr
  obtain ⟨U,subU,manyU,side⟩ := same_side S Y
  have sub : U ⊆ P := subU.trans subS
  let d := fun p => dist p A
  let b := fun p => dist p B
  have data (p) (hp : p ∈ U) : 0 < d p ∧ d p ∈ F ∧ b p ∈ F ∧
      1 ≤ b p-d p ∧ b p-d p ≤ 1+a ∧ b p < d p+2 := by
    obtain ⟨pd,lt⟩ := closer p (subU hp)
    have dm := spec (sub hp) hA (dist_pos.mp pd)
    have bm := spec (sub hp) hB (dist_pos.mp (pd.trans lt))
    have low := sep _ bm _ dm lt.ne'
    rw [abs_of_pos (sub_pos.mpr lt)] at low
    have high := dist_triangle p A B
    rw [hr] at high
    unfold d b
    exact ⟨pd,dm,bm,low,by linarith,by linarith⟩
  have gap (p) (hp : p ∈ U) (q) (hq : q ∈ U) (ne : p ≠ q) : 1 ≤ |d p-d q| := by
    obtain ⟨_,dm,bm,lb,ub,_⟩ := data p hp
    obtain ⟨_,dm',bm',lb',ub',_⟩ := data q hq
    apply sep _ dm _ dm'
    exact radial_unique lb (ub.trans_lt (by linarith)) lb' (ub'.trans_lt (by linarith))
      (sep _ bm _ bm') (proj p) (proj q) (circ p) (circ q) (side p hp q hq)
      (metric p q) (by linarith) (dist_pos.mpr ne)
  have many : n ≤ 32*U.card := by
    unfold n
    exact_mod_cast (show P.card ≤ 32*U.card by omega)
  obtain ⟨T,subT,manyT,good⟩ := good_radii U d b E hn many (by
    intro p hp
    obtain ⟨pd,dm,bm,_,_,lt⟩ := data p hp
    exact ⟨pd.le,ha0.trans (rank _ dm).2.1,(rank _ dm).2.2.trans_lt loss,lt,
      small _ dm _ bm lt⟩) gap (by
    intro p hp q hq lt
    obtain ⟨_,dm,bm,lb,_,up⟩ := data p hp
    obtain ⟨_,dm',_⟩ := data q hq
    apply mono _ bm _ dm'
    by_contra! h
    have one := sep _ bm _ dm' h.ne'
    have two := sep _ dm' _ dm lt.ne'
    rw [abs_of_pos (sub_pos.mpr h)] at one
    rw [abs_of_pos (sub_pos.mpr lt)] at two
    linarith)
  let Z := fun p => n*X p/d p
  let Q := fun p => n*Y p/d p
  have ex (p) (hp : p ∈ T) : Z p*d p = n*X p :=
    div_mul_cancel₀ _ (data p (subT hp)).1.ne'
  have ey (p) (hp : p ∈ T) : Q p*d p = n*Y p :=
    div_mul_cancel₀ _ (data p (subT hp)).1.ne'
  have profile (p) (hp : p ∈ T) : n-256 ≤ Z p ∧ Z p ≤ n+128 ∧
      Z p^2 + Q p^2 = n^2*(1+a)^2 ∧ n^2*a ≤ Q p^2 := by
    obtain ⟨_,_,_,lb,ub,_⟩ := data p (subT hp)
    exact project ha ha' hn hna (good p hp).1 lb ub (good p hp).2
      (proj p) (circ p) (ex p hp) (ey p hp)
  have qsign (p) (hp : p ∈ T) : Q p < 0 ↔ Y p < 0 := by
    rw [← mul_lt_mul_iff_left₀ (data p (subT hp)).1,ey p hp,zero_mul,
        ← mul_zero n, mul_lt_mul_iff_right₀ pn,mul_zero]
  have no (p) (hp : p ∈ T) (q) (hq : q ∈ T) (ne : p ≠ q) (lt : d p ≤ d q)
      (ec : |E (d p)-E (d q)| < a/2) (zc : |Z p-Z q| < a/8) : False := by
    obtain ⟨pd,dm,_⟩ := data p (subT hp)
    obtain ⟨pd',dm',_⟩ := data q (subT hq)
    obtain ⟨l,u',c,v'⟩ := profile p hp
    obtain ⟨l',u'',c',_⟩ := profile q hq
    have sc' := (qsign p hp).trans ((side p (subT hp) q (subT hq)).trans (qsign q hq).symm)
    have close := direction_close ha ha' hn l u' l' u'' c c' v' sc' zc
    have ch := chord_eq (metric p q) c c' (ex p hp) (ey p hp) (ex q hq) (ey q hq)
    have g := gap q (subT hq) p (subT hp) ne.symm
    rw [abs_of_nonneg (sub_nonneg.mpr lt)] at g
    have dn : D ≤ n := by change D < n-1 at bad; linarith
    have upper := chord_small ha pn pd.le pd'.le ((bounds _ dm).2.trans dn)
      ((bounds _ dm').2.trans dn) g close ch
    have low : d q ≤ dist p q + d p := dist_triangle_left q A p
    have mm := mono _ dm _ dm' lt
    have ee := (abs_lt.mp ec).1
    have rp := (rank _ dm).1
    have rq := (rank _ dm').1
    obtain ⟨rv,lv,uv⟩ := rank _ (spec (sub (subT hp)) (sub (subT hq)) ne)
    apply forbidden (i:=J (d p)) (j:=J (d q)) (k:=J (dist p q)) (z:=dist p q) (a:=a)
    · linarith only [rp,rq,low,mm]
    · linarith only [rp,rq,upper,ee]
    · linarith only [rv,lv]
    · linarith only [rv,uv,loss]
  obtain ⟨p,hp,q,hq,ne,ec,zc⟩ := angular_pair T (fun p => E (d p)) Z ha ha' manyT big
    (fun p hp => by
      have h := (rank _ (data p (subT hp)).2.1).2
      exact ⟨ha0.trans h.1,h.2.trans_lt loss⟩)
    (fun p hp => ⟨(profile p hp).1,(profile p hp).2.1⟩)
  rcases le_total (d p) (d q) with le|le
  · exact no p hp q hq ne le ec zc
  exact no q hq p hp ne.symm le (by rw [abs_sub_comm]; exact ec)
    (by rw [abs_sub_comm]; exact zc)

/-- The requested cubic estimate, with slack in the constant. -/
theorem cubic_bound {P : Finset ℝ²} {u v : ℝ²}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) (s : DistancesSeparated P)
    (hmin : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q)
    (hk : {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = P.card-2)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    (P.card : ℝ)*(dist u v-1)^3 < 2^30 := by
  have b := angular_bound hu hv hne s hmin hk bad
  have hc : 2 ≤ P.card := one_lt_card.mpr ⟨u,hu,v,hv,hne⟩
  let F := (finite_spectrum P).toFinset
  rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
  change F.card = P.card-2 at hk
  have top := interval F id (r:=1) one_pos (by
    intro x hx y hy ne
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨p,hp,q,hq,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s p q i j hp hq hi hj ne) (dist u v) (diam (P : Set ℝ²))
    (by linarith [show dist u v ≤ diam (P : Set ℝ²) from
      dist_le_diam_of_mem P.finite_toSet.isBounded hu hv]) (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨p,hp,q,hq,ne,rfl⟩ := hx
      exact ⟨hmin p hp q hq ne, dist_le_diam_of_mem P.finite_toSet.isBounded hp hq⟩)
  rw [hk,Nat.cast_sub hc,Nat.cast_ofNat] at top
  have h : dist u v-1 ≤ 1 := by linarith
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (P.card : ℝ)*(dist u v-1)^2 by positivity)
  linarith only [b,m]

/-- Bounded n(r-1). Off-bisector points are confined to a strip of width O(√n). -/
def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = n-2 →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q) →
    1 < dist u v → (n : ℝ)*(dist u v-1) ≤ 1024 →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

/-- Outside that strip regime only a much shorter range of possible minima remains. -/
def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = n-2 →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q) →
    1 < dist u v → 1024 < (n : ℝ)*(dist u v-1) →
    (n : ℝ)*(dist u v-1)^2 < 1048576 →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R4.H2 := by
  classical
  intro h1 h2
  filter_upwards [show ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n from Filter.eventually_ge_atTop 2,
    h1,h2] with n hn small large
  intro P hc s hk hunit
  subst n
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp hn
  let F := (finite_spectrum P).toFinset
  have neF : F.Nonempty := by
    refine ⟨dist p q,?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨p,hp,q,hq,ne,rfl⟩
  have m := F.min'_mem neF
  rw [Set.Finite.mem_toFinset] at m
  obtain ⟨u,hu,v,hv,uv,eq⟩ := m
  have mn : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist u v ≤ dist x y := by
    intro x hx y hy xy
    rw [← eq]
    apply min'_le
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,xy,rfl⟩
  have gt : 1 < dist u v := lt_of_le_of_ne (positive_gap s hu hv uv)
    (fun e => hunit ⟨u,hu,v,hv,uv,e⟩)
  rcases le_or_gt ((P.card : ℝ)*(dist u v-1)) 1024 with lo|hi
  · exact small P rfl s hk u hu v hv uv mn gt lo
  by_contra! bad
  exact bad.not_ge (large P rfl s hk u hu v hv uv mn gt hi
    (angular_bound hu hv uv s mn hk bad))

end OMA.R_Erdos100_erdos_100_variants_strong_R4_H2_R1
