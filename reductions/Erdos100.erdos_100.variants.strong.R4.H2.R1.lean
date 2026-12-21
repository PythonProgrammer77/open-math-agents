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

-- The following circle estimates are independent of the spectrum deficit.
-- They also constrain both remaining cases of the angular argument.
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

lemma count_bins {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β)
    (f : α → β) (maps : ∀ p ∈ S, f p ∈ B) {M : ℝ}
    (cnt : ∀ i ∈ B, ((S.filter (fun p => f p = i)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ B.card*M := by
  have h := sum_le_sum cnt
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise maps,sum_const,nsmul_eq_mul] at h
  exact h

lemma bucket {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β) (nb : B.Nonempty)
    (f : α → β) (mem : ∀ p ∈ S, f p ∈ B) :
    ∃ T ⊆ S, S.card ≤ B.card*T.card ∧ ∃ b ∈ B, ∀ p ∈ T, f p = b := by
  classical
  obtain ⟨b,hb,m⟩ := B.exists_max_image (fun z => (S.filter (fun p => f p=z)).card) nb
  refine ⟨_,filter_subset _ S,?_,b,hb,fun p hp => (mem_filter.mp hp).2⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to mem _ m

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

lemma radius_count {A S : Finset ℝ²} (sub : S ⊆ A) (s : DistancesSeparated A)
    {o : ℝ²} {R n T t : ℝ} (hn : 0 < n) (pt : 1 ≤ T) (rt : T < 2*R)
    (circ : ∀ x ∈ S, dist x o=R) (top : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ n)
    (non : ∀ x ∈ A, 0 < dist o x)
    (ht : 1 ≤ t) (many : 2*n ≤ t*S.card)
    (size : 32*t^2*(4*n+T*(1+2*T^2)) ≤ T*n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F) :
    ((A.image (dist o)).card : ℝ) ≤ 2*t^2 := by
  classical
  let I := A.image (dist o)
  have repr (r) (hr : r ∈ I) : ∃ p ∈ A, dist o p=r := mem_image.mp hr
  choose! p hp dp using repr
  let L := fun r => S.image (dist (p r))
  have ss : DistancesSeparated S := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  refine list_count I L F hn ht cnt ?_ ?_ ?_
  · intro x hx z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact all _ (hp x hx) a (sub ha)
  · intro x hx
    have h : (S.card : ℝ) ≤ 2*(L x).card := by
      unfold L
      exact_mod_cast circle_list circ (non _ (hp _ hx))
    linarith only [many,mul_le_mul_of_nonneg_left h (zero_le_one.trans ht)]
  intro x hx y hy ne
  have d : dist o (p x) ≠ dist o (p y) := by rw [dp x hx,dp y hy]; exact ne
  have h := circle_overlap ss hn.le pt rt circ (fun a ha b hb => top a (sub ha) b (sub hb))
    d (non _ (hp _ hx)) (non _ (hp _ hy))
  unfold L
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le pt)
  linarith only [size,mul_le_mul_of_nonneg_left h (sq_nonneg t)]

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

lemma coord_bound {a b c d R : ℝ} (pr : 0 < R)
    (p : a^2+b^2=R^2*R^2) (q : c^2+d^2=R^2*R^2)
    (h : 2*a ≤ -R^2) (k : 2*c ≤ -R^2) : |a-c| ≤ 2*|b-d| := by
  have le : R^2 ≤ |a+c| := le_abs.mpr (Or.inr (by linarith only [h,k]))
  have t : |b+d| ≤ 2*R^2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [p,q,sq_nonneg (b-d),sq_nonneg a,sq_nonneg c]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pr)
  calc
    _ ≤ |a+c| * |a-c| := mul_le_mul_of_nonneg_right le (abs_nonneg _)
    _ = |b+d| * |b-d| := by
      rw [← abs_mul,← abs_mul,show (a+c)*(a-c)= -((b+d)*(b-d)) by linarith only [p,q],abs_neg]
    _ ≤ 2*R^2*|b-d| := mul_le_mul_of_nonneg_right t (abs_nonneg _)
    _ = _ := by ring

lemma arc_projection {S : Finset ℝ²} (ne : S.Nonempty) {o : ℝ²} {R n : ℝ}
    (big : n < R) (circ : ∀ a ∈ S, dist a o=R)
    (top : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ n) :
    ∃ f : ℝ² → ℝ, ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ |f a-f b| ∧ |f a-f b| ≤ 3*n := by
  obtain ⟨x,hx⟩ := ne
  have pr := dist_nonneg.trans_lt ((top x hx x hx).trans_lt big)
  obtain ⟨X,Y,m,c,l⟩ := chart o x ((dist_comm _ _).trans (circ _ hx))
  have pt (z) (hz : z ∈ S) : X z^2+Y z^2=R^2*R^2 ∧ 2*X z ≤ -R^2 := by
    have p := c z
    have h := l z
    rw [circ _ hz] at h p
    exact ⟨p,by linarith only [h,pow_le_pow_left₀ dist_nonneg ((top z hz x hx).trans big.le) 2]⟩
  refine ⟨fun a => 3*Y a/R,?_⟩
  intro a ha b hb
  have e := coord_bound pr (pt a ha).1 (pt b hb).1 (pt a ha).2 (pt b hb).2
  rw [div_sub_div_same,←mul_sub,abs_div,abs_of_pos pr,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    le_div_iff₀ pr,div_le_iff₀ pr]
  have nn := dist_nonneg.trans (top a ha b hb)
  have t := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [mul_pow,sq_abs,sq_abs] at t
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,sq_abs]
    linarith only [t,m a b,sq_nonneg (Y a-Y b)]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,mul_pow,sq_abs]
  linarith only [m a b,sq_nonneg (X a-X b),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (top a ha b hb) 2) (sq_nonneg R)]

lemma scale_turn {o x y : ℝ²} {c t : ℝ} (ct : c^2+t^2=1)
    (u : y 0-o 0=c*(x 0-o 0)-t*(x 1-o 1))
    (v : y 1-o 1=t*(x 0-o 0)+c*(x 1-o 1)) :
    dist x y^2 = 2*(1-c)*dist x o^2 := by
  rw [sqdist,sqdist,show x 0-y 0=(x 0-o 0)-(y 0-o 0) by ring,
    show x 1-y 1=(x 1-o 1)-(y 1-o 1) by ring,u,v]
  linear_combination ((x 0-o 0)^2+(x 1-o 1)^2)*ct

lemma cross_ratio {a b x y o : ℝ²} {R r : ℝ} (pr : 0 < R) (sr : 0 < r)
    (ha : dist a o=R) (hb : dist b o=r) (hx : dist x o=R) (hy : dist y o=r)
    (h : dist a b=dist x y)
    (sign : (a 0-o 0)*(b 1-o 1)-(a 1-o 1)*(b 0-o 0)<0 ↔
      (x 0-o 0)*(y 1-o 1)-(x 1-o 1)*(y 0-o 0)<0) :
    dist a x*r=dist b y*R := by
  have pa : 0 < (a 0-o 0)^2+(a 1-o 1)^2 := by rw [←sqdist,ha]; positivity
  have e : (x 0-o 0)^2+(x 1-o 1)^2=(a 0-o 0)^2+(a 1-o 1)^2 := by
    rw [←sqdist,←sqdist,ha,hx]
  obtain ⟨c,t,ct,u,v,map⟩ := base_rotation pa e
  obtain ⟨l,k⟩ := map _ _ _ _ (by rw [←sqdist,←sqdist,hb,hy]) (by
    have g : dist a b^2=dist x y^2 := by rw [h]
    rw [sqdist,sqdist] at g
    linear_combination g) sign
  rw [← sq_eq_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,scale_turn ct u v,
    scale_turn ct l k,ha,hb]
  ring

lemma cross_spacing {A : Finset ℝ²} (s : DistancesSeparated A)
    {o : ℝ²} {R r n m : ℝ} (pr : 0 < R) (_sr : 0 < r) (pos : 0 < n)
    (ne : R ≠ r) (big : m*n ≤ R)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n)
    {a b x y : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (aa : dist a o=R) (bb : dist b o=r)
    (d : dist a x*r=dist b y*R) (sep : (a,b) ≠ (x,y)) :
    m ≤ dist a x := by
  have diff : dist a x ≠ dist b y := by
    intro h
    have z : dist a x=0 := by
      by_contra nz
      exact ne (mul_left_cancel₀ nz (by rw [d,←h]))
    exact sep (Prod.ext (dist_eq_zero.mp z) (dist_eq_zero.mp (h.symm.trans z)))
  have low := s a x b y ha hx hb hy diff
  have high : |R-r| ≤ n := by
    rw [←aa,←bb]
    exact (abs_dist_sub_le a b o).trans (top a ha b hb)
  have eq : R*(dist a x-dist b y)=dist a x*(R-r) := by linarith only [d]
  have z := congrArg abs eq
  rw [abs_mul,abs_mul,abs_of_pos pr,abs_of_nonneg dist_nonneg] at z
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ R := big
    _ ≤ R*|dist a x-dist b y| := le_mul_of_one_le_right pr.le low
    _ = _ := z
    _ ≤ _ := mul_le_mul_of_nonneg_left high dist_nonneg

lemma two_radii {A S U : Finset ℝ²} (s : DistancesSeparated A)
    (sub : S ⊆ A) (sub' : U ⊆ A) (non : S.Nonempty)
    {o : ℝ²} {R r n m : ℝ} (big : m*n ≤ R) (far : n < R) (sr : 0 < r)
    (pos : 0 < n) (pm : 0 < m) (ne : R ≠ r)
    (circ : ∀ a ∈ S, dist a o=R) (circ' : ∀ a ∈ U, dist a o=r)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F) :
    m*S.card*U.card ≤ 2*n*(3*n+m) := by
  classical
  obtain ⟨f,ctrl⟩ := arc_projection non far circ (fun a ha b hb => top _ (sub ha) _ (sub hb))
  let code := fun z : ℝ² × ℝ² =>
    (dist z.1 z.2,decide ((z.1 0-o 0)*(z.2 1-o 1)-(z.1 1-o 1)*(z.2 0-o 0)<0))
  have pv : 0 < R := pos.trans far
  have bnd : ((S ×ˢ U).card : ℝ) ≤ ((F ×ˢ (univ : Finset Bool)).card : ℝ)*((3*n+m)/m) := by
    refine count_bins (S ×ˢ U) _ code (fun z hz => mem_product.mpr
      ⟨all _ (sub (mem_product.mp hz).1) _ (sub' (mem_product.mp hz).2),mem_univ _⟩) ?_
    intro i _
    rw [le_div_iff₀ pm,mul_comm]
    refine pack _ (fun z => f z.1) pm (show 0 ≤ 3*n by positivity) ?_ ?_
    · rintro ⟨a,b⟩ ha ⟨x,y⟩ hx diff
      obtain ⟨h,k⟩ := mem_filter.mp ha
      obtain ⟨j,l⟩ := mem_filter.mp hx
      obtain ⟨ap,bp⟩ := mem_product.mp h
      obtain ⟨xp,yp⟩ := mem_product.mp j
      have e := k.trans l.symm
      simp only [code,Prod.mk.injEq,decide_eq_decide] at e
      have eq := cross_ratio pv sr (circ a ap) (circ' b bp) (circ x xp) (circ' y yp) e.1 e.2
      exact (cross_spacing s pv sr pos ne big top (sub ap) (sub' bp) (sub xp) (sub' yp)
        (circ a ap) (circ' b bp) eq diff).trans (ctrl a ap x xp).1
    intro z hz w hw
    exact (ctrl _ (mem_product.mp (mem_filter.mp hz).1).1 _ (mem_product.mp (mem_filter.mp hw).1).1).2
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat,
    ← mul_div_assoc,le_div_iff₀ pm] at bnd
  linarith only [bnd,mul_le_mul_of_nonneg_right cnt (show 0 ≤ 3*n+m by positivity)]

lemma circle_mass {A S : Finset ℝ²} (s : DistancesSeparated A)
    (sub : S ⊆ A) (non : S.Nonempty)
    {o : ℝ²} {R n t : ℝ} (big : 100*t^3*n ≤ R) (far : n < R)
    (pos : 0 < n) (ht : 1 ≤ t) (size : 100*t^3 ≤ n)
    (circ : ∀ a ∈ S, dist a o=R) (full : ∀ x ∈ A, dist x o=R → x ∈ S)
    (none : ∀ x ∈ A, 0 < dist o x)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F)
    (many : 2*n ≤ t*S.card) (num : ((A.image (dist o)).card : ℝ) ≤ 2*t^2)
    (an : (A.card : ℝ) = n) : 3*n ≤ 4*S.card := by
  classical
  have tp := zero_lt_one.trans_le ht
  obtain ⟨a,ha⟩ := non
  have ne : (A.image (dist o)).Nonempty := ⟨_,mem_image_of_mem _ (sub ha)⟩
  obtain ⟨U,inc,k,r,hr,cr⟩ := bucket (A \ S) _ ne (dist o)
    (fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1)
  have su : U ⊆ A := inc.trans sdiff_subset
  have out : ((A \ S).card : ℝ) + S.card = n := by
    rw [←an,←Nat.cast_add,card_sdiff_add_card_eq_card sub]
  have up : ((A \ S).card : ℝ) ≤ 2*t^2*U.card :=
    (show ((A \ S).card : ℝ) ≤ (A.image (dist o)).card*(U.card : ℝ) by exact_mod_cast k).trans
      (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg _))
  by_contra! small
  have lo : n ≤ 8*t^2*U.card := by linarith only [up,out,small]
  have un : U.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,mul_zero] at lo
    exact pos.not_ge lo
  obtain ⟨x,hx⟩ := un
  have c (y) (hy : y ∈ U) : dist y o=r := (dist_comm _ _).trans (cr y hy)
  have pr : 0 < r := (none x (su hx)).trans_eq (cr x hx)
  have d : R ≠ r := fun e => (mem_sdiff.mp (inc hx)).2 (full x (su hx) ((c x hx).trans e.symm))
  have m := two_radii s sub su ⟨a,ha⟩ big far pr pos (by positivity) d circ c top cnt all
  have prod := mul_le_mul many lo pos.le (by positivity)
  linarith only [prod,m,mul_le_mul_of_nonneg_left size pos.le,sq_pos_of_pos pos]

lemma dominant_arc {A S : Finset ℝ²} (s : DistancesSeparated A)
    (sub : S ⊆ A) (non : S.Nonempty)
    {o : ℝ²} {R n T : ℝ} (big : n < R) (hn : 0 < n) (pt : 1 ≤ T) (rt : T < 2*R)
    (circ : ∀ x ∈ S, dist x o=R) (full : ∀ x ∈ A, dist x o=R → x ∈ S)
    (none : ∀ x ∈ A, 0 < dist o x)
    (top : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F)
    (mass : 3*n ≤ 4*S.card) (small : 128*(4*n+T*(1+2*T^2)) < T*n) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  have ss : DistancesSeparated S := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  have st := fun x (hx : x ∈ S) y (hy : y ∈ S) => top x (sub hx) y (sub hy)
  obtain ⟨x,hx,inj⟩ := arc_endpoint non big circ st
  let L := fun p => S.image (dist p)
  have lists (p) (hp : p ∈ A) : L p ⊆ F := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact all p hp w (sub hw)
  have ax := sub hx
  have eq : A=S := by
    refine Subset.antisymm ?_ sub
    intro y hy
    apply full y hy
    by_contra d
    have e : dist o x ≠ dist o y := by rw [dist_comm,dist_comm o y,circ _ hx]; exact fun h => d h.symm
    have h := circle_overlap ss hn.le pt rt circ st e (none x ax) (none y hy)
    have few : 8*((L x ∩ L y).card : ℝ) < n := by
      apply lt_of_mul_lt_mul_left _ (zero_le_one.trans pt)
      unfold L
      linarith only [small,h]
    have a : (L x).card = S.card := inj
    have b : (S.card : ℝ) ≤ 2*(L y).card := by exact_mod_cast circle_list circ (none _ hy)
    have c : ((L x ∪ L y).card : ℝ) ≤ n :=
      (Nat.cast_le.mpr (card_le_card (union_subset (lists x ax) (lists y hy)))).trans cnt
    have u := card_union_add_card_inter (L x) (L y)
    rw [a] at u
    have v : ((L x ∪ L y).card : ℝ)+(L x ∩ L y).card = (S.card : ℝ)+(L y).card := by
      exact_mod_cast u
    linarith only [b,c,few,mass,v]
  have li := interval (L x) id zero_lt_one (by
    intro u hu v hv d
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact s x a x b ax (sub ha) ax (sub hb) d) 0 (diam (A : Set ℝ²))
    (by linarith [show 0 ≤ diam (A : Set ℝ²) from diam_nonneg]) (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact ⟨dist_nonneg,dist_le_diam_of_mem A.finite_toSet.isBounded ax (sub ha)⟩)
  change (A.card : ℝ)-1 ≤ _
  unfold L at li
  rw [inj,←eq] at li
  linarith only [li]

/-- Explicit large-circle exclusion. The number of points, the radius,
and the occupied proportion are allowed to vary simultaneously. -/
theorem large_circle {A : Finset ℝ²} (s : DistancesSeparated A)
    (o : ℝ²) {R t : ℝ} (ht : 1 ≤ t)
    (size : (1024*t^2)^3 ≤ (A.card : ℝ))
    (radius : 100*t^3*A.card ≤ R)
    (many : 2*(A.card : ℝ) ≤ t*(A.filter (fun p => dist p o=R)).card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra! bad
  let n := (A.card : ℝ)
  let S := A.filter (fun p => dist p o=R)
  let T := 1024*t^2
  have tp := zero_lt_one.trans_le ht
  have t2 : 1 ≤ t^2 := one_le_pow₀ ht
  have t3 : 1 ≤ t^3 := one_le_pow₀ ht
  have pt : 1 ≤ T := by unfold T; linarith only [t2]
  have tn : T ≤ n := (show T ≤ T^3 by simpa using pow_le_pow_right₀ pt (by decide : 1 ≤ 3)).trans size
  have pn := (zero_lt_one.trans_le pt).trans_le tn
  have far : n < R := lt_of_lt_of_le
    (show n < 100*t^3*n by linarith only [pn,mul_le_mul_of_nonneg_right t3 pn.le]) radius
  have rt : T < 2*R := by linarith only [tn,far,pn]
  have top (a) (ha : a ∈ A) (b) (hb : b ∈ A) : dist a b ≤ n := by
    change diam (A : Set ℝ²) < n-1 at bad
    exact (dist_le_diam_of_mem A.finite_toSet.isBounded ha hb).trans (by linarith only [bad])
  change 2*n ≤ t*S.card at many
  have non : S.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,mul_zero] at many
    linarith only [many,pn]
  have sub : S ⊆ A := filter_subset _ _
  have circ (a) (ha : a ∈ S) := (mem_filter.mp ha).2
  have full (x) (hx : x ∈ A) (h : dist x o=R) : x ∈ S := mem_filter.mpr ⟨hx,h⟩
  have none (x) (hx : x ∈ A) : 0 < dist o x := by
    obtain ⟨a,ha⟩ := non
    apply dist_pos.mpr
    intro eq
    have h := top a (sub ha) x hx
    rw [← eq,circ a ha] at h
    exact far.not_ge h
  obtain ⟨F,count,all,_⟩ := distance_records s bad
  have cnt : (F.card : ℝ) ≤ n := Nat.cast_le.mpr count
  have z : T^3 ≤ n := size
  have up : 4*n+T*(1+2*T^2) ≤ 7*n := by linarith only [z,tn]
  have ratio : 32*t^2*(4*n+T*(1+2*T^2)) ≤ T*n := by
    have h := mul_le_mul_of_nonneg_left up (sq_nonneg t)
    change _ ≤ 1024*t^2*n
    linarith only [h,mul_nonneg (sq_nonneg t) pn.le]
  have num := radius_count sub s pn pt rt circ top none ht many ratio cnt all
  have aux : 100*t^3 ≤ n := by
    have g := pow_le_pow_right₀ ht (by decide : 3 ≤ 6)
    unfold T at z
    linarith only [z,g,t3]
  have mass := circle_mass s sub non radius far pn ht aux circ full none top cnt all many num rfl
  apply bad.not_ge
  apply dominant_arc s sub non far pn pt rt circ full none top cnt all mass
  have tt : 1024 ≤ T := by unfold T; linarith only [t2]
  linarith only [up,mul_le_mul_of_nonneg_right tt pn.le,pn]

/-- Bounded n(r-1). Off-bisector points are confined to a strip of width O(√n). -/
def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = n-2 →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q) →
    1 < dist u v → (n : ℝ)*(dist u v-1) ≤ 1024 →
    (∀ o : ℝ², ∀ R t : ℝ, 1 ≤ t → (1024*t^2)^3 ≤ (n : ℝ) →
      100*t^3*n ≤ R → t*(P.filter (fun p => dist p o=R)).card < 2*(n : ℝ)) →
    diam (P : Set ℝ²) ≥ (n : ℝ)-1

/-- Outside that strip regime only a much shorter range of possible minima remains. -/
def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ², P.card = n → DistancesSeparated P →
    {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = n-2 →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q) →
    1 < dist u v → 1024 < (n : ℝ)*(dist u v-1) →
    (n : ℝ)*(dist u v-1)^2 < 1048576 →
    (∀ o : ℝ², ∀ R t : ℝ, 1 ≤ t → (1024*t^2)^3 ≤ (n : ℝ) →
      100*t^3*n ≤ R → t*(P.filter (fun p => dist p o=R)).card < 2*(n : ℝ)) →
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
  by_contra! bad
  have circles : (∀ o : ℝ², ∀ R t : ℝ, 1 ≤ t → (1024*t^2)^3 ≤ (P.card : ℝ) →
      100*t^3*P.card ≤ R → t*(P.filter (fun p => dist p o=R)).card < 2*(P.card : ℝ)) := by
    intro o R t ht size radius
    by_contra! many
    exact bad.not_ge (large_circle s o ht size radius many)
  rcases le_or_gt ((P.card : ℝ)*(dist u v-1)) 1024 with lo|hi
  · exact bad.not_ge (small P rfl s hk u hu v hv uv mn gt lo circles)
  exact bad.not_ge (large P rfl s hk u hu v hv uv mn gt hi
    (angular_bound hu hv uv s mn hk bad) circles)

end OMA.R_Erdos100_erdos_100_variants_strong_R4_H2_R1
