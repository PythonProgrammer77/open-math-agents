import OMAStatements.S_mo_179573

/-!
# Changing the frames of a projectivized bundle

Credit: @PythonProgrammer77, Codex (GPT-6).
For MathOverflow 179573, Matthias Wendt.

Construct the product atlas from the given homogeneous coordinates.
A biholomorphic identification gives a direct deformation via actual disk charts.
A continuous matrix field with invertible values acts by a homeomorphism
on the projective bundle. This is continuous even for discontinuous choices
of homogeneous representatives. Local coordinates normalize the vectors.
Holomorphic transition matrices in the two atlases give a biholomorphic
change of charts by an explicit ratio formula. In particular two independent
global holomorphic sections at every point give the desired deformation.
-/

namespace ProjectiveDeformation
open OMA.S_mo_179573 Set
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}

lemma disk_chart : ∃ d : OpenPartialHomeomorph Disk ℂ,
    (∀ t, t ∈ d.source) ∧ ∀ t : Disk, d t = (t : ℂ) := by
  have : Nonempty Disk := ⟨⟨0,by simp⟩⟩
  have he : Topology.IsOpenEmbedding (Subtype.val : Disk → ℂ) :=
    (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal
  exact ⟨he.toOpenPartialHomeomorph _, fun _ => mem_univ _, fun _ => rfl⟩

lemma product_family (A : Atlas X) (hA : ComplexStructure A)
    (d : OpenPartialHomeomorph Disk ℂ) (hd : ∀ t, t ∈ d.source)
    (he : ∀ t : Disk, d t = (t : ℂ)) :
    DiskFamily (fun p => d.prod (A p.2)) := by
  constructor
  · intro a
    exact ⟨⟨hd _,hA.1 _⟩,fun p _ => he _⟩
  intro a b p ha hb
  have hp := d.map_source (hd p.1)
  have ht := hA.2 a.2 b.2 p.2 ha.2 hb.2
  let z := (d p.1,A a.2 p.2)
  have hv := (differentiableAt_fst (𝕜 := ℂ) (p := z)).prodMk
    (ht.comp z differentiableAt_snd)
  apply hv.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (d.open_target.mem_nhds hp)] with w hw
  change (d (d.symm w.1), A b.2 ((A a.2).symm w.2)) = (w.1,_)
  rw [d.right_inv hw]
  rfl

theorem direct_of_change {A A' : Atlas X} (hA : ComplexStructure A)
    (hA' : ComplexStructure A') (e : X ≃ₜ X)
    (h : ∀ i a x, x ∈ (A' i).source → e x ∈ (A a).source →
      DifferentiableAt ℂ (fun z => A a (e ((A' i).symm z))) (A' i x) ∧
      DifferentiableAt ℂ (fun z => A' i (e.symm ((A a).symm z))) (A a (e x))) :
    Direct A A' := by
  obtain ⟨d,hd,he⟩ := disk_chart
  let s : Disk := ⟨0,by simp⟩
  refine ⟨fun a => d.prod (A a.2),s,s,product_family A hA d hd he,
    ⟨hA,Homeomorph.refl X,?_⟩,⟨hA',e,?_⟩⟩
  · intro i a x hi ha
    exact ⟨hA.2 i a.2 x hi ha.2,hA.2 a.2 i x ha.2 hi⟩
  intro i a x hi ha
  exact h i a.2 x hi ha.2

lemma normalize {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) (hi : u i ≠ 0) :
    (i.insertNth (α := fun _ => ℂ) 1 (ratios u i)) = (u i)⁻¹ • u := by
  funext a
  induction a using Fin.succAboveCases i with
  | x => simp [hi]
  | p j => simp [ratios,div_eq_inv_mul]

lemma scale_ratios {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) {t : ℂ} (ht : t ≠ 0) :
    ratios (t • u) i = ratios u i := by
  funext j
  simp [ratios,mul_div_mul_left _ _ ht]

lemma insert_diff {n : ℕ} (i : Fin (n+1)) (z : Space n) :
    DifferentiableAt ℂ (fun w : Space n =>
      (i.insertNth (α := fun _ => ℂ) 1 w : Space (n+1))) z := by
  apply differentiableAt_pi.mpr
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same]; exact differentiableAt_const _
  | p j => simp only [Fin.insertNth_apply_succAbove]; exact differentiableAt_apply _ _

lemma ratios_diff {n : ℕ} (v : Space (n+1)) (i : Fin (n+1)) (hi : v i ≠ 0) :
    DifferentiableAt ℂ (fun w : Space (n+1) => ratios w i) v := by
  apply differentiableAt_pi.mpr
  intro j
  simp only [ratios,div_eq_mul_inv]
  exact (differentiableAt_apply (i.succAbove j) v).mul ((differentiableAt_apply i v).inv hi)

lemma projective_change {n : ℕ} {v : X → Space (n+1)}
    {i j : Fin (n+1)} {e f : OpenPartialHomeomorph X (Space n)}
    (he : ∀ x ∈ e.source, v x i ≠ 0 ∧ e x = ratios (v x) i)
    (hf : ∀ x ∈ f.source, v x j ≠ 0 ∧ f x = ratios (v x) j)
    (x : X) (h : x ∈ e.source) (h' : x ∈ f.source) :
    DifferentiableAt ℂ (fun z => f (e.symm z)) (e x) := by
  let u := fun z : Space n => i.insertNth (α := fun _ => ℂ) 1 z
  have eu (a) (ha : a ∈ e.source) : u (e a) = (v a i)⁻¹ • v a := by
    rw [(he a ha).2]
    exact normalize _ _ (he a ha).1
  have hn : u (e x) j ≠ 0 := by
    rw [eu _ h, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (he _ h).1) (hf _ h').1
  have hd := (ratios_diff _ j hn).comp (e x) (insert_diff i (e x))
  apply hd.congr_of_eventuallyEq
  have ht := e.map_source h
  have hc := e.continuousAt_symm ht
  filter_upwards [e.open_target.mem_nhds ht, hc.preimage_mem_nhds
    (f.open_source.mem_nhds (show e.symm (e x) ∈ f.source by rwa [e.left_inv h]))] with z hz hz'
  change f (e.symm z) = ratios (u z) j
  rw [(hf _ hz').2,show u z = _ from
    (congrArg u (e.right_inv hz).symm).trans (eu _ (e.map_target hz))]
  exact (scale_ratios _ j (inv_ne_zero (he _ (e.map_target hz)).1)).symm

lemma choose_coordinates {n : ℕ} {v : X → Space (n+1)} (hv : Projective v) :
    ∃ L : X → OpenPartialHomeomorph X (Space n),
      (∀ x, x ∈ (L x).source) ∧
      ∀ a, ∃ j, ∀ x ∈ (L a).source, v x j ≠ 0 ∧ L a x = ratios (v x) j := by
  have h (x : X) : ∃ i, v x i ≠ 0 := by
    by_contra! hf
    exact hv.1 x (funext hf)
  choose i hi using h
  choose L hL _ hL' using hv.2
  refine ⟨fun x => L (i x),fun x => ?_,fun a => ⟨i a,fun x hx => ⟨?_,hL' _ x hx⟩⟩⟩
  · rw [hL]
    exact hi x
  rwa [hL] at hx

theorem product (u : B → Space 4) (v : F → Space 2) (hv : Projective v)
    (U : B → OpenPartialHomeomorph B (Space 3))
    (hU : ∀ x, x ∈ (U x).source)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j) :
    ∃ A : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A := by
  obtain ⟨L,hL,hl⟩ := choose_coordinates hv
  let A : Atlas (B × F) := fun a => (U a.1).prod (L a.2)
  refine ⟨A,⟨fun a => ⟨hU _,hL _⟩,?_⟩,hu,?_⟩
  · intro a b p ha hb
    obtain ⟨i,hi⟩ := hu a.1
    obtain ⟨j,hj⟩ := hu b.1
    obtain ⟨s,hs⟩ := hl a.2
    obtain ⟨t,ht⟩ := hl b.2
    have h := projective_change hi hj p.1 ha.1 hb.1
    have g := projective_change hs ht p.2 ha.2 hb.2
    let z : Space 3 × Space 1 := (U a.1 p.1, L a.2 p.2)
    have hg := (h.comp z (differentiableAt_fst (p := z) (𝕜 := ℂ))).prodMk
      (g.comp z (differentiableAt_snd (p := z) (𝕜 := ℂ)))
    exact hg
  intro a
  obtain ⟨i,hi⟩ := hl a.2
  refine ⟨a.1,i,fun p hp => ⟨hp.1,?_⟩⟩
  dsimp only
  rw [Matrix.one_mulVec]
  exact ⟨(hi p.2 hp.2).1,Prod.ext rfl (hi p.2 hp.2).2⟩

lemma represent {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (w : Space (n+1)) (hw : w ≠ 0) :
    ∃ x, ∃ t : ℂ, t ≠ 0 ∧ v x = t • w := by
  have h : ∃ j, w j ≠ 0 := by
    by_contra! e
    exact hw (funext e)
  obtain ⟨i,hi⟩ := h
  obtain ⟨f,hs,ht,hf⟩ := hv.2 i
  let x := f.symm (ratios w i)
  have he : ratios w i ∈ f.target := by rw [ht];trivial
  have hx : x ∈ f.source := f.map_target he
  have hx' : v x i ≠ 0 := by rwa [hs] at hx
  have eq : ratios (v x) i = ratios w i := (hf _ hx).symm.trans (f.right_inv he)
  have hh := normalize _ _ hx'
  rw [eq,normalize _ _ hi] at hh
  refine ⟨x,v x i * (w i)⁻¹,mul_ne_zero hx' (inv_ne_zero hi),?_⟩
  rw [mul_smul,hh,smul_inv_smul₀ hx']

lemma uniqueness {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (x y : X) {c : ℂ} (hc : c ≠ 0) (h : v x = c • v y) : x = y := by
  have he : ∃ i, v y i ≠ 0 := by
    by_contra! e
    exact hv.1 y (funext e)
  obtain ⟨i,hi⟩ := he
  obtain ⟨f,hs,_,hf⟩ := hv.2 i
  have hx : x ∈ f.source := by
    rw [hs]
    change v x i ≠ 0
    rw [h,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hc hi
  have hy : y ∈ f.source := by rwa [hs]
  apply f.injOn hx hy
  rw [hf _ hx,hf _ hy,h,scale_ratios _ _ hc]

lemma continuous_projectiveAt {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (a : B → X) (w : B → Space (n+1)) (b : B) (hw : ContinuousAt w b)
    (e : ∀ᶠ b in nhds b, ∃ t : ℂ, t ≠ 0 ∧ v (a b) = t • w b) :
    ContinuousAt a b := by
  have h : ∃ j, v (a b) j ≠ 0 := by
    by_contra! h
    exact hv.1 _ (funext h)
  obtain ⟨j,hj⟩ := h
  obtain ⟨f,hs,ht,hf⟩ := hv.2 j
  have hn : w b j ≠ 0 := by
    obtain ⟨c,_,hc⟩ := e.self_of_nhds
    intro h
    exact hj (by rw [hc,Pi.smul_apply,h,smul_zero])
  have hc : ContinuousAt (fun t => ratios (w t) j) b :=
    (ratios_diff _ j hn).continuousAt.comp hw
  have hr : ratios (w b) j ∈ f.target := by rw [ht];trivial
  apply ((f.continuousAt_symm hr).comp (f := fun t => ratios (w t) j) hc).congr
  filter_upwards [((continuous_apply j).continuousAt.comp hw).eventually_ne hn,e] with t he et
  obtain ⟨r,hr',er⟩ := et
  have ha : a t ∈ f.source := by
    rw [hs]
    change v (a t) j ≠ 0
    rw [er,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hr' he
  have hz := hf _ ha
  rw [er,scale_ratios _ _ hr'] at hz
  exact (congrArg f.symm hz.symm).trans (f.left_inv ha)

lemma relative_action {v : F → Space 2} (hv : Projective v)
    (M : B → Frame) (s : Set B) (hs : IsOpen s) (hm : ContinuousOn M s)
    (hn : ∀ b ∈ s, (M b).det ≠ 0) :
    ∃ a : B × F → F, ContinuousOn a (Prod.fst ⁻¹' s) ∧
      ∀ q : B × F, q.1 ∈ s → ∃ t : ℂ, t ≠ 0 ∧ v (a q) = t • (M q.1).mulVec (v q.2) := by
  classical
  have he (q : B × F) : ∃ r : F, q.1 ∈ s →
      ∃ t : ℂ, t ≠ 0 ∧ v r = t • (M q.1).mulVec (v q.2) := by
    by_cases h : q.1 ∈ s
    · have hu := (Matrix.isUnit_iff_isUnit_det (M q.1)).mpr (isUnit_iff_ne_zero.mpr (hn _ h))
      have hne : (M q.1).mulVec (v q.2) ≠ 0 := by
        intro e
        exact hv.1 _ (Matrix.mulVec_injective_of_isUnit hu
          (e.trans (Matrix.mulVec_zero _).symm))
      obtain ⟨y,hy⟩ := represent hv _ hne
      exact ⟨y,fun _ => hy⟩
    exact ⟨q.2,fun hh => (h hh).elim⟩
  choose a ha using he
  refine ⟨a,?_,ha⟩
  intro q hq
  apply ContinuousAt.continuousWithinAt
  obtain ⟨L,hL,hl⟩ := choose_coordinates hv
  obtain ⟨i,hi⟩ := hl q.2
  let w := fun y : F => i.insertNth (α := fun _ => ℂ) 1 (L q.2 y)
  have hw : ContinuousAt w q.2 :=
    (insert_diff i _).continuousAt.comp ((L q.2).continuousAt (hL _))
  let u : B × F → Space 2 := fun z => (M z.1).mulVec (w z.2)
  have hu : ContinuousAt u q := by
    have hu' : Continuous (fun t : Frame × Space 2 => t.1.mulVec t.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hu'.continuousAt.comp
      (((hm.continuousAt (hs.mem_nhds hq)).comp continuous_fst.continuousAt).prodMk_nhds
      (hw.comp continuous_snd.continuousAt))
  refine continuous_projectiveAt hv a u q hu ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hs.mem_nhds hq),
    continuous_snd.continuousAt.preimage_mem_nhds ((L q.2).open_source.mem_nhds (hL q.2))]
    with z hz hz'
  obtain ⟨r,hr,er⟩ := ha z hz
  obtain ⟨hd,hd'⟩ := hi z.2 hz'
  have hp : w z.2 = (v z.2 i)⁻¹ • v z.2 := by
    unfold w
    rw [hd',normalize _ _ hd]
  refine ⟨r * v z.2 i,mul_ne_zero hr hd,?_⟩
  unfold u
  rw [hp,Matrix.mulVec_smul,mul_smul,smul_inv_smul₀ hd,er]

lemma continuous_inversion (M : B → Frame) (s : Set B)
    (h : ContinuousOn M s) (hn : ∀ b ∈ s, (M b).det ≠ 0) :
    ContinuousOn (fun b => (M b)⁻¹) s := by
  intro b hb
  have ht : ContinuousAt Ring.inverse (M b).det := by
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hn b hb)
  exact (continuousAt_matrix_inv _ ht).comp_continuousWithinAt (h b hb)

lemma action_cancel {v : F → Space 2} (hv : Projective v)
    (p q r : F) (M N : Frame) (h : N * M = 1)
    (hq : ∃ t : ℂ, t ≠ 0 ∧ v q = t • M.mulVec (v p))
    (hr : ∃ t : ℂ, t ≠ 0 ∧ v r = t • N.mulVec (v q)) : r = p := by
  obtain ⟨t,ht,et⟩ := hq
  obtain ⟨u,hu,eu⟩ := hr
  apply uniqueness hv r p (mul_ne_zero hu ht)
  rw [eu,et,Matrix.mulVec_smul,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,mul_smul]

lemma bi_action {v : F → Space 2} (hv : Projective v)
    (M : B → Frame) (s : Set B) (hs : IsOpen s) (hm : ContinuousOn M s)
    (hn : ∀ b ∈ s, (M b).det ≠ 0) :
    ∃ a b : B × F → F, ContinuousOn a (Prod.fst ⁻¹' s) ∧ ContinuousOn b (Prod.fst ⁻¹' s) ∧
      ∀ q : B × F, q.1 ∈ s →
        b (q.1,a q) = q.2 ∧ a (q.1,b q) = q.2 ∧
        (∃ t : ℂ, t ≠ 0 ∧ v (a q) = t • (M q.1).mulVec (v q.2)) ∧
        (∃ t : ℂ, t ≠ 0 ∧ v (b q) = t • (M q.1)⁻¹.mulVec (v q.2)) := by
  obtain ⟨a,ha,ea⟩ := relative_action hv M s hs hm hn
  obtain ⟨b,hb,eb⟩ := relative_action hv _ s hs (continuous_inversion M s hm hn) (by
    intro x hx
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (hn x hx))
  refine ⟨a,b,ha,hb,fun q hq => ⟨?_,?_,ea q hq,eb q hq⟩⟩
  · exact action_cancel hv _ _ _ _ _ (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn _ hq)))
      (ea q hq) (eb (q.1,a q) hq)
  exact action_cancel hv _ _ _ _ _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn _ hq)))
    (eb q hq) (ea (q.1,b q) hq)

lemma action_homeomorph {v : F → Space 2} (hv : Projective v)
    (M : B → Frame) (hm : Continuous M) (hn : ∀ b, (M b).det ≠ 0) :
    ∃ e : B × F ≃ₜ B × F, ∀ q, (e q).1 = q.1 ∧ (e.symm q).1 = q.1 ∧
      (∃ t : ℂ, t ≠ 0 ∧ v (e q).2 = t • (M q.1).mulVec (v q.2)) ∧
      (∃ t : ℂ, t ≠ 0 ∧ v (e.symm q).2 = t • (M q.1)⁻¹.mulVec (v q.2)) := by
  obtain ⟨a,b,ha,hb,h⟩ := bi_action hv M univ isOpen_univ hm.continuousOn (fun x _ => hn x)
  let e : B × F ≃ₜ B × F :=
    { toFun := fun q => (q.1,a q)
      invFun := fun q => (q.1,b q)
      left_inv := fun q => Prod.ext rfl (h q trivial).1
      right_inv := fun q => Prod.ext rfl (h q trivial).2.1
      continuous_toFun := continuous_fst.prodMk (continuousOn_univ.mp ha)
      continuous_invFun := continuous_fst.prodMk (continuousOn_univ.mp hb) }
  exact ⟨e,fun q => ⟨rfl,rfl,(h q trivial).2.2⟩⟩

lemma matrix_diff {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (M : D → Frame) (u : D → Space 2) (z : D)
    (hm : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z)
    (hu : DifferentiableAt ℂ u z) :
    DifferentiableAt ℂ (fun w => (M w).mulVec (u w)) z := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have ht := differentiableAt_pi.mp hu
  exact ((hm i 0).mul (ht 0)).add ((hm i 1).mul (ht 1))

lemma mobius_value (v w : Space 2) (i j : Fin 2) (hv : v i ≠ 0) (hw : w j ≠ 0)
    (M : Frame) (he : ∃ c : ℂ, c ≠ 0 ∧ w = c • M.mulVec v) :
    let r := M.mulVec (i.insertNth (α := fun _ => ℂ) 1 (ratios v i))
    r j ≠ 0 ∧ ratios w j = ratios r j := by
  dsimp only
  obtain ⟨c,hc,rfl⟩ := he
  rw [normalize _ _ hv,Matrix.mulVec_smul,scale_ratios _ _ hc,scale_ratios _ _ (inv_ne_zero hv)]
  rw [Pi.smul_apply,smul_eq_mul] at hw ⊢
  exact ⟨mul_ne_zero (inv_ne_zero hv) (right_ne_zero_of_mul hw),rfl⟩

lemma chart_change (A A' : OpenPartialHomeomorph X (D × Space 1))
    (e : X → X) (he : Continuous e) (p : X) (hp : p ∈ A.source) (hp' : e p ∈ A'.source)
    (i j : Fin 2) (g : D → D) (M : D → Frame)
    (hg : DifferentiableAt ℂ g (A p).1)
    (hm : ∀ a b, DifferentiableAt ℂ (fun z => M z a b) (A p).1)
    (ht : ∀ q ∈ A.source, e q ∈ A'.source →
      (A' (e q)).1 = g (A q).1 ∧ ∃ v w : Space 2, v i ≠ 0 ∧ w j ≠ 0 ∧
      (A q).2 = ratios v i ∧ (A' (e q)).2 = ratios w j ∧
      ∃ c : ℂ, c ≠ 0 ∧ w = c • (M (A q).1).mulVec v) :
    DifferentiableAt ℂ (fun z => A' (e (A.symm z))) (A p) := by
  let u : D × Space 1 → Space 2 := fun z => i.insertNth (α := fun _ => ℂ) 1 z.2
  let r : D × Space 1 → Space 2 := fun z => (M z.1).mulVec (u z)
  have hval (q : X) (hq : q ∈ A.source) (hq' : e q ∈ A'.source) :
      r (A q) j ≠ 0 ∧ A' (e q) = (g (A q).1,ratios (r (A q)) j) := by
    obtain ⟨h,v,w,hv,hw,ha,hb,hc⟩ := ht q hq hq'
    have hr := mobius_value v w i j hv hw (M (A q).1) hc
    refine ⟨?_,Prod.ext h (hb.trans ?_)⟩ <;> unfold r u <;> rw [ha]
    · exact hr.1
    exact hr.2
  have hu : DifferentiableAt ℂ u (A p) := (insert_diff i _).comp (A p) differentiableAt_snd
  have hr : DifferentiableAt ℂ r (A p) :=
    matrix_diff (fun z : D × Space 1 => M z.1) u (A p)
      (fun a b => (hm a b).comp (A p) differentiableAt_fst) hu
  have hd := (hg.comp (A p) differentiableAt_fst).prodMk
    ((ratios_diff _ j (hval p hp hp').1).comp (A p) hr)
  apply hd.congr_of_eventuallyEq
  have hy := A.map_source hp
  have hz := he.continuousAt.comp (A.continuousAt_symm hy)
  filter_upwards [A.open_target.mem_nhds hy,hz.preimage_mem_nhds
    (A'.open_source.mem_nhds (show e (A.symm (A p)) ∈ A'.source by rwa [A.left_inv hp]))]
    with z h h'
  have eq := (hval _ (A.map_target h) h').2
  rw [A.right_inv h] at eq
  exact eq

lemma gauge_chart (hA : Projectivizes u v T U A)
    (hA' : Projectivizes u v S U A') (ht : BundleFrames U T)
    (M : B → Frame) (e : B × F → B × F) (he : Continuous e)
    (ha : ∀ q, (e q).1 = q.1 ∧ ∃ c : ℂ, c ≠ 0 ∧
      v (e q).2 = c • (M q.1).mulVec (v q.2))
    (hm : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (S j y * M y * (T i y)⁻¹) a b) (U i x))
    (a b p : B × F) (hp : p ∈ (A a).source) (hp' : e p ∈ (A' b).source) :
    DifferentiableAt ℂ (fun z => A' b (e ((A a).symm z))) (A a p) := by
  obtain ⟨i,r,hi⟩ := hA.2.2 a
  obtain ⟨j,s,hj⟩ := hA'.2.2 b
  obtain ⟨hx,_,ha'⟩ := hi p hp
  have hy := (hj (e p) hp').1
  rw [(ha p).1] at hy
  let g := fun z => U j ((U i).symm z)
  let N := fun z => let y := (U i).symm z; S j y * M y * (T i y)⁻¹
  apply chart_change (A a) (A' b) e he p hp hp' r s g N
  · obtain ⟨_,h₁⟩ := hA.2.1 i
    obtain ⟨_,h₂⟩ := hA.2.1 j
    rw [ha']
    exact projective_change h₁ h₂ _ hx hy
  · rw [ha']
    exact hm i j _ hx hy
  intro q hq hq'
  obtain ⟨hq₁,hn₁,e₁⟩ := hi q hq
  obtain ⟨_,hn₂,e₂⟩ := hj (e q) hq'
  obtain ⟨heq,c,hc,ec⟩ := ha q
  refine ⟨?_,_,_,hn₁,hn₂,congrArg Prod.snd e₁,congrArg Prod.snd e₂,c,hc,?_⟩
  · unfold g
    rw [e₁,e₂,heq]
    exact congrArg (U j) ((U i).left_inv hq₁).symm
  have hT := isUnit_iff_ne_zero.mpr ((ht.1 i).2.2 _ hq₁)
  unfold N
  rw [heq,ec,Matrix.mulVec_smul,e₁]
  dsimp only
  rw [(U i).left_inv hq₁,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ _ (T i q.1),Matrix.nonsing_inv_mul _ hT,mul_one]

theorem gauge (hv : Projective v)
    (hA : Projectivizes u v T U A) (hA' : Projectivizes u v S U A')
    (ht : BundleFrames U T) (hs : BundleFrames U S)
    (M : B → Frame) (hM : Continuous M) (hn : ∀ x, (M x).det ≠ 0)
    (hf : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (S j y * M y * (T i y)⁻¹) a b) (U i x))
    (hg : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T j y * (M y)⁻¹ * (S i y)⁻¹) a b) (U i x)) :
    Direct A' A := by
  obtain ⟨e,he⟩ := action_homeomorph hv M hM hn
  apply direct_of_change hA'.1 hA.1 e
  intro i j p hp hq
  refine ⟨gauge_chart hA hA' ht M e e.continuous (fun q => ⟨(he q).1,(he q).2.2.1⟩)
    hf i j p hp hq,?_⟩
  exact gauge_chart hA' hA hs (fun x => (M x)⁻¹) e.symm e.symm.continuous
    (fun q => ⟨(he q).2.1,(he q).2.2.2⟩) hg j i (e p) hq (by rwa [e.symm_apply_apply])

theorem same_frames (hv : Projective v)
    (hA : Projectivizes u v T U A) (hA' : Projectivizes u v T U A')
    (ht : BundleFrames U T) : Direct A A' := by
  apply gauge hv hA' hA ht ht (fun _ => 1) continuous_const (by simp)
  · intro i j x hi hj a b
    simpa only [mul_one] using ht.2 i j x hi hj a b
  intro i j x hi hj a b
  simpa only [inv_one,mul_one] using ht.2 i j x hi hj a b

lemma inv_diff (M : D → Frame) (z : D)
    (h : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z)
    (hn : (M z).det ≠ 0) (a b : Fin 2) :
    DifferentiableAt ℂ (fun w => (M w)⁻¹ a b) z := by
  have hd : DifferentiableAt ℂ (fun w => (M w).det) z := by
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  apply (hd.inv hn).mul
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.adjugate_fin_two] <;> apply h

lemma matrix_entry_change
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (i j x : B) (hi : x ∈ (U i).source) (hj : x ∈ (U j).source)
    (f : B → ℂ) (hf : DifferentiableAt ℂ (fun z => f ((U j).symm z)) (U j x)) :
    DifferentiableAt ℂ (fun z => f ((U i).symm z)) (U i x) := by
  obtain ⟨_,h₁⟩ := hU i
  obtain ⟨_,h₂⟩ := hU j
  have hc := projective_change h₁ h₂ x hi hj
  have ht := (U i).map_source hi
  have he := (U i).left_inv hi
  have hd : DifferentiableAt ℂ (fun z => f ((U j).symm z))
      (U j ((U i).symm (U i x))) := by rwa [he]
  apply (hd.comp (U i x) hc).congr_of_eventuallyEq
  filter_upwards [((U i).continuousAt_symm ht).preimage_mem_nhds
    ((U j).open_source.mem_nhds (show (U i).symm (U i x) ∈ (U j).source by rwa [he]))] with z hz
  exact congrArg f ((U j).left_inv hz).symm

lemma one_frames (ht : BundleFrames U T) : BundleFrames U (fun _ _ => 1) := by
  refine ⟨fun i => ⟨(ht.1 i).1,continuousOn_const,fun _ _ => by simp⟩,?_⟩
  intro i j x hi hj a b
  exact differentiableAt_const _

theorem by_frame (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (M : B → Frame) (hc : Continuous M) (hn : ∀ x, (M x).det ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y * M y) a b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧ Direct A A₀ := by
  obtain ⟨A₀,h₀⟩ := product u v hv U (fun i => (ht.1 i).1) hA.2.1
  refine ⟨A₀,h₀,gauge hv h₀ hA (one_frames ht) ht M hc hn ?_ ?_⟩
  · intro i j x hi hj a b
    have h := matrix_entry_change hA.2.1 i j x hi hj (fun y => (T j y * M y) a b)
      (hd j x hj a b)
    simpa only [inv_one,mul_one] using h
  intro i j x hi hj a b
  let N := fun z => T i ((U i).symm z) * M ((U i).symm z)
  have hu : (N (U i x)).det ≠ 0 := by
    unfold N
    rw [(U i).left_inv hi,Matrix.det_mul]
    exact mul_ne_zero ((ht.1 i).2.2 _ hi) (hn x)
  have h := inv_diff N (U i x) (hd i x hi) hu a b
  simpa only [N,Matrix.mul_inv_rev,one_mul] using h

end ProjectiveDeformation

/-!
# Disk families of projective bundles

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on ProjectiveFrames.

Given continuous matrices over time and base charts with jointly
holomorphic transition matrices, construct charts of a holomorphic
disk family. The fiber criterion allows an arbitrary continuous change
of global frame, smaller charts, and holomorphic local frame changes.
-/

namespace ProjectiveDisk
open OMA.S_mo_179573 Set ProjectiveDeformation
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma slice (Z : OpenPartialHomeomorph (Disk × X) (ℂ × V))
    (hZ : ∀ p ∈ Z.source, (Z p).1 = (p.1 : ℂ)) (t : Disk) :
    ∃ E : OpenPartialHomeomorph X V, (∀ x, x ∈ E.source ↔ (t,x) ∈ Z.source) ∧
      (∀ x, E x = (Z (t,x)).2) ∧ ∀ z, E.symm z = (Z.symm ((t : ℂ),z)).2 := by
  have ht (z : V) (hz : ((t : ℂ),z) ∈ Z.target) : (Z.symm ((t : ℂ),z)).1 = t := by
    apply Subtype.ext
    rw [← hZ _ (Z.map_target hz),Z.right_inv hz]
  let E : OpenPartialHomeomorph X V :=
    { toFun := fun x => (Z (t,x)).2
      invFun := fun z => (Z.symm ((t : ℂ),z)).2
      source := (fun x => (t,x)) ⁻¹' Z.source
      target := (fun z => ((t : ℂ),z)) ⁻¹' Z.target
      map_source' := by
        intro x hx
        change ((t : ℂ),(Z (t,x)).2) ∈ Z.target
        convert Z.map_source hx using 1
        exact Prod.ext (hZ _ hx).symm rfl
      map_target' := by
        intro z hz
        change (t,(Z.symm ((t : ℂ),z)).2) ∈ Z.source
        convert Z.map_target hz using 1
        exact Prod.ext (ht z hz).symm rfl
      left_inv' := by
        intro x hx
        have he : ((t : ℂ),(Z (t,x)).2) = Z (t,x) := Prod.ext (hZ _ hx).symm rfl
        rw [he,Z.left_inv hx]
      right_inv' := by
        intro z hz
        have he : (t,(Z.symm ((t : ℂ),z)).2) = Z.symm ((t : ℂ),z) := Prod.ext (ht z hz).symm rfl
        change (Z (t,(Z.symm ((t : ℂ),z)).2)).2 = z
        rw [he,Z.right_inv hz]
      open_source := Z.open_source.preimage (continuous_const.prodMk continuous_id)
      open_target := Z.open_target.preimage (continuous_const.prodMk continuous_id)
      continuousOn_toFun := (Z.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)).snd
      continuousOn_invFun := (Z.symm.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)).snd }
  exact ⟨E,fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩

lemma between (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (hU' : ∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j)
    (ht : ∀ i x, x ∈ (U i).source → (T i x).det ≠ 0)
    (M : B → Frame) (e : B × F → B × F) (he : Continuous e)
    (ha : ∀ q, (e q).1 = q.1 ∧ ∃ c : ℂ, c ≠ 0 ∧
      v (e q).2 = c • (M q.1).mulVec (v q.2))
    (hm : ∀ i j x, x ∈ (U i).source → x ∈ (U' j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (S j y * M y * (T i y)⁻¹) a b) (U i x))
    (C C' : OpenPartialHomeomorph (B × F) V)
    (hC : ∃ i j, ∀ p ∈ C.source, p.1 ∈ (U i).source ∧
      let w := (T i p.1).mulVec (v p.2)
      w j ≠ 0 ∧ C p = (U i p.1, ratios w j))
    (hC' : ∃ i j, ∀ p ∈ C'.source, p.1 ∈ (U' i).source ∧
      let w := (S i p.1).mulVec (v p.2)
      w j ≠ 0 ∧ C' p = (U' i p.1, ratios w j))
    (p : B × F) (hp : p ∈ C.source) (hp' : e p ∈ C'.source) :
    DifferentiableAt ℂ (fun z => C' (e (C.symm z))) (C p) := by
  obtain ⟨i,r,hi⟩ := hC
  obtain ⟨j,s,hj⟩ := hC'
  obtain ⟨hx,_,ha'⟩ := hi p hp
  have hy := (hj (e p) hp').1
  rw [(ha p).1] at hy
  let g := fun z => U' j ((U i).symm z)
  let N := fun z => let y := (U i).symm z; S j y * M y * (T i y)⁻¹
  apply chart_change C C' e he p hp hp' r s g N
  · obtain ⟨_,h₁⟩ := hU i
    obtain ⟨_,h₂⟩ := hU' j
    rw [ha']
    exact projective_change h₁ h₂ _ hx hy
  · rw [ha']
    exact hm i j _ hx hy
  intro q hq hq'
  obtain ⟨hq₁,hn₁,e₁⟩ := hi q hq
  obtain ⟨_,hn₂,e₂⟩ := hj (e q) hq'
  obtain ⟨heq,c,hc,ec⟩ := ha q
  refine ⟨?_,_,_,hn₁,hn₂,congrArg Prod.snd e₁,congrArg Prod.snd e₂,c,hc,?_⟩
  · unfold g
    rw [e₁,e₂,heq]
    exact congrArg (U' j) ((U i).left_inv hq₁).symm
  have hT := isUnit_iff_ne_zero.mpr (ht i _ hq₁)
  unfold N
  rw [heq,ec,Matrix.mulVec_smul,e₁]
  dsimp only
  rw [(U i).left_inv hq₁,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ _ (T i q.1),Matrix.nonsing_inv_mul _ hT,mul_one]

theorem fiber (hv : Projective v) (hA : Projectivizes u v T U A)
    (ht : BundleFrames U T) (t : Disk) (hw : DiskFamily W)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j)
    (hW : ∀ a, ∃ i j, ∀ p ∈ (W a).source, p.2.1 ∈ (U' i).source ∧
      let w := (M i p.1 p.2.1).mulVec (v p.2.2)
      w j ≠ 0 ∧ W a p = ((p.1 : ℂ), U' i p.2.1, ratios w j))
    (hm : ∀ i x, x ∈ (U' i).source → (M i t x).det ≠ 0)
    (P : B → Frame) (hP : Continuous P) (hn : ∀ x, (P x).det ≠ 0)
    (hf : ∀ i j x, x ∈ (U i).source → x ∈ (U' j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (M j t y * P y * (T i y)⁻¹) a b) (U i x))
    (hg : ∀ i j x, x ∈ (U' i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U' i).symm z
        (T j y * (P y)⁻¹ * (M i t y)⁻¹) a b) (U' i x)) :
    IsFiber A W t := by
  obtain ⟨e,he⟩ := action_homeomorph hv P hP hn
  refine ⟨hA.1,e,?_⟩
  intro i a x hx hy
  obtain ⟨C,hC,ec,ed⟩ := slice (W a) (hw.1 a).2 t
  have hh : ∃ j k, ∀ p ∈ C.source, p.1 ∈ (U' j).source ∧
      let w := (M j t p.1).mulVec (v p.2)
      w k ≠ 0 ∧ C p = (U' j p.1, ratios w k) := by
    obtain ⟨j,k,hjk⟩ := hW a
    refine ⟨j,k,fun p hp => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hjk (t,p) ((hC p).mp hp)
    exact ⟨h₁,h₂,(ec p).trans (congrArg Prod.snd h₃)⟩
  have hc := (hC (e x)).mpr hy
  constructor
  · have h := between hA.2.1 hu (fun j => (ht.1 j).2.2) P e e.continuous
      (fun q => ⟨(he q).1,(he q).2.2.1⟩) hf (A i) C (hA.2.2 i) hh x hx hc
    simpa only [ec] using h
  have h := between hu hA.2.1 hm (fun x => (P x)⁻¹) e.symm e.symm.continuous
    (fun q => ⟨(he q).2.1,(he q).2.2.2⟩) hg C (A i) hh (hA.2.2 i) (e x) hc
    (by rwa [e.symm_apply_apply])
  simpa only [ec,ed] using h

lemma disk_action (hv : Projective v) (s : Set B) (hs : IsOpen s)
    (N : ℂ → B → Frame)
    (hc : ContinuousOn (fun q : ℂ × B => N q.1 q.2) (Prod.snd ⁻¹' s))
    (hn : ∀ t x, x ∈ s → (N t x).det ≠ 0) :
    ∃ E : OpenPartialHomeomorph (Disk × B × F) (Disk × B × F),
      (∀ p, p ∈ E.source ↔ p.2.1 ∈ s) ∧ ∀ p ∈ E.source,
        (E p).1 = p.1 ∧ (E p).2.1 = p.2.1 ∧ ∃ c : ℂ, c ≠ 0 ∧
          v (E p).2.2 = c • (N p.1 p.2.1).mulVec (v p.2.2) := by
  let r := fun p : Disk × B × F => ((p.1,p.2.1),p.2.2)
  let D := {p : Disk × B × F | p.2.1 ∈ s}
  have ho : IsOpen D := hs.preimage (continuous_fst.comp continuous_snd)
  obtain ⟨a,b,ha,hb,h⟩ := bi_action hv (fun q : Disk × B => N q.1 q.2)
    (Prod.snd ⁻¹' s) (hs.preimage continuous_snd)
    (hc.comp (((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn) (fun _ h => h)) (fun q h => hn _ _ h)
  have hr : Continuous r := by unfold r; fun_prop
  let E : OpenPartialHomeomorph (Disk × B × F) (Disk × B × F) :=
    { toFun := fun p => (p.1,p.2.1,a (r p))
      invFun := fun p => (p.1,p.2.1,b (r p))
      source := D
      target := D
      map_source' := fun _ hp => hp
      map_target' := fun _ hp => hp
      left_inv' := fun p hp => Prod.ext rfl (Prod.ext rfl (h (r p) hp).1)
      right_inv' := fun p hp => Prod.ext rfl (Prod.ext rfl (h (r p) hp).2.1)
      open_source := ho
      open_target := ho
      continuousOn_toFun := continuous_fst.continuousOn.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk
          (ha.comp hr.continuousOn (fun _ h => h)))
      continuousOn_invFun := continuous_fst.continuousOn.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk
          (hb.comp hr.continuousOn (fun _ h => h))) }
  exact ⟨E,fun _ => Iff.rfl,fun p hp => ⟨rfl,rfl,(h (r p) hp).2.2.1⟩⟩

lemma disk_coordinates (hv : Projective v) (hU : ∀ x, x ∈ (U' x).source)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U' i).source))
    (hn : ∀ i t x, x ∈ (U' i).source → (M i t x).det ≠ 0)
    (r : Disk × B × F) :
    ∃ Z : OpenPartialHomeomorph (Disk × B × F) (ℂ × V), r ∈ Z.source ∧
      ∃ i j, ∀ p ∈ Z.source, p.2.1 ∈ (U' i).source ∧
        let w := (M i p.1 p.2.1).mulVec (v p.2.2)
        w j ≠ 0 ∧ Z p = ((p.1 : ℂ), U' i p.2.1, ratios w j) := by
  obtain ⟨d,hd,ed⟩ := disk_chart
  obtain ⟨L,hL,hj⟩ := choose_coordinates hv
  let i := r.2.1
  obtain ⟨E,hE,e⟩ := disk_action hv _ (U' i).open_source (M i) (hc i) (hn i)
  have hr := (hE r).mpr (hU i)
  let y := (E r).2.2
  let Z := E.trans (d.prod ((U' i).prod (L y)))
  obtain ⟨j,h⟩ := hj y
  refine ⟨Z,⟨hr,hd _,?_,hL y⟩,i,j,?_⟩
  · change (E r).2.1 ∈ (U' i).source
    rw [(e r hr).2.1]
    exact hU i
  intro p hp
  have hp' : p ∈ E.source := hp.1
  obtain ⟨ht,hx,c,hc',ec⟩ := e p hp'
  obtain ⟨hy,ey⟩ := h (E p).2.2 hp.2.2.2
  rw [ec,Pi.smul_apply,smul_eq_mul] at hy
  refine ⟨(hE p).mp hp',right_ne_zero_of_mul hy,?_⟩
  change (d (E p).1,U' i (E p).2.1,L y (E p).2.2) = _
  rw [ed,ht,hx,ey,ec,scale_ratios _ _ hc']

lemma time_change (C C' : OpenPartialHomeomorph X (ℂ × V))
    (p : X) (hp : p ∈ C.source) (hp' : p ∈ C'.source)
    (i j : Fin 2) (g : Space 3 → Space 3) (N : ℂ × Space 3 → Frame)
    (hg : DifferentiableAt ℂ g (C p).2.1)
    (hm : ∀ a b, DifferentiableAt ℂ (fun z => N z a b) ((C p).1,(C p).2.1))
    (ht : ∀ q ∈ C.source, q ∈ C'.source →
      (C' q).1 = (C q).1 ∧ (C' q).2.1 = g (C q).2.1 ∧
      ∃ v w : Space 2, v i ≠ 0 ∧ w j ≠ 0 ∧
      (C q).2.2 = ratios v i ∧ (C' q).2.2 = ratios w j ∧
      w = (N ((C q).1,(C q).2.1)).mulVec v) :
    DifferentiableAt ℂ (fun z => C' (C.symm z)) (C p) := by
  let r := (Homeomorph.prodAssoc ℂ (Space 3) (Space 1)).symm
  let Y := C.trans r.toOpenPartialHomeomorph
  let Y' := C'.trans r.toOpenPartialHomeomorph
  have h := chart_change Y Y' id continuous_id p ⟨hp,trivial⟩ ⟨hp',trivial⟩ i j
    (fun z => (z.1,g z.2)) N
    (differentiableAt_fst.prodMk (hg.comp ((C p).1,(C p).2.1) differentiableAt_snd)) hm
    (fun q hq hq' => by
      obtain ⟨h₁,h₂,v,w,hv,hw,h₃,h₄,h₅⟩ := ht q hq.1 hq'.1
      exact ⟨Prod.ext h₁ h₂,v,w,hv,hw,h₃,h₄,1,one_ne_zero,by rw [one_smul];exact h₅⟩)
  have hr : DifferentiableAt ℂ r (C p) := by
    change DifferentiableAt ℂ (fun z : ℂ × V => ((z.1,z.2.1),z.2.2)) _
    fun_prop
  have hr' : DifferentiableAt ℂ r.symm (Y' (Y.symm (Y p))) := by
    change DifferentiableAt ℂ (fun z : (ℂ × Space 3) × Space 1 => (z.1.1,z.1.2,z.2)) _
    fun_prop
  have hy := h.comp (C p) hr
  have hz := hr'.comp (C p) hy
  exact hz

theorem family (hv : Projective v) (hU : ∀ x, x ∈ (U' x).source)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U' i).source))
    (hn : ∀ i t x, x ∈ (U' i).source → (M i t x).det ≠ 0)
    (hd : ∀ i j x, x ∈ (U' i).source → x ∈ (U' j).source → ∀ t : ℂ, ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z : ℂ × Space 3 =>
        let y := (U' i).symm z.2
        (M j z.1 y * (M i z.1 y)⁻¹) a b) (t,U' i x)) :
    ∃ W : FamilyCharts (B × F), DiskFamily W ∧
      ∀ a, ∃ i j, ∀ p ∈ (W a).source, p.2.1 ∈ (U' i).source ∧
        let w := (M i p.1 p.2.1).mulVec (v p.2.2)
        w j ≠ 0 ∧ W a p = ((p.1 : ℂ), U' i p.2.1, ratios w j) := by
  choose W hW h using disk_coordinates hv hU hc hn
  refine ⟨W,⟨fun a => ⟨hW a,?_⟩,?_⟩,h⟩
  · intro p hp
    obtain ⟨_,_,e⟩ := h a
    exact congrArg Prod.fst (e p hp).2.2
  intro a b p hp hp'
  obtain ⟨i,r,hi⟩ := h a
  obtain ⟨j,s,hj⟩ := h b
  obtain ⟨hx,_,he⟩ := hi p hp
  have hy := (hj p hp').1
  let g := fun z => U' j ((U' i).symm z)
  let N := fun z : ℂ × Space 3 =>
    let y := (U' i).symm z.2
    M j z.1 y * (M i z.1 y)⁻¹
  apply time_change (W a) (W b) p hp hp' r s g N
  · obtain ⟨_,h₁⟩ := hu i
    obtain ⟨_,h₂⟩ := hu j
    rw [he]
    exact projective_change h₁ h₂ _ hx hy
  · rw [he]
    exact hd i j _ hx hy p.1
  intro q hq hq'
  obtain ⟨hq₁,hn₁,e₁⟩ := hi q hq
  obtain ⟨_,hn₂,e₂⟩ := hj q hq'
  refine ⟨?_,?_,_,_,hn₁,hn₂,congrArg (fun z => z.2.2) e₁,congrArg (fun z => z.2.2) e₂,?_⟩
  · rw [e₂,e₁]
  · unfold g
    rw [e₁,e₂]
    exact congrArg (U' j) ((U' i).left_inv hq₁).symm
  unfold N
  rw [e₁]
  dsimp only
  rw [(U' i).left_inv hq₁,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn _ _ _ hq₁)),mul_one]

end ProjectiveDisk

/-!
# Deforming a projective bundle with triangular frames

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on WikiProjectiveDisk and ProjectiveFrames.

Construct complex atlases from the bundle data and identify time slices.
When the frames are upper triangular, shrinking each coordinate patch
provides local logarithms of both diagonal entries. First deform the
off-diagonal entries to zero by scaling. Next deform the diagonal entries
to one by exponentiating scaled logarithms. On overlaps the differences of
the continuous logarithms are holomorphic because their exponentials are.
The proof requires neither splitting of additive cocycles nor Picard group
computations. Both paths give disk families in the specified sense.
-/

namespace ProjectiveFlag
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDisk
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma chart_at (hv : Projective v) (ht : BundleFrames U T) (x : B × F) :
    ∃ C : OpenPartialHomeomorph (B × F) V, x ∈ C.source ∧
      ∃ i j, ∀ p ∈ C.source, p.1 ∈ (U i).source ∧
        let w := (T i p.1).mulVec (v p.2)
        w j ≠ 0 ∧ C p = (U i p.1, ratios w j) := by
  let t : Disk := ⟨0,by simp⟩
  obtain ⟨Z,hZ,h⟩ := disk_coordinates (M := fun i _ => T i) hv (fun i => (ht.1 i).1)
    (fun i => (ht.1 i).2.1.comp continuous_snd.continuousOn (fun _ h => h))
    (fun i _ => (ht.1 i).2.2) (t,x)
  obtain ⟨i,j,hj⟩ := h
  obtain ⟨C,hC,ec,_⟩ := slice Z (fun p hp => congrArg Prod.fst (hj p hp).2.2) t
  refine ⟨C,(hC x).mpr hZ,i,j,fun p hp => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hj (t,p) ((hC p).mp hp)
  exact ⟨h₁,h₂,(ec p).trans (congrArg Prod.snd h₃)⟩

theorem atlas (hv : Projective v)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (ht : BundleFrames U T) :
    ∃ A : Atlas (B × F), Projectivizes u v T U A := by
  choose A hA h using chart_at hv ht
  refine ⟨A,⟨hA,fun i j p hi hj => ?_⟩,hu,h⟩
  refine between hu hu (fun i => (ht.1 i).2.2) (fun _ => 1) id continuous_id
    (fun q => ⟨rfl,1,one_ne_zero,by simp⟩) ?_ _ _ (h i) (h j) p hi hj
  intro a b x ha hb r s
  simpa only [mul_one] using ht.2 a b x ha hb r s

lemma endpoint (hv : Projective v) (hA : Projectivizes u v T U A)
    (ht : BundleFrames U T) (t : Disk) (hw : DiskFamily W)
    (hW : ∀ a, ∃ i j, ∀ p ∈ (W a).source, p.2.1 ∈ (U i).source ∧
      let w := (M i p.1 p.2.1).mulVec (v p.2.2)
      w j ≠ 0 ∧ W a p = ((p.1 : ℂ), U i p.2.1, ratios w j))
    (he : ∀ i x, x ∈ (U i).source → M i t x = T i x) :
    IsFiber A W t := by
  have hm : ∀ i x, x ∈ (U i).source → (M i t x).det ≠ 0 := by
    intro i x hx
    rw [he i x hx]
    exact (ht.1 i).2.2 x hx
  refine fiber hv hA ht t hw hA.2.1 hW hm (fun _ => 1) continuous_const (by simp) ?_ ?_
  all_goals
    intro i j x hi hj a b
    have h := (U i).continuousAt_symm ((U i).map_source hi)
    apply (ht.2 i j x hi hj a b).congr_of_eventuallyEq
    have h₁ : (U i).symm (U i x) ∈ (U i).source := by rwa [(U i).left_inv hi]
    have h₂ : (U i).symm (U i x) ∈ (U j).source := by rwa [(U i).left_inv hi]
    filter_upwards [h.preimage_mem_nhds ((U i).open_source.mem_nhds h₁),
      h.preimage_mem_nhds ((U j).open_source.mem_nhds h₂)] with z hz hz'
    simp only [he i _ hz,he j _ hz',inv_one,mul_one]

theorem path (hv : Projective v) (ht : BundleFrames U T) (hs : BundleFrames U S)
    (hA : Projectivizes u v T U A) (hA' : Projectivizes u v S U A')
    (M : B → ℂ → B → Frame)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U i).source))
    (hn : ∀ i t x, x ∈ (U i).source → (M i t x).det ≠ 0)
    (hd : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ t : ℂ, ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z : ℂ × Space 3 =>
        let y := (U i).symm z.2
        (M j z.1 y * (M i z.1 y)⁻¹) a b) (t,U i x))
    (he : ∀ i x, x ∈ (U i).source → M i (1/2) x = T i x)
    (he' : ∀ i x, x ∈ (U i).source → M i 0 x = S i x) :
    Direct A A' := by
  obtain ⟨W,hw,h⟩ := family hv (fun i => (ht.1 i).1) hA.2.1 hc hn hd
  let s : Disk := ⟨1/2,by norm_num [norm_div]⟩
  let t : Disk := ⟨0,by simp⟩
  exact ⟨W,s,t,hw,endpoint hv hA ht s hw h he,endpoint hv hA' hs t hw h he'⟩

lemma entry {f : X → Frame} {s : Set X} (h : ContinuousOn f s) (i j : Fin 2) :
    ContinuousOn (fun x => f x i j) s :=
  ((continuous_id (X := Frame)).matrix_elem i j).comp_continuousOn h

lemma continuous_frame {f : X → Frame} {s : Set X}
    (h : ∀ i j : Fin 2, ContinuousOn (fun x => f x i j) s) : ContinuousOn f s := by
  intro x hx
  change ContinuousWithinAt (fun x i j => f x i j) s x
  exact continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => h i j _ hx

lemma tri_det (N : Frame) (h : N 1 0 = 0) (t : ℂ) :
    Matrix.det !![N 0 0,t * N 0 1;0,N 1 1] = N.det := by
  simp [Matrix.det_fin_two,h]

lemma tri_change (A B : Frame) (hA : A 1 0 = 0) (hB : B 1 0 = 0) (t : ℂ) :
    !![A 0 0,t * A 0 1;0,A 1 1] * (!![B 0 0,t * B 0 1;0,B 1 1] : Frame)⁻¹ =
      !![(A * B⁻¹) 0 0,t * (A * B⁻¹) 0 1;0,(A * B⁻¹) 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.inv_def,Matrix.det_fin_two,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two,hA,hB]
  ring

lemma deform (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (M : B → ℂ → B → Frame)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U i).source))
    (hn : ∀ i t x, x ∈ (U i).source → (M i t x).det ≠ 0)
    (hd : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ t : ℂ, ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z : ℂ × Space 3 =>
        let y := (U i).symm z.2
        (M j z.1 y * (M i z.1 y)⁻¹) a b) (t,U i x))
    (he : ∀ i x, x ∈ (U i).source → M i (1/2) x = T i x) :
    BundleFrames U (fun i => M i 0) ∧
      ∃ A' : Atlas (B × F), Projectivizes u v (fun i => M i 0) U A' ∧ Direct A A' := by
  have hs : BundleFrames U (fun i => M i 0) := by
    constructor
    · intro i
      exact ⟨(ht.1 i).1,(hc i).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => h),hn i 0⟩
    intro i j x hi hj a b
    let f : Space 3 → ℂ × Space 3 := fun z => (0,z)
    have hf : DifferentiableAt ℂ f (U i x) := by unfold f; fun_prop
    have h := (hd i j x hi hj 0 a b).comp (U i x) hf
    exact h
  obtain ⟨A',hA'⟩ := atlas hv hA.2.1 hs
  exact ⟨hs,A',hA',path hv ht hs hA hA' M hc hn hd he (fun _ _ _ => rfl)⟩

theorem diagonalize (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A)
    (hT : ∀ i x, x ∈ (U i).source → T i x 1 0 = 0) :
    ∃ (S : B → B → Frame) (A' : Atlas (B × F)),
      BundleFrames U S ∧ Projectivizes u v S U A' ∧ Direct A A' ∧
      ∀ i x, S i x = !![T i x 0 0,0;0,T i x 1 1] := by
  let M := fun (i : B) (t : ℂ) (x : B) =>
    !![T i x 0 0,2 * t * T i x 0 1;0,T i x 1 1]
  have hc (i : B) : ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U i).source) := by
    have h (a b : Fin 2) : ContinuousOn (fun q : ℂ × B => T i q.2 a b)
        (Prod.snd ⁻¹' (U i).source) :=
      (entry (ht.1 i).2.1 a b).comp continuous_snd.continuousOn (fun _ h => h)
    apply continuous_frame
    intro a b
    fin_cases a <;> fin_cases b
    · exact h _ _
    · exact (continuous_const.mul continuous_fst).continuousOn.mul (h _ _)
    · exact continuousOn_const
    · exact h _ _
  have hn (i : B) (t : ℂ) (x : B) (hx : x ∈ (U i).source) : (M i t x).det ≠ 0 :=
    (tri_det (T i x) (hT i x hx) (2*t)).symm ▸ (ht.1 i).2.2 x hx
  have he (i x : B) (hx : x ∈ (U i).source) : M i (1/2) x = T i x := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [M,hT i x hx]
  suffices hs : BundleFrames U (fun i => M i 0) ∧
      ∃ A' : Atlas (B × F), Projectivizes u v (fun i => M i 0) U A' ∧ Direct A A' by
    obtain ⟨h₁,A',h₂,h₃⟩ := hs
    exact ⟨_,A',h₁,h₂,h₃,fun i x => by simp [M]⟩
  refine deform hv ht hA M hc hn ?_ he
  intro i j x hi hj t a b
  let N := fun z : ℂ × Space 3 => T j ((U i).symm z.2) * (T i ((U i).symm z.2))⁻¹
  have h (r s : Fin 2) : DifferentiableAt ℂ (fun z => N z r s) (t,U i x) := by
    have hh := (ht.2 i j x hi hj r s).comp (f := Prod.snd) (t,U i x) differentiableAt_snd
    exact hh
  have hd : DifferentiableAt ℂ (fun z => !![N z 0 0,2*z.1*N z 0 1;0,N z 1 1] a b) (t,U i x) := by
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply]
    · exact h _ _
    · exact ((differentiableAt_const _).mul differentiableAt_fst).mul (h _ _)
    · exact differentiableAt_const _
    · exact h _ _
  apply hd.congr_of_eventuallyEq
  have h' := ((U i).continuousAt_symm ((U i).map_source hi)).comp (f := Prod.snd) (x := (t,U i x))
    (continuous_snd.continuousAt (x := (t,U i x)))
  have h₁ : (U i).symm (U i x) ∈ (U i).source := by rwa [(U i).left_inv hi]
  have h₂ : (U i).symm (U i x) ∈ (U j).source := by rwa [(U i).left_inv hi]
  filter_upwards [h'.preimage_mem_nhds ((U i).open_source.mem_nhds h₁),
    h'.preimage_mem_nhds ((U j).open_source.mem_nhds h₂)] with z hz hz'
  exact congrArg (fun K : Frame => K a b)
    (tri_change (T j _) (T i _) (hT j _ hz') (hT i _ hz) (2*z.1))

open Complex

lemma logarithm {s : Set B} (ho : IsOpen s) {f : B → ℂ}
    (hf : ContinuousOn f s) {x : B} (hx : x ∈ s) (hn : f x ≠ 0) :
    ∃ (w : Set B) (l : B → ℂ), IsOpen w ∧ x ∈ w ∧ w ⊆ s ∧
      ContinuousOn l w ∧ ∀ y ∈ w, exp (l y) = f y := by
  let g := fun y => f y / f x
  have hc : ContinuousOn g s := hf.div_const _
  let w := s ∩ g ⁻¹' slitPlane
  refine ⟨w,fun y => log (g y) + log (f x),hc.isOpen_inter_preimage ho isOpen_slitPlane,
    ⟨hx,?_⟩,inter_subset_left,?_,?_⟩
  · change f x / f x ∈ slitPlane
    rw [div_self hn]
    exact one_mem_slitPlane
  · intro y hy
    exact ((differentiableAt_log hy.2).continuousAt.comp_continuousWithinAt
      ((hc.mono (show w ⊆ s from inter_subset_left)) y hy)).add continuousWithinAt_const
  intro y hy
  rw [exp_add,exp_log (slitPlane_ne_zero hy.2),exp_log hn]
  exact div_mul_cancel₀ _ hn

lemma diff_log {f : Space 3 → ℂ} {z : Space 3} (h : ContinuousAt f z)
    (he : DifferentiableAt ℂ (fun y => exp (f y)) z) :
    DifferentiableAt ℂ f z := by
  let g := fun y => exp (f y) / exp (f z)
  have hg : DifferentiableAt ℂ g z := by
    simp only [g,div_eq_mul_inv]
    exact he.mul (differentiableAt_const _)
  have hz : g z ∈ slitPlane := by
    unfold g
    rw [div_self (exp_ne_zero _)]
    exact one_mem_slitPlane
  have hh : ContinuousAt (fun y => (f y - f z).im) z :=
    continuous_im.continuousAt.comp (h.sub continuousAt_const)
  have ha : (f z - f z).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
  apply (((differentiableAt_log hz).comp z hg).add (differentiableAt_const (f z))).congr_of_eventuallyEq
  filter_upwards [hh.preimage_mem_nhds (isOpen_Ioo.mem_nhds ha)] with y hy
  change f y = log (exp (f y) / exp (f z)) + f z
  rw [← exp_sub,log_exp hy.1 hy.2.le,sub_add_cancel]

open Complex

lemma diagonal_exp (f g : Fin 2 → ℂ) (t : ℂ) :
    Matrix.diagonal (fun a => exp (t * f a)) * (Matrix.diagonal (fun a => exp (t * g a)))⁻¹ =
      Matrix.diagonal (fun a => exp (t * (f a - g a))) := by
  have h : (Matrix.diagonal (fun a => exp (t * g a)))⁻¹ =
      Matrix.diagonal (fun a => exp (-(t * g a))) := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.diagonal_mul_diagonal,← exp_add,add_neg_cancel,exp_zero,Matrix.diagonal_one]
  simp only [h,Matrix.diagonal_mul_diagonal,← exp_add,mul_add,mul_neg,sub_eq_add_neg]

lemma overlap_log (ht : BundleFrames U T)
    (L : B → B → Fin 2 → ℂ)
    (hc : ∀ i a, ContinuousOn (fun x => L i x a) (U i).source)
    (he : ∀ i x, x ∈ (U i).source → T i x = Matrix.diagonal (fun a => exp (L i x a)))
    (i j x : B) (hi : x ∈ (U i).source) (hj : x ∈ (U j).source) (a : Fin 2) :
    DifferentiableAt ℂ (fun z => L j ((U i).symm z) a - L i ((U i).symm z) a) (U i x) := by
  have h := (U i).continuousAt_symm ((U i).map_source hi)
  have h₁ : (U i).symm (U i x) ∈ (U i).source := by rwa [(U i).left_inv hi]
  have h₂ : (U i).symm (U i x) ∈ (U j).source := by rwa [(U i).left_inv hi]
  apply diff_log
  · exact (((hc j a).continuousAt ((U j).open_source.mem_nhds h₂)).comp h).sub
      (((hc i a).continuousAt ((U i).open_source.mem_nhds h₁)).comp h)
  apply (ht.2 i j x hi hj a a).congr_of_eventuallyEq
  filter_upwards [h.preimage_mem_nhds ((U i).open_source.mem_nhds h₁),
    h.preimage_mem_nhds ((U j).open_source.mem_nhds h₂)] with z hz hz'
  have ee := diagonal_exp (L j ((U i).symm z)) (L i ((U i).symm z)) 1
  simp only [one_mul] at ee
  simp only [he j _ hz',he i _ hz,ee,Matrix.diagonal_apply_eq]

open Complex

theorem contract (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (L : B → B → Fin 2 → ℂ)
    (hc : ∀ i a, ContinuousOn (fun x => L i x a) (U i).source)
    (he : ∀ i x, x ∈ (U i).source → T i x = Matrix.diagonal (fun a => exp (L i x a))) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧ Direct A A₀ := by
  obtain ⟨A₀,h₀⟩ := product u v hv U (fun i => (ht.1 i).1) hA.2.1
  let M := fun (i : B) (t : ℂ) (x : B) => Matrix.diagonal (fun a => exp (2*t * L i x a))
  refine ⟨A₀,h₀,path hv ht (one_frames ht) hA h₀ M ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    apply continuous_frame
    intro a b
    by_cases h : a = b
    · subst b
      simp only [M,Matrix.diagonal_apply_eq]
      exact ((continuous_const.mul continuous_fst).continuousOn.mul
        ((hc i a).comp continuous_snd.continuousOn (fun _ h => h))).cexp
    · simp only [M,Matrix.diagonal_apply_ne _ h]
      exact continuousOn_const
  · intro i t x hx
    unfold M
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => exp_ne_zero _
  · intro i j x hi hj t a b
    simp only [M,diagonal_exp]
    by_cases h : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
      have h := (overlap_log ht L hc he i j x hi hj a).comp (f := Prod.snd)
        (t,U i x) differentiableAt_snd
      exact (((differentiableAt_const _).mul differentiableAt_fst).mul h).cexp
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact differentiableAt_const _
  · intro i x hx
    rw [he i x hx]
    norm_num [M]
  · intro i x _
    simp [M]

lemma shrink (ht : BundleFrames U T)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (w : B → Set B) (hw : ∀ i, IsOpen (w i)) (hx : ∀ i, i ∈ w i) :
    ∃ U' : B → OpenPartialHomeomorph B (Space 3), BundleFrames U' T ∧
      (∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j) ∧
      (∀ i x, x ∈ (U' i).source ↔ x ∈ (U i).source ∧ x ∈ w i) ∧
      (∀ i x, U' i x = U i x) ∧ (∀ i z, (U' i).symm z = (U i).symm z) := by
  let U' := fun i => (U i).restrOpen (w i) (hw i)
  have h (i x : B) : x ∈ (U' i).source ↔ x ∈ (U i).source ∧ x ∈ w i := by
    unfold U'
    rw [OpenPartialHomeomorph.restrOpen_source]
    rfl
  refine ⟨U',⟨?_,?_⟩,?_,h,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro i
    exact ⟨(h i i).mpr ⟨(ht.1 i).1,hx i⟩,(ht.1 i).2.1.mono (fun y hy => ((h i y).mp hy).1),
      fun x hy => (ht.1 i).2.2 _ ((h i x).mp hy).1⟩
  · intro i j x hi hj
    exact ht.2 i j x ((h i x).mp hi).1 ((h j x).mp hj).1
  intro i
  obtain ⟨j,hj⟩ := hu i
  exact ⟨j,fun x hy => hj x ((h i x).mp hy).1⟩

lemma enlarge {N : B → B → Frame}
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (hs : ∀ i, (U' i).source ⊆ (U i).source) (he : ∀ i x, U' i x = U i x)
    (h : Projectivizes u v N U' A) : Projectivizes u v N U A := by
  refine ⟨h.1,hu,fun a => ?_⟩
  obtain ⟨i,j,hj⟩ := h.2.2 a
  refine ⟨i,j,fun p hp => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hj p hp
  exact ⟨hs i h₁,h₂,by rwa [he] at h₃⟩

open Complex

lemma log_entries (ht : BundleFrames U T)
    (hT : ∀ i x, x ∈ (U i).source → T i x 1 0 = 0) (i : B) :
    ∃ (w : Set B) (L : B → Fin 2 → ℂ), IsOpen w ∧ i ∈ w ∧
      (∀ a, ContinuousOn (fun x => L x a) w) ∧
      ∀ x ∈ w, ∀ a, exp (L x a) = T i x a a := by
  have h := (ht.1 i).1
  have hn := (ht.1 i).2.2 i h
  rw [Matrix.det_fin_two,hT i i h,mul_zero,sub_zero] at hn
  obtain ⟨s,f,hs,his,_,hf,ef⟩ := logarithm (U i).open_source
    (entry (ht.1 i).2.1 0 0) h (left_ne_zero_of_mul hn)
  obtain ⟨t,g,hg,hit,_,hh,eg⟩ := logarithm (U i).open_source
    (entry (ht.1 i).2.1 1 1) h (right_ne_zero_of_mul hn)
  refine ⟨s ∩ t,fun x => ![f x,g x],hs.inter hg,⟨his,hit⟩,?_,?_⟩
  · intro a
    fin_cases a
    · exact hf.mono inter_subset_left
    · exact hh.mono inter_subset_right
  intro x hx a
  fin_cases a
  · exact ef x hx.1
  · exact eg x hx.2

theorem triangular (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A)
    (hT : ∀ i x, x ∈ (U i).source → T i x 1 0 = 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  choose w L hw hx hc he using log_entries ht hT
  obtain ⟨U',ht',hu,hs,ec,_⟩ := shrink ht hA.2.1 w hw hx
  have hh (i : B) : (U' i).source ⊆ (U i).source := fun x h => ((hs i x).mp h).1
  obtain ⟨A',hA'⟩ := atlas hv hu ht'
  have ha := same_frames hv hA (enlarge hA.2.1 hh ec hA') ht
  obtain ⟨S,A'',hS,hA'',hb,hD⟩ := diagonalize hv ht' hA'
    (fun i x h => hT i x (hh i h))
  have hl (i : B) (a : Fin 2) : ContinuousOn (fun x => L i x a) (U' i).source :=
    (hc i a).mono (fun x h => ((hs i x).mp h).2)
  have hd (i x : B) (h : x ∈ (U' i).source) :
      S i x = Matrix.diagonal (fun a => exp (L i x a)) := by
    ext a b
    rw [hD,Matrix.diagonal_apply,he i x ((hs i x).mp h).2]
    fin_cases a <;> fin_cases b <;> simp
  obtain ⟨A₀,h₀,hc'⟩ := contract hv hS hA'' L hl hd
  exact ⟨A₀,enlarge hA.2.1 hh ec h₀,.trans _ _ _ (.rel _ _ ha)
    (.trans _ _ _ (.rel _ _ hb) (.rel _ _ hc'))⟩

end ProjectiveFlag

/-!
# One projective direction suffices

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on WikiProjectiveFlag.

Suppose there is a continuous nowhere-zero field of vectors in the
topological frame which projectivizes to a holomorphic section. Complete
it to a continuous frame using the conjugate perpendicular vector.
A holomorphic elimination on small neighborhoods triangularizes these
frames. Then apply the two disk deformations of ProjectiveFlag.triangular.
Only the projective ratios need to be holomorphic.
-/

namespace ProjectiveDirection
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDisk ProjectiveFlag
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma prod_diff (M N : Space 3 → Frame) (z : Space 3)
    (hM : ∀ a b, DifferentiableAt ℂ (fun w => M w a b) z)
    (hN : ∀ a b, DifferentiableAt ℂ (fun w => N w a b) z) (a b : Fin 2) :
    DifferentiableAt ℂ (fun w => (M w * N w) a b) z := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hM a 0).mul (hN 0 b)).add ((hM a 1).mul (hN 1 b))

theorem reframe (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (P : B → Frame)
    (hc : Continuous P) (hn : ∀ x, (P x).det ≠ 0) (H : B → B → Frame)
    (hh : ∀ i, ContinuousOn (H i) (U i).source)
    (he : ∀ i x, x ∈ (U i).source → (H i x).det ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b,
      DifferentiableAt ℂ (fun z => H i ((U i).symm z) a b) (U i x)) :
    let S := fun i x => H i x * T i x * P x
    BundleFrames U S ∧
      ∃ A' : Atlas (B × F), Projectivizes u v S U A' ∧ Direct A A' := by
  let S := fun i x => H i x * T i x * P x
  have hp (x : B) := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn x))
  have hg (i j x : B) (hi : x ∈ (U i).source) (hj : x ∈ (U j).source) (a b : Fin 2) :
      DifferentiableAt ℂ (fun z => let y := (U i).symm z
        (S j y * (P y)⁻¹ * (T i y)⁻¹) a b) (U i x) := by
    have hj' (r s : Fin 2) := matrix_entry_change hA.2.1 i j x hi hj
      (fun y => H j y r s) (hd j x hj r s)
    simp only [S,Matrix.mul_assoc,hp,one_mul]
    exact prod_diff (fun z => H j ((U i).symm z))
      (fun z => T j ((U i).symm z) * (T i ((U i).symm z))⁻¹)
      _ hj' (ht.2 i j x hi hj) a b
  have hd' (i x : B) (hi : x ∈ (U i).source) :=
    inv_diff (fun z => H i ((U i).symm z)) _ (hd i x hi)
      (by rw [(U i).left_inv hi];exact he i x hi)
  have hs : BundleFrames U S := by
    constructor
    · intro i
      refine ⟨(ht.1 i).1,((hh i).mul (ht.1 i).2.1).mul hc.continuousOn,fun x hx => ?_⟩
      simp only [S,Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (he i x hx) ((ht.1 i).2.2 x hx)) (hn x)
    intro i j x hi hj a b
    have h := prod_diff (fun z => let y := (U i).symm z
        S j y * (P y)⁻¹ * (T i y)⁻¹) (fun z => (H i ((U i).symm z))⁻¹)
      _ (hg i j x hi hj) (hd' i x hi) a b
    simpa only [S,Matrix.mul_inv_rev,Matrix.mul_assoc] using h
  obtain ⟨A',hA'⟩ := atlas hv hA.2.1 hs
  refine ⟨hs,A',hA',gauge hv hA' hA hs ht P hc hn ?_ hg⟩
  intro i j x hi hj a b
  have h := prod_diff (fun z => T j ((U i).symm z) * (T i ((U i).symm z))⁻¹)
    (fun z => (H i ((U i).symm z))⁻¹) _ (ht.2 i j x hi hj) (hd' i x hi) a b
  simpa only [S,Matrix.mul_inv_rev,Matrix.mul_assoc,← Matrix.mul_assoc (P _) _ _,hp,one_mul] using h

open Complex

lemma complete_column (s : B → Space 2) (hs : Continuous s) (hn : ∀ x, s x ≠ 0) :
    ∃ P : B → Frame, Continuous P ∧ (∀ x, (P x).det ≠ 0) ∧
      ∀ x (N : Frame) a, (N * P x) a 0 = N.mulVec (s x) a := by
  let P := fun x => !![s x 0,-starRingEnd ℂ (s x 1);s x 1,starRingEnd ℂ (s x 0)]
  refine ⟨P,?_,?_,?_⟩
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact (continuous_apply (0 : Fin 2)).comp (f := s) hs
    · exact (continuous_conj.comp ((continuous_apply _).comp hs)).neg
    · exact (continuous_apply (1 : Fin 2)).comp (f := s) hs
    · exact continuous_conj.comp ((continuous_apply _).comp hs)
  · intro x
    have he : (P x).det = ((normSq (s x 0) + normSq (s x 1) : ℝ) : ℂ) := by
      simp [P,Matrix.det_fin_two,neg_mul,mul_comm (starRingEnd ℂ (s x 1)),mul_conj]
    rw [he,ofReal_ne_zero]
    intro h
    have h₀ := normSq_nonneg (s x 0)
    have h₁ := normSq_nonneg (s x 1)
    apply hn x
    ext i
    fin_cases i
    · exact normSq_eq_zero.mp (by linarith : normSq (s x 0) = 0)
    · exact normSq_eq_zero.mp (by linarith : normSq (s x 1) = 0)
  intro x N a
  simp [P,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma eliminate (U : OpenPartialHomeomorph B (Space 3))
    (N : B → Frame) (x : B) (hx : x ∈ U.source)
    (hc : ContinuousOn N U.source) (hn : (N x).det ≠ 0)
    (hd : ∀ y ∈ U.source, ∀ a b : Fin 2, N y b 0 ≠ 0 →
      DifferentiableAt ℂ (fun z => N (U.symm z) a 0 / N (U.symm z) b 0) (U y)) :
    ∃ (w : Set B) (H : B → Frame), IsOpen w ∧ x ∈ w ∧ ContinuousOn H w ∧
      ∀ y ∈ w, (H y).det ≠ 0 ∧ (H y * N y) 1 0 = 0 ∧ ∀ a b,
        DifferentiableAt ℂ (fun z => H (U.symm z) a b) (U y) := by
  have hne : ∃ j, N x j 0 ≠ 0 := by
    by_contra! hf
    exact hn (by simp [Matrix.det_fin_two,hf])
  obtain ⟨j,hj⟩ := hne
  let w := U.source ∩ (fun y => N y j 0) ⁻¹' ({0}ᶜ : Set ℂ)
  let f := fun y => N y j.rev 0 / N y j 0
  let H := fun y => if j = 0 then (!![1,0;-f y,1] : Frame) else !![0,1;1,-f y]
  have hs : w ⊆ U.source := inter_subset_left
  have hf : ContinuousOn f w :=
    ((entry hc _ _).mono hs).div ((entry hc _ _).mono hs) (fun _ h => h.2)
  refine ⟨w,H,(entry hc j 0).isOpen_inter_preimage U.open_source isOpen_compl_singleton,
    ⟨hx,hj⟩,?_,?_⟩
  · apply continuous_frame
    intro a b
    by_cases hj' : j = 0 <;> fin_cases a <;> fin_cases b <;> simp [H,hj'] <;>
      first | exact hf.neg | exact continuousOn_const
  intro y hy
  have hy' : N y j 0 ≠ 0 := hy.2
  refine ⟨?_,?_,?_⟩
  · by_cases h : j = 0 <;> simp [H,h,Matrix.det_fin_two]
  · unfold H f
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Fin.rev,neg_mul] at hy' ⊢ <;>
      rw [div_mul_cancel₀ _ hy'] <;> simp
  intro a b
  have h : DifferentiableAt ℂ (fun z => f (U.symm z)) (U y) := hd y hy.1 _ _ hy'
  by_cases hj' : j = 0 <;> fin_cases a <;> fin_cases b <;> simp [H,hj'] <;>
    exact h

theorem direction (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (s : B → Space 2) (hs : Continuous s) (hn : ∀ x, s x ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2, (T i x).mulVec (s x) b ≠ 0 →
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y).mulVec (s y) a / (T i y).mulVec (s y) b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  obtain ⟨P,hc,hp,ep⟩ := complete_column s hs hn
  let N := fun i x => T i x * P x
  have h (i : B) : ∃ (w : Set B) (H : B → Frame), IsOpen w ∧ i ∈ w ∧ ContinuousOn H w ∧
      ∀ y ∈ w, (H y).det ≠ 0 ∧ (H y * N i y) 1 0 = 0 ∧ ∀ a b,
        DifferentiableAt ℂ (fun z => H ((U i).symm z) a b) (U i y) := by
    refine eliminate (U i) (N i) i (ht.1 i).1 ((ht.1 i).2.1.mul hc.continuousOn) ?_ ?_
    · unfold N
      rw [Matrix.det_mul]
      exact mul_ne_zero ((ht.1 i).2.2 i (ht.1 i).1) (hp i)
    simp only [N,ep]
    exact hd i
  choose w H hw hx hH he using h
  obtain ⟨U',ht',hu,hU,ec,ed⟩ := shrink ht hA.2.1 w hw hx
  have hh (i : B) : (U' i).source ⊆ (U i).source := fun x h => ((hU i x).mp h).1
  have hh' (i : B) : (U' i).source ⊆ w i := fun x h => ((hU i x).mp h).2
  obtain ⟨A',hA'⟩ := atlas hv hu ht'
  have ha := same_frames hv hA (enlarge hA.2.1 hh ec hA') ht
  obtain ⟨hS,A'',hA'',hb⟩ := reframe hv ht' hA' P hc hp H
    (fun i => (hH i).mono (hh' i)) (fun i x h => (he i x (hh' i h)).1) (by
      intro i x h a b
      simp only [ec,ed]
      exact (he i x (hh' i h)).2.2 a b)
  obtain ⟨A₀,h₀,h₁⟩ := triangular hv hS hA'' (by
    intro i x h
    rw [Matrix.mul_assoc]
    exact (he i x (hh' i h)).2.1)
  exact ⟨A₀,enlarge hA.2.1 hh ec h₀,.trans _ _ _ (.rel _ _ ha)
    (.trans _ _ _ (.rel _ _ hb) h₁)⟩

end ProjectiveDirection


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/659ef23bcdfdd72f7cee59585391cf9111265248/proofs/mo-232728.lean#L12-L1796 (via LTS Wiki)
-- Weierstrass preparation from atlas-lean, revision 035e1808ca0c8983682b74153a02628d616d77ce.
-- The portion below is reproduced from the Apache-2.0 adaptation in mo-232728.
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


open scoped Topology

open scoped ContDiff ENNReal NNReal

/-!
# Weierstrass preparation theorem in `E × ℂ`
-/

namespace MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

/-- Uniform Cauchy-type bound for a re-centered power series. -/
private theorem wprep_changeOrigin_norm_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {W F : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 W F) {r₁ r' : ℝ≥0} (hr' : 0 < r')
    (hr : (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) < p.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : W), ‖y‖ ≤ (r₁ : ℝ) →
      ∀ k : ℕ, ‖p.changeOrigin y k‖ ≤ C / (r' : ℝ) ^ k := by
  have hsumm : Summable (fun s : (Σ k l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) :=
    p.changeOriginSeries_summable_aux₁ hr
  refine ⟨((∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1 : ℝ≥0) : ℝ),
    NNReal.coe_nonneg _, fun y hy k => ?_⟩
  have hy1 : ‖y‖₊ ≤ r₁ := NNReal.coe_le_coe.mpr hy
  have hylt : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    have h1 : (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hy1
    have h2 : (r₁ : ℝ≥0∞) + 0 < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := by
      have h2' : r₁ + 0 < r₁ + r' := add_lt_add_right hr' r₁
      exact_mod_cast h2'
    calc (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) + 0 := by rwa [add_zero]
      _ < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := h2
      _ < p.radius := hr
  have hfib : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) :=
    p.changeOriginSeries_summable_aux₂ hylt k
  have hfib' : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) :=
    (NNReal.summable_sigma.1 hsumm).1 k
  have hle_fib : (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) := by
    apply Summable.tsum_le_tsum _ (hfib.mul_right _) hfib'
    intro s
    apply mul_le_mul_left _ _
    apply mul_le_mul_right _ _
    exact pow_le_pow_left₀ zero_le hy1 _
  have hnn := p.nnnorm_changeOrigin_le k hylt
  have hfib_le_total : (∑' s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    have hinj : Function.Injective (@Sigma.mk ℕ
        (fun k' => Σ l : ℕ, { s : Finset (Fin (k' + l)) // s.card = l }) k) :=
      sigma_mk_injective
    calc (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
        = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          (fun t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }) =>
            ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) (Sigma.mk k s)) := rfl
      _ ≤ (∑' t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) :=
        NNReal.tsum_comp_le_tsum_of_inj hsumm hinj
  have key : ‖p.changeOrigin y k‖₊ * r' ^ k ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    calc ‖p.changeOrigin y k‖₊ * r' ^ k
        ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) * r' ^ k :=
          mul_le_mul_left hnn _
      _ = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k) :=
          (NNReal.tsum_mul_right _ _).symm
      _ ≤ _ := hle_fib.trans hfib_le_total
  have hle : ‖p.changeOrigin y k‖₊ ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) / r' ^ k :=
    (le_div_iff₀ (pow_pos hr' k)).mpr key
  have hleR := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_div, NNReal.coe_pow] at hleR
  exact hleR

/-- Term-by-term integration of a re-centered series along an arc. -/
private theorem wprep_hasSum_arc_integral_changeOrigin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ))
    (h : V) (hh : ‖h‖ < (s : ℝ)) :
    HasSum (fun k : ℕ => ∫ θ in θ₁..θ₂,
        deriv (circleMap c R) θ • ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k)
          fun _ => (h, (0 : ℂ))))
      (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ • H (v₀ + h, circleMap c R θ)) := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hs_lt_radius : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
      rw [ENNReal.coe_add]
      exact le_add_of_nonneg_right zero_le
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hqs : ‖h‖ / (s:ℝ) < 1 := by
    rw [div_lt_one hsR]
    exact hh
  have hqs0 : 0 ≤ ‖h‖ / (s:ℝ) := div_nonneg (norm_nonneg _) hsR.le
  have hsumable : Summable fun n => |R| * C * (‖h‖ / (s:ℝ)) ^ n :=
    (summable_geometric_of_lt_one hqs0 hqs).mul_left _
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k θ => |R| * C * (‖h‖ / (s:ℝ)) ^ k) ?_ ?_ ?_ ?_ ?_
  · -- measurability of each summand
    intro n
    have hseries : ContinuousOn (fun y : V × ℂ => p.changeOrigin y n)
        (Metric.eball 0 p.radius) :=
      (p.hasFPowerSeriesOnBall_changeOrigin n hrad).continuousOn
    have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) :=
      (continuous_const.prodMk
        ((continuous_circleMap c R).sub continuous_const)).continuousOn
    have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyleR
      rw [mem_eball_zero_iff, enorm_eq_nnnorm]
      calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
        _ < p.radius := hs_lt_radius
    have hcoeff : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))
        (Set.uIoc θ₁ θ₂) := by
      have houter : ContinuousOn
          (fun y : V × ℂ => (p.changeOrigin y n) fun _ => (h, (0 : ℂ)))
          (Metric.eball 0 p.radius) :=
        (ContinuousMultilinearMap.apply ℂ _ _ (fun _ => (h, (0 : ℂ)))).continuous.comp_continuousOn
          hseries
      exact houter.comp hinner hmaps
    have hcont : ContinuousOn
        (fun θ => deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))))
        (Set.uIoc θ₁ θ₂) :=
      hderiv_cont.continuousOn.smul hcoeff
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · -- pointwise norm bound
    intro n
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hN1 := hC ((0 : V), circleMap c R θ - ζ₁) hyle n
    have hop : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖
        ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n := by
      have hle := ContinuousMultilinearMap.le_opNorm
        (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) (fun _ => (h, (0 : ℂ)))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      have hnorm : (‖(h, (0 : ℂ))‖ : ℝ) = ‖h‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      rwa [hnorm] at hle
    have hS : (0:ℝ) < (s:ℝ) ^ n := pow_pos hsR n
    have hMC : ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n
        ≤ C / (s:ℝ) ^ n * ‖h‖ ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      exact hN1
    calc ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))‖
        = ‖deriv (circleMap c R) θ‖ *
          ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ :=
          norm_smul _ _
      _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ := by
          rw [hderiv]
      _ ≤ |R| * (‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n) := by
          gcongr
      _ ≤ |R| * (C / (s:ℝ) ^ n * ‖h‖ ^ n) :=
          mul_le_mul_of_nonneg_left hMC (abs_nonneg _)
      _ = |R| * C * (‖h‖ / (s:ℝ)) ^ n := by
          rw [div_pow]
          ring
  · -- summability of the bound
    apply Filter.Eventually.of_forall
    intro θ _
    exact hsumable
  · -- integrability of the summed bound
    rw [show (fun t => ∑' n, |R| * C * (‖h‖ / (s:ℝ)) ^ n)
        = fun _ => |R| * C * (1 - ‖h‖ / (s:ℝ))⁻¹ from
      funext (fun t => by rw [tsum_mul_left, tsum_geometric_of_lt_one hqs0 hqs])]
    exact intervalIntegrable_const
  · -- pointwise sums
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hylt : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r := by
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g1 : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        have g3 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s + s :=
          le_trans g2 (le_add_of_nonneg_right zero_le)
        exact ENNReal.coe_le_coe.mpr g3
      exact lt_of_le_of_lt g1 hss
    have hco := hH.changeOrigin (y := ((0 : V), circleMap c R θ - ζ₁)) hylt
    have h10 : ‖(h, (0 : ℂ))‖ = ‖h‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    have hmem : (h, (0 : ℂ)) ∈
        Metric.eball (0 : V × ℂ) (r - ‖((0 : V), circleMap c R θ - ζ₁)‖₊) := by
      have g1 : ‖(h, (0 : ℂ))‖₊ < s := by
        rw [← NNReal.coe_lt_coe, coe_nnnorm, h10]
        exact hh
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g3 : ‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ < s + s :=
        add_lt_add_of_lt_of_le g1 g2
      have g4 : ((‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          < (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        exact_mod_cast g3
      rw [ENNReal.coe_add] at g4
      have g5 : ((‖(h, (0 : ℂ))‖₊ : ℝ≥0) : ℝ≥0∞) +
          ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r :=
        lt_of_lt_of_le g4 (le_of_lt hss)
      rw [mem_eball_zero_iff, enorm_eq_nnnorm, lt_tsub_iff_right]
      exact g5
    have hsum := hco.hasSum hmem
    have hcenter : (v₀, ζ₁) + ((0 : V), circleMap c R θ - ζ₁) + (h, 0)
        = (v₀ + h, circleMap c R θ) := by
      ext <;> simp
    rw [hcenter] at hsum
    exact hsum.const_smul _

/-- Analyticity of an arc integral in the parameter. -/
private theorem wprep_analyticAt_arc_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ)) :
    AnalyticAt ℂ (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) :=
    (continuous_const.prodMk
      ((continuous_circleMap c R).sub continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
    intro θ hθ
    have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
      simpa [Prod.norm_mk] using hcov θ hθ
    have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
      NNReal.coe_le_coe.mpr hyleR
    have hs_lt : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
      have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
        rw [ENNReal.coe_add]
        exact le_add_of_nonneg_right zero_le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
        ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
      _ < p.radius := hs_lt
  set Q : FormalMultilinearSeries ℂ V ℂ := fun k =>
    ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
      ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) with hQdef
  have hseries : ∀ k : ℕ, ContinuousOn (fun y : V × ℂ => p.changeOrigin y k)
      (Metric.eball 0 p.radius) := fun k =>
    (p.hasFPowerSeriesOnBall_changeOrigin k hrad).continuousOn
  have hcontMl : ∀ k : ℕ, ContinuousOn
      (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)))
      (Set.uIcc θ₁ θ₂) := by
    intro k
    have hM : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))
        (Set.uIcc θ₁ θ₂) := by
      have hcomp : Continuous (fun M : ContinuousMultilinearMap ℂ
          (fun _ : Fin k => V × ℂ) ℂ => M.compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) :=
        ContinuousMultilinearMap.continuous_precomp _
      exact (hcomp.comp_continuousOn (hseries k)).comp hinner hmaps
    exact hderiv_cont.continuousOn.smul hM
  have heval : ∀ (k : ℕ) (hh : V),
      Q k (fun _ => hh) = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
    intro k hh
    have hint : IntervalIntegrable (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) MeasureTheory.volume θ₁ θ₂ :=
      (hcontMl k).intervalIntegrable
    have hcomm := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
      (fun _ => hh)).intervalIntegral_comp_comm hint
    calc Q k (fun _ => hh)
        = (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ (fun _ => hh)) (Q k) :=
          ContinuousMultilinearMap.apply_apply.symm
      _ = ∫ θ in θ₁..θ₂, (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
          (fun _ => hh)) (deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) := by
          rw [hQdef]
          exact hcomm.symm
      _ = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
          congr 1
  have hQbound : ∀ k : ℕ,
      ‖Q k‖ ≤ |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by
    intro k
    have hper : ∀ θ ∈ Set.uIoc θ₁ θ₂,
        ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
        ≤ |R| * (C / (s:ℝ) ^ k) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have hMk := hC ((0 : V), circleMap c R θ - ζ₁) hyleR k
      have hcomp : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ ≤ C / (s:ℝ) ^ k := by
        calc ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖
            ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ *
              ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ * 1 := by
              have hprod : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ ≤ 1 := by
                refine Finset.prod_le_one ?_ ?_
                · intro i _
                  exact norm_nonneg _
                · intro i _
                  exact ContinuousLinearMap.norm_inl_le_one ℂ V ℂ
              exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ := mul_one _
          _ ≤ C / (s:ℝ) ^ k := hMk
      calc ‖deriv (circleMap c R) θ •
            ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
          = ‖deriv (circleMap c R) θ‖ *
            ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := norm_smul _ _
        _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := by rw [hderiv]
        _ ≤ |R| * (C / (s:ℝ) ^ k) := by
            gcongr
    calc ‖Q k‖ ≤ (|R| * (C / (s:ℝ) ^ k)) * |θ₂ - θ₁| := by
            rw [hQdef]
            exact intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ => hper θ hθ)
      _ = |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by ring
  have hrad_Q : ((s : ℝ≥0) : ℝ≥0∞) ≤ Q.radius := by
    refine Q.le_radius_of_bound (|θ₂ - θ₁| * (|R| * C)) fun k => ?_
    have hSk : (s:ℝ) ^ k ≠ 0 := (pow_pos hsR k).ne'
    calc ‖Q k‖ * (s:ℝ) ^ k
        ≤ (|θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k))) * (s:ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hQbound k) (pow_nonneg hsR.le k)
      _ = |θ₂ - θ₁| * (|R| * C) := by
          field_simp
  have hHB : HasFPowerSeriesOnBall (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) Q v₀ ↑s := by
    refine ⟨hrad_Q, by exact_mod_cast hs0, fun {y} hy => ?_⟩
    rw [mem_eball_zero_iff, enorm_eq_nnnorm] at hy
    have hyR : ‖y‖ < (s:ℝ) := by
      have h2 : ‖y‖₊ < s := by exact_mod_cast hy
      exact_mod_cast h2
    have hN2 := wprep_hasSum_arc_integral_changeOrigin H p v₀ ζ₁ r hH s hs0 hss
      c R θ₁ θ₂ hcov y hyR
    have hterm : ∀ k : ℕ, (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (y, (0 : ℂ))))
        = Q k (fun _ => y) := fun k => (heval k y).symm
    simpa only [hterm] using hN2
  exact hHB.analyticAt

/-- Analyticity of a parametric circle integral. -/
private theorem wprep_analyticAt_circleIntegral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (v₀ : V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hH : ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v₀, ζ)) :
    AnalyticAt ℂ (fun v => ∮ ζ in C(c, R), H (v, ζ)) v₀ := by
  have hall : ∀ θ : ℝ, ∃ (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall H p (v₀, circleMap c R θ) r ∧ ∃ (s : ℝ≥0),
        0 < s ∧ ((s + s : ℝ≥0) : ℝ≥0∞) < r := by
    intro θ
    have hmem : circleMap c R θ ∈ Metric.sphere c R :=
      circleMap_mem_sphere c hR.le θ
    obtain ⟨p, r, hpr⟩ := hH _ hmem
    obtain ⟨s₀, hs0a, hs0b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpr.r_pos
    have hs0' : (0 : ℝ≥0) < s₀ := by exact_mod_cast hs0a
    refine ⟨p, r, hpr, s₀ / 2, by positivity, ?_⟩
    have hadd : s₀ / 2 + s₀ / 2 = s₀ := add_halves _
    calc (((s₀ / 2 + s₀ / 2 : ℝ≥0)) : ℝ≥0∞) = ((s₀ : ℝ≥0) : ℝ≥0∞) := by
          rw [hadd]
      _ < r := hs0b
  choose p r hpr s hs0 hss using hall
  have hopen : ∀ θ : ℝ, IsOpen
      (circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ)) :=
    fun θ => (continuous_circleMap c R).isOpen_preimage _ Metric.isOpen_ball
  have hcover : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ ⋃ θ : ℝ,
      circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ) := by
    intro t ht
    rw [Set.mem_iUnion]
    refine ⟨t, Metric.mem_ball_self ?_⟩
    show (0 : ℝ) < ((s t : ℝ≥0) : ℝ)
    exact_mod_cast hs0 t
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / δ)
  have h2pid : (0 : ℝ) < 2 * Real.pi / δ := div_pos (by positivity) hδ0
  have hnR : (0 : ℝ) < (n : ℝ) := lt_trans h2pid hn
  have hnR0 : ((n : ℕ) : ℝ) ≠ 0 := ne_of_gt hnR
  set t : ℕ → ℝ := fun k => 2 * Real.pi * k / n with ht
  have ht0 : t 0 = 0 := by simp [ht]
  have htn : t n = 2 * Real.pi := by
    rw [ht]
    beta_reduce
    exact mul_div_cancel_right₀ _ hnR0
  have hdiff : ∀ k : ℕ, t (k + 1) - t k = 2 * Real.pi / n := by
    intro k
    rw [ht]
    beta_reduce
    rw [← sub_div]
    congr 1
    push_cast
    ring
  have htle : ∀ k : ℕ, t k ≤ t (k + 1) := by
    intro k
    have hnn : (0 : ℝ) ≤ 2 * Real.pi / n := le_of_lt (div_pos (by positivity) hnR)
    linarith [hdiff k]
  have htk0 : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    rw [ht]
    beta_reduce
    exact div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))
      (Nat.cast_nonneg n)
  have htkn : ∀ k : ℕ, k ≤ n → t k ≤ 2 * Real.pi := by
    intro k hk
    rw [ht]
    beta_reduce
    have hkn : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnR]
      exact_mod_cast hk
    calc 2 * Real.pi * k / n = (2 * Real.pi) * ((k : ℝ) / n) := by ring
      _ ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = 2 * Real.pi := mul_one _
  have h2pi : 2 * Real.pi / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnR]
    have h2 := (div_lt_iff₀ hδ0).mp hn
    linarith
  have hder : Continuous fun θ => deriv (circleMap c R) θ := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hAk : ∀ k ∈ Finset.range n, AnalyticAt ℂ (fun v =>
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hmem : t k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.mem_Icc.mpr ⟨htk0 k, htkn k (le_of_lt hkn)⟩
    obtain ⟨θk, hθk⟩ := hδ (t k) hmem
    have hcov : ∀ θ ∈ Set.uIcc (t k) (t (k + 1)),
        ‖circleMap c R θ - circleMap c R θk‖ ≤ ((s θk : ℝ≥0) : ℝ) := by
      intro θ hθ
      have hIk : θ ∈ Set.Icc (t k) (t (k + 1)) := by
        rw [← Set.uIcc_of_le (htle k)]
        exact hθ
      have hmem2 : θ ∈ Metric.ball (t k) δ := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ θ - t k by linarith [hIk.1])]
        have hle : θ - t k ≤ t (k + 1) - t k := by linarith [hIk.2]
        have hlt : t (k + 1) - t k < δ := by
          rw [hdiff k]
          exact h2pi
        linarith
      have hU : circleMap c R θ ∈ Metric.ball (circleMap c R θk) (s θk) :=
        hθk hmem2
      have hball : dist (circleMap c R θ) (circleMap c R θk)
          < ((s θk : ℝ≥0) : ℝ) :=
        Metric.mem_ball.mp hU
      rw [dist_eq_norm] at hball
      exact le_of_lt hball
    exact wprep_analyticAt_arc_integral H (p θk) v₀ (circleMap c R θk) (r θk)
      (hpr θk) (s θk) (hs0 θk) (hss θk) c R (t k) (t (k + 1)) hcov
  have hsumA : AnalyticAt ℂ (fun v => ∑ k ∈ Finset.range n,
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ :=
    Finset.analyticAt_fun_sum _ (fun k hk => hAk k hk)
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v, ζ) := by
    have hopen2 := isOpen_analyticAt ℂ H
    have hpt : ∀ ζ₀ ∈ Metric.sphere c R,
        ∀ᶠ p in 𝓝 (v₀, ζ₀), AnalyticAt ℂ H (p.1, p.2) := by
      intro ζ₀ hζ₀
      have hmem : (v₀, ζ₀) ∈ {x : V × ℂ | AnalyticAt ℂ H x} := hH ζ₀ hζ₀
      have hev0 : ∀ᶠ p in 𝓝 (v₀, ζ₀), p ∈ {x : V × ℂ | AnalyticAt ℂ H x} :=
        hopen2.mem_nhds hmem
      refine hev0.mono fun p hp => ?_
      rw [Prod.mk.eta]
      exact hp
    exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere c R) hpt
  have heq : (fun v => ∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ)) =ᶠ[𝓝 v₀]
      (fun v => ∮ ζ in C(c, R), H (v, ζ)) := by
    filter_upwards [hev] with v hv
    have hcv : ContinuousOn (fun ζ => H (v, ζ)) (Metric.sphere c R) := by
      refine continuousOn_of_forall_continuousAt fun ζ hζ => ?_
      have h1 : ContinuousAt H (v, ζ) := (hv ζ hζ).continuousAt
      have h2 : ContinuousAt (fun ζ' : ℂ => ((v, ζ') : V × ℂ)) ζ :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact h1.comp h2
    have hpiece : ∀ k < n, IntervalIntegrable
        (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
        MeasureTheory.volume (t k) (t (k + 1)) := by
      intro k hk
      have hFc : ContinuousOn
          (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
          (Set.uIcc (t k) (t (k + 1))) :=
        hder.continuousOn.smul (hcv.comp (continuous_circleMap c R).continuousOn
          (fun θ _ => circleMap_mem_sphere c hR.le θ))
      exact hFc.intervalIntegrable
    change (∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
      = (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
    have hbase := intervalIntegral.sum_integral_adjacent_intervals (a := t)
      (f := fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ)) hpiece
    rw [ht0, htn] at hbase
    exact hbase
  exact hsumA.congr heq

/-- Laurent-coefficient evaluation, vanishing part. -/
private theorem wprep_circleIntegral_pow_ratio_eq_zero
    (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n k : ℕ) (hnk : n ≤ k) :
    (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ n) = 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hF : DifferentiableOn ℂ (fun ζ => g ζ * ζ ^ (k - n))
      (Metric.closedBall 0 ρ) :=
    hg.mul (differentiableOn_pow _)
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ 0 := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hEq : Set.EqOn (fun ζ => g ζ * ζ ^ k / ζ ^ n)
      (fun ζ => g ζ * ζ ^ (k - n)) (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    change g ζ * ζ ^ k / ζ ^ n = g ζ * ζ ^ (k - n)
    rw [div_eq_mul_inv, mul_assoc, ← pow_sub₀ ζ (hne ζ hζ) hnk]
  rw [circleIntegral.integral_congr hρ0 hEq]
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0
    Set.countable_empty hF.continuousOn (fun z hz => hF.differentiableAt
      (Metric.closedBall_mem_nhds_of_mem hz.1))

/-- Laurent-coefficient evaluation, residue part. -/
private theorem wprep_circleIntegral_pow_ratio_eq_two_pi_I
    (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n k : ℕ) (hnk : k + 1 = n) :
    (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ n) = 2 * Real.pi * Complex.I * g 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hw : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ 0 := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hEq : Set.EqOn (fun ζ => g ζ * ζ ^ k / ζ ^ n)
      (fun ζ => (ζ - 0)⁻¹ • g ζ) (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hζ0 := hne ζ hζ
    have hζk : ζ ^ k ≠ 0 := pow_ne_zero _ hζ0
    subst hnk
    change g ζ * ζ ^ k / ζ ^ (k + 1) = (ζ - 0)⁻¹ • g ζ
    rw [sub_zero, smul_eq_mul]
    field_simp
    ring
  rw [circleIntegral.integral_congr hρ0 hEq, hg.circleIntegral_sub_inv_smul hw,
    smul_eq_mul]

/-- Geometric-sum quotient identity. -/
private theorem wprep_geom_div (x y : ℂ) (n : ℕ) (hxy : x ≠ y) :
    (x ^ n - y ^ n) / (x - y)
      = ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  exact ((eq_div_iff hsub).mpr (geom_sum₂_mul x y n)).symm

/-- Difference of monic-polynomial values, split off. -/
private theorem wprep_poly_sub (d : ℕ) (b : Fin d → ℂ) (ζ w : ℂ) :
    (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))
      = (ζ ^ d - w ^ d)
        + ∑ j : Fin d, b j * (ζ ^ (j : ℕ) - w ^ (j : ℕ)) := by
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (mul_sub _ _ _).symm)

/-- Quotient of monic-polynomial values by `ζ - w`. -/
private theorem wprep_poly_div (d : ℕ) (b : Fin d → ℂ) (ζ w : ℂ) (hζw : ζ ≠ w) :
    ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)
      = (∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
        + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
          ζ ^ i * w ^ ((j : ℕ) - 1 - i) := by
  rw [wprep_poly_sub, add_div, wprep_geom_div ζ w d hζw]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, wprep_geom_div ζ w (j : ℕ) hζw]

/-- Splitting of the Cauchy integrand. -/
private theorem wprep_split_integrand (d : ℕ) (b : Fin d → ℂ) (h : ℂ → ℂ)
    (ζ w : ℂ) (hP : ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0) (hζw : ζ ≠ w) :
    (ζ - w)⁻¹ • h ζ
      = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
          (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))
        + h ζ * (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
            - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) := by
  have hsub : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
  have hS := wprep_poly_div d b ζ w hζw
  have hAD : (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w) ≠ 0 :=
    mul_ne_zero hP hsub
  rw [smul_eq_mul, inv_mul_eq_div, hS]
  have e1 : (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))
        * (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))
      = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) * h ζ /
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)) := by
    rw [mul_div_assoc]
  have e2 : h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i))
        / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      = h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w) /
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)) := by
    rw [eq_div_iff hAD, ← mul_assoc, div_mul_cancel₀ _ hP]
  have hnum : (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) * h ζ
        + h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w)
      = (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * h ζ := by
    have hSmul : ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w)
        = (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) := by
      rw [← hS]
      exact div_mul_cancel₀ _ hsub
    linear_combination h ζ * hSmul
  rw [e1, e2, ← add_div, hnum, mul_div_mul_left _ _ hP]

/-- Distribution of the remainder over the geometric sums. -/
private theorem wprep_remainder_distrib (d : ℕ) (b : Fin d → ℂ) (h : ℂ → ℂ)
    (ζ w : ℂ) :
    h ζ * (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
        + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
          ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      = (∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        + ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) := by
  rw [← mul_div_assoc, mul_add, add_div]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Integrability of the moment integrands. -/
private theorem wprep_moment_integrable
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0) :
    ∀ i : ℕ, CircleIntegrable
      (fun ζ => h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ := by
  intro i
  have hhcont : ContinuousOn h (Metric.sphere 0 ρ) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hAsum : Continuous fun ζ : ℂ => ∑ j : Fin d, b j * ζ ^ (j : ℕ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_pow _)
  have hAcont : ContinuousOn
      (fun ζ : ℂ => ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      (Metric.sphere 0 ρ) :=
    ((continuous_pow d).add hAsum).continuousOn
  have hdiv : CircleIntegrable
      (fun ζ : ℂ => h ζ / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ :=
    (hhcont.div hAcont (fun ζ hζ => hb ζ hζ)).circleIntegrable hρ.le
  have hpowc : ContinuousOn (fun ζ : ℂ => ζ ^ i) (Metric.sphere 0 |ρ|) := by
    rw [abs_of_nonneg hρ.le]
    exact (continuous_pow i).continuousOn.mono (Set.subset_univ _)
  have e : (fun ζ => h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      = (fun ζ => ζ ^ i) *
        (fun ζ => h ζ / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) := by
    funext ζ
    simp only [Pi.mul_apply]
    ring
  rw [e]
  exact CircleIntegrable.continuousOn_mul hdiv hpowc

/-- The remainder integral vanishes. -/
private theorem wprep_remainder_integral_eq_zero
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0)
    (hmom : ∀ i : ℕ, i < d →
      (∮ ζ in C((0 : ℂ), ρ), h ζ * ζ ^ i /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0)
    (w : ℂ) :
    (∮ ζ in C((0 : ℂ), ρ), h ζ *
        (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hint := wprep_moment_integrable h ρ hρ hh d b hb
  have hF : ∀ i : ℕ, CircleIntegrable
      (fun ζ => w ^ (d - 1 - i) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro i
    have hc : ContinuousOn (fun _ : ℂ => w ^ (d - 1 - i))
        (Metric.sphere 0 |ρ|) := by
      rw [abs_of_nonneg hρ.le]
      exact continuous_const.continuousOn
    exact CircleIntegrable.continuousOn_mul (hint i) hc
  have hG : ∀ (j : Fin d) (i : ℕ), CircleIntegrable
      (fun ζ => (b j * w ^ ((j : ℕ) - 1 - i)) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro j i
    have hc : ContinuousOn (fun _ : ℂ => b j * w ^ ((j : ℕ) - 1 - i))
        (Metric.sphere 0 |ρ|) := by
      rw [abs_of_nonneg hρ.le]
      exact continuous_const.continuousOn
    exact CircleIntegrable.continuousOn_mul (hint i) hc
  have hinner : ∀ j : Fin d, CircleIntegrable
      (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ :=
    fun j => CircleIntegrable.sum _ (fun i _ => hG j i)
  have hinnerL : ∀ j : Fin d, CircleIntegrable
      (fun ζ => ∑ i ∈ Finset.range (j : ℕ),
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro j
    have heq : Set.EqOn (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (fun ζ => ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp (hinner j)
  have hsum1 : CircleIntegrable
      (fun ζ => ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    have hbase : CircleIntegrable (∑ i ∈ Finset.range d, fun ζ : ℂ =>
        w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ :=
      CircleIntegrable.sum _ (fun i _ => hF i)
    have heq : Set.EqOn (∑ i ∈ Finset.range d, fun ζ : ℂ =>
        w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (fun ζ => ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp hbase
  have hsum2 : CircleIntegrable
      (fun ζ => ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    have hbase : CircleIntegrable (∑ j : Fin d,
        (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))) 0 ρ :=
      CircleIntegrable.sum _ (fun j _ => hinner j)
    have heq : Set.EqOn (∑ j : Fin d,
        (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))))
        (fun ζ => ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp hbase
  rw [circleIntegral.integral_congr hρ0
    (fun ζ _ => wprep_remainder_distrib d b h ζ w),
    circleIntegral.integral_add hsum1 hsum2]
  have eS1 : (∮ ζ in C((0 : ℂ), ρ), ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
      (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
    rw [circleIntegral.integral_fun_sum (fun i hi => hF i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul,
      hmom i (Finset.mem_range.mp hi), mul_zero]
  have eS2 : (∮ ζ in C((0 : ℂ), ρ), ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
      (b j * w ^ ((j : ℕ) - 1 - i)) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
    rw [circleIntegral.integral_fun_sum (fun j _ => hinnerL j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [circleIntegral.integral_fun_sum (fun i _ => hG j i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul,
      hmom i (lt_trans (Finset.mem_range.mp hi) j.is_lt), mul_zero]
  rw [eS1, eS2, add_zero]

/-- One-variable division by a monic polynomial with vanishing moments. -/
private theorem wprep_eq_mul_circleIntegral_of_moments_eq_zero
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0)
    (hmom : ∀ i : ℕ, i < d →
      (∮ ζ in C((0 : ℂ), ρ), h ζ * ζ ^ i /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0)
    (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ρ) :
    h w = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
      ((2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
        h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))) := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hCauchy : (∮ ζ in C((0 : ℂ), ρ), (ζ - w)⁻¹ • h ζ)
      = (2 * Real.pi * Complex.I) • h w :=
    hh.circleIntegral_sub_inv_smul hw
  have hwnorm : ‖w‖ < ρ := by
    have h1 : dist w 0 < ρ := Metric.mem_ball.mp hw
    rwa [dist_zero_right] at h1
  have hζw : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ w := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon] at hζ
    linarith
  have hhcont : ContinuousOn h (Metric.sphere 0 ρ) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hAsum : Continuous fun ζ : ℂ => ∑ j : Fin d, b j * ζ ^ (j : ℕ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_pow _)
  have hAcont : ContinuousOn
      (fun ζ : ℂ => ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      (Metric.sphere 0 ρ) :=
    ((continuous_pow d).add hAsum).continuousOn
  have hsubc : ContinuousOn (fun ζ : ℂ => ζ - w) (Metric.sphere 0 ρ) :=
    (continuous_id.sub continuous_const).continuousOn
  have hQint : CircleIntegrable (fun ζ =>
      (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
        (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))) 0 ρ := by
    have hden : ContinuousOn
        (fun ζ : ℂ => (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))
        (Metric.sphere 0 ρ) := hAcont.mul hsubc
    have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w) ≠ 0 :=
      fun ζ hζ => mul_ne_zero (hb ζ hζ) (sub_ne_zero.mpr (hζw ζ hζ))
    have hcont : ContinuousOn (fun ζ : ℂ =>
        (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
          (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.mul continuous_const.continuousOn ?_
      exact hhcont.div hden hne
    exact hcont.circleIntegrable hρ.le
  have hRint : CircleIntegrable (fun ζ => h ζ *
      (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ := by
    have hQcont : ContinuousOn (fun ζ : ℂ =>
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.div ?_ hsubc ?_
      · exact hAcont.sub continuous_const.continuousOn
      · exact fun ζ hζ => sub_ne_zero.mpr (hζw ζ hζ)
    have hcont : ContinuousOn (fun ζ : ℂ => h ζ *
        (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
        (Metric.sphere 0 ρ) := by
      have hmul := hhcont.mul (hQcont.div hAcont (fun ζ hζ => hb ζ hζ))
      refine hmul.congr fun ζ _ => ?_
      rw [Pi.mul_apply, Pi.div_apply, mul_div_assoc]
    exact hcont.circleIntegrable hρ.le
  have hR := wprep_remainder_integral_eq_zero h ρ hρ hh d b hb hmom w
  have hR0 : (∮ ζ in C((0 : ℂ), ρ), h ζ *
      (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0 := by
    have hEq : Set.EqOn (fun ζ => h ζ *
        (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
        (fun ζ => h ζ *
          (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
            + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
              ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
            (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 ρ) := by
      intro ζ hζ
      change h ζ * (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) = h ζ *
        (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      rw [wprep_poly_div d b ζ w (hζw ζ hζ), mul_div_assoc]
    rw [circleIntegral.integral_congr hρ0 hEq]
    exact hR
  rw [circleIntegral.integral_congr hρ0
    (fun ζ hζ => wprep_split_integrand d b h ζ w (hb ζ hζ) (hζw ζ hζ)),
    circleIntegral.integral_add hQint hRint, hR0, add_zero,
    circleIntegral.integral_const_mul, smul_eq_mul] at hCauchy
  have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  calc h w = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) * h w) :=
        (inv_mul_cancel_left₀ h2 _).symm
    _ = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
          h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))) := by
        rw [← hCauchy]
        ring

/-- Choice of radii and setup facts. -/
private theorem wprep_setup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ))
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ r ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r) ∧
      DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ) ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) ∧
      (∀ z : E, ‖z‖ < r →
        DifferentiableOn ℂ (fun ζ => f (z, ζ)) (Metric.closedBall (0 : ℂ) ρ)) := by
  obtain ⟨r, hr0, hfr⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨rg, hrg0, hgr⟩ := hg.exists_ball_analyticOnNhd
  rw [Metric.eventually_nhds_iff] at h_order
  obtain ⟨ε, hε0, hε⟩ := h_order
  have hmin : 0 < min r (min rg ε) := lt_min hr0 (lt_min hrg0 hε0)
  set ρ := min r (min rg ε) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρr : ρ < r := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < r := by linarith [min_le_left r (min rg ε), hmin]
  have hρrg : ρ < rg := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < rg := by linarith [min_le_right r (min rg ε), min_le_left rg ε, hmin]
  have hρε : ρ < ε := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < ε := by linarith [min_le_right r (min rg ε), min_le_right rg ε, hmin]
  refine ⟨r, ρ, hρ0, hρr, hfr, ?_, ?_, ?_⟩
  · -- `g` is differentiable on the closed ball of radius `ρ`
    have hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) rg) := hgr.differentiableOn
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) rg := by
      intro ζ hζ
      rw [Metric.mem_ball]
      have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      calc dist ζ 0 ≤ ρ := hζ'
        _ < rg := hρrg
    exact hgd.mono hsub
  · -- the order hypothesis holds on the closed ball
    intro ζ hζ
    have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
    have hmem : ζ ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball]
      calc dist ζ 0 ≤ ρ := hζ'
        _ < ε := hρε
    exact hε hmem
  · -- each slice is differentiable on the closed ball
    intro z hz
    have hpair : DifferentiableOn ℂ (fun ζ => (z, ζ)) (Metric.closedBall (0 : ℂ) ρ) :=
      (differentiableOn_const z).prodMk differentiableOn_id
    have hmaps : Set.MapsTo (fun ζ => (z, ζ)) (Metric.closedBall (0 : ℂ) ρ)
        (Metric.ball (0 : E × ℂ) r) := by
      intro ζ hζ
      change (z, ζ) ∈ Metric.ball (0 : E × ℂ) r
      have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      have hζn : ‖ζ‖ ≤ ρ := by simpa using hζ'
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
      calc max ‖z‖ ‖ζ‖ ≤ max ‖z‖ ρ := by
            apply max_le_max le_rfl hζn
        _ < r := by
            rw [max_lt_iff]
            exact ⟨hz, hρr⟩
    exact (hfr.differentiableOn.comp hpair hmaps)

/-- The monic polynomial stays nonzero on the circle near `b = 0`. -/
private theorem wprep_monic_ne_zero_eventually
    (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0 := by
  have hcont : Continuous (fun p : (Fin d → ℂ) × ℂ =>
      p.2 ^ d + ∑ j : Fin d, p.1 j * p.2 ^ (j : ℕ)) := by
    refine Continuous.add ?_ (continuous_finsetSum _ fun j _ => ?_)
    · change Continuous ((Prod.snd : (Fin d → ℂ) × ℂ → ℂ) ^ d)
      exact continuous_snd.pow d
    · refine Continuous.mul ?_ ?_
      · exact (continuous_apply j).comp continuous_fst
      · change Continuous ((Prod.snd : (Fin d → ℂ) × ℂ → ℂ) ^ (j : ℕ))
        exact continuous_snd.pow (j : ℕ)
  have hne : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) ρ, ζ₀ ≠ 0 := by
    intro ζ₀ hζ₀ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hpt : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ), ζ₀),
        p.2 ^ d + ∑ j : Fin d, p.1 j * p.2 ^ (j : ℕ) ≠ 0 := by
    intro ζ₀ hζ₀
    have hval : ((0 : Fin d → ℂ), ζ₀).2 ^ d +
        ∑ j : Fin d, ((0 : Fin d → ℂ), ζ₀).1 j * ((0 : Fin d → ℂ), ζ₀).2 ^ (j : ℕ)
        ≠ 0 := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact pow_ne_zero _ (hne ζ₀ hζ₀)
    exact hcont.continuousAt.eventually_ne hval
  exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere _ _) hpt

/-- Analyticity of the moment map. -/
private theorem wprep_analyticAt_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) := by
  refine analyticAt_pi_iff.mpr fun m => ?_
  refine wprep_analyticAt_circleIntegral
    (fun p : (E × (Fin d → ℂ)) × ℂ => f (p.1.1, p.2) * p.2 ^ (m : ℕ) /
      (p.2 ^ d + ∑ j : Fin d, p.1.2 j * p.2 ^ (j : ℕ)))
    (0, 0) 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : (ζ₀ ^ d + ∑ j : Fin d, ((0, 0) : E × (Fin d → ℂ)).2 j * ζ₀ ^ (j : ℕ))
      ≠ 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact pow_ne_zero _ hζ0
  have hfst1 : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.1) ((0, 0), ζ₀) :=
    analyticAt_fst.comp analyticAt_fst
  have hfst2 : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.2) ((0, 0), ζ₀) :=
    analyticAt_snd.comp analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.2) ((0, 0), ζ₀) :=
    analyticAt_snd
  have hcoord : ∀ j : Fin d, AnalyticAt ℂ
      (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.2 j) ((0, 0), ζ₀) := by
    intro j
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp hfst2
  fun_prop

/-- Analyticity of the quotient integral. -/
private theorem wprep_analyticAt_quotient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    AnalyticAt ℂ (fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2)))
      ((0, 0), 0) := by
  refine wprep_analyticAt_circleIntegral
    (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => f (p.1.1.1, p.2) /
      ((p.2 ^ d + ∑ j : Fin d, p.1.1.2 j * p.2 ^ (j : ℕ)) * (p.2 - p.1.2)))
    ((0, 0), 0) 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : ((ζ₀ ^ d + ∑ j : Fin d, ((0, 0) : E × (Fin d → ℂ)).2 j * ζ₀ ^ (j : ℕ))
      * (ζ₀ - (((0, 0), 0) : (E × (Fin d → ℂ)) × ℂ).2)) ≠ 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ0) hζ0
  have h111 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.1)
      (((0, 0), 0), ζ₀) :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  have h112 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h12 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd.comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd
  have hcoord : ∀ j : Fin d, AnalyticAt ℂ
      (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.2 j) (((0, 0), 0), ζ₀) := by
    intro j
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp h112
  fun_prop

/-- Analyticity of the linearized moment map along a line. -/
private theorem wprep_analyticAt_moment_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    (α : Fin d → ℂ) :
    AnalyticAt ℂ (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (0, ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 := by
  refine analyticAt_pi_iff.mpr fun m => ?_
  refine wprep_analyticAt_circleIntegral
    (fun q : ℂ × ℂ => f (0, q.2) * q.2 ^ (m : ℕ) *
      (∑ j : Fin d, α j * q.2 ^ (j : ℕ)) /
      (q.2 ^ d * (q.2 ^ d + ∑ j : Fin d, (q.1 • α) j * q.2 ^ (j : ℕ))))
    0 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : (ζ₀ ^ d * (ζ₀ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ₀ ^ (j : ℕ)))
      ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ0) (pow_ne_zero _ hζ0)
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) (0, ζ₀) := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) (0, ζ₀) := analyticAt_snd
  have hsmul : ∀ j : Fin d, AnalyticAt ℂ
      (fun q : ℂ × ℂ => (q.1 • α) j) (0, ζ₀) := by
    intro j
    have e : (fun q : ℂ × ℂ => (q.1 • α) j) = (fun q : ℂ × ℂ => q.1 • α j) := by
      funext q
      exact Pi.smul_apply _ _ _
    rw [e]
    exact analyticAt_fst.smul analyticAt_const
  fun_prop

/-- Base values of the moments vanish. -/
private theorem wprep_moment_base_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) = 0 := by
  funext m
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hEq : Set.EqOn (fun ζ => f (0, ζ) * ζ ^ (m : ℕ) / ζ ^ d)
      (fun ζ => g ζ * ζ ^ (d + (m : ℕ)) / ζ ^ d)
      (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    change f (0, ζ) * ζ ^ (m : ℕ) / ζ ^ d = g ζ * ζ ^ (d + (m : ℕ)) / ζ ^ d
    rw [hfg ζ hmem]
    ring
  rw [circleIntegral.integral_congr hρ0 hEq]
  exact wprep_circleIntegral_pow_ratio_eq_zero g ρ hρ hg d (d + (m : ℕ))
    (Nat.le_add_right _ _)

/-- Base value of the quotient integral. -/
private theorem wprep_quotient_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C((0 : ℂ), ρ), f (0, ζ) /
      ((ζ ^ d + ∑ j : Fin d, ((0 : E × (Fin d → ℂ)).2) j * ζ ^ (j : ℕ)) *
        (ζ - 0))) = g 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  simp only [Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero]
  have hEq : Set.EqOn (fun ζ => f (0, ζ) / (ζ ^ d * ζ))
      (fun ζ => g ζ * ζ ^ 0 / ζ ^ 1)
      (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    have hζ0 : ζ ≠ 0 := by
      intro hcon
      rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
      linarith
    have hpow : ζ ^ d ≠ 0 := pow_ne_zero _ hζ0
    change f (0, ζ) / (ζ ^ d * ζ) = g ζ * ζ ^ 0 / ζ ^ 1
    rw [hfg ζ hmem]
    field_simp
  rw [circleIntegral.integral_congr hρ0 hEq,
    wprep_circleIntegral_pow_ratio_eq_two_pi_I g ρ hρ hg 1 0 rfl,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- Each central slice of `f` is differentiable on the closed disc. -/
private theorem wprep_slice_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {r ρ : ℝ} (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    DifferentiableOn ℂ (fun ζ : ℂ => f ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) := by
  have hpair : DifferentiableOn ℂ (fun ζ : ℂ => ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) :=
    (differentiableOn_const (0 : E)).prodMk differentiableOn_id
  have hmaps : Set.MapsTo (fun ζ : ℂ => ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) (Metric.ball (0 : E × ℂ) r) := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ ρ := by
      have h1 : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      simpa using h1
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt hζn hρr
  exact hfball.differentiableOn.comp hpair hmaps

/-- Coordinate form of the vanishing base moments. -/
private theorem wprep_moment_base_zero_coord
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (m : Fin d) :
    (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) / ζ ^ d) = 0 := by
  have hbase := wprep_moment_base_zero (E := E) hρ hg hfg (f := f) (d := d)
  have hm := congrFun hbase m
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hm
  exact hm

/-- Pointwise polynomial identity for the moment difference. -/
private theorem wprep_moment_pointwise
    (d : ℕ) (α : Fin d → ℂ) (t ζ : ℂ)
    (hζ : ζ ^ d ≠ 0)
    (hP : ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ) ≠ 0)
    (a : ℂ) (m : ℕ) :
    a * ζ ^ m / (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)) - a * ζ ^ m / ζ ^ d
      = (-t) * (a * ζ ^ m * (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) := by
  have hPs : ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)
      = ζ ^ d + t * ∑ j : Fin d, α j * ζ ^ (j : ℕ) := by
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hPs] at hP ⊢
  field_simp
  ring

/-- Value of the linearized map at `t = 0`. -/
private theorem wprep_moment_line_value_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) (m : Fin d) :
    (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ))))
      = ∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) := by
  have hb0 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, (0 : Fin d → ℂ) j * ζ ^ (j : ℕ) ≠ 0 := by
    intro ζ hζ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hint : ∀ j : Fin d, CircleIntegrable
      (fun ζ => α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) 0 ρ := by
    intro j
    have hmj := wprep_moment_integrable g ρ hρ hg d 0 hb0 ((m : ℕ) + (j : ℕ))
    have hmj' : CircleIntegrable
        (fun ζ => g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) 0 ρ := by
      simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] using hmj
    have hc : ContinuousOn (fun _ : ℂ => α j) (Metric.sphere 0 |ρ|) :=
      continuous_const.continuousOn
    have hmj2 := CircleIntegrable.continuousOn_mul hmj' hc
    have heq : Set.EqOn ((fun _ : ℂ => α j) *
        (fun ζ => g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
        (fun ζ => α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Pi.mul_apply]
    exact (circleIntegrable_congr heq).mp hmj2
  have hterm : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ)))
      = ∑ j : Fin d, α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    have hζd : ζ ^ d ≠ 0 := by
      apply pow_ne_zero _ _
      intro hcon
      rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
      linarith
    have hP0 : ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ) = ζ ^ d := by
      simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [hP0, hfg ζ hmem, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    field_simp
  have hEq : Set.EqOn
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ))))
      (fun ζ => ∑ j : Fin d, α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
      (Metric.sphere (0 : ℂ) ρ) := hterm
  rw [circleIntegral.integral_congr hρ.le hEq,
    circleIntegral.integral_fun_sum (fun j _ => hint j)]
  exact Finset.sum_congr rfl fun j _ =>
    circleIntegral.integral_const_mul _ _ _ _

/-- The moment line equals a scalar multiple of the linearized map near `t = 0`. -/
private theorem wprep_moment_line_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α))
      =ᶠ[𝓝 (0 : ℂ)] ((fun t : ℂ => -t) • (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))))) := by
  have hlim : Filter.Tendsto (fun t : ℂ => t • α) (𝓝 (0 : ℂ))
      (𝓝 (0 : Fin d → ℂ)) := by
    have hca : ContinuousAt (fun t : ℂ => t • α) (0 : ℂ) :=
      (continuous_id.smul continuous_const).continuousAt
    have h1 : Filter.Tendsto (fun t : ℂ => t • α) (𝓝 (0 : ℂ))
        (𝓝 ((0 : ℂ) • α)) := hca.tendsto
    rwa [zero_smul] at h1
  have hslice := wprep_slice_differentiableOn (E := E) hρr hfball (f := f)
  filter_upwards [hlim.eventually (wprep_monic_ne_zero_eventually d ρ hρ)]
    with t ht
  funext m
  have hb0 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, (0 : Fin d → ℂ) j * ζ ^ (j : ℕ) ≠ 0 := by
    intro ζ hζ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hA : CircleIntegrable
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))) 0 ρ :=
    wprep_moment_integrable _ ρ hρ hslice d (t • α) ht m
  have hB : CircleIntegrable
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) / ζ ^ d) 0 ρ := by
    have hB' := wprep_moment_integrable (fun ζ => f ((0 : E), ζ)) ρ hρ hslice
      d 0 hb0 m
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] using hB'
  have h0m := wprep_moment_base_zero_coord (E := E) hρ hg hfg (f := f) m
  have hsub := circleIntegral.integral_sub hA hB
  rw [h0m, sub_zero] at hsub
  change (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) /
      (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))
    = (-t) • (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))))
  rw [smul_eq_mul, ← circleIntegral.integral_const_mul, ← hsub]
  apply circleIntegral.integral_congr hρ.le
  intro ζ hζ
  have hζd : ζ ^ d ≠ 0 := by
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  exact wprep_moment_pointwise d α t ζ hζd (ht ζ hζ) _ _

/-- Derivative of the moment map along a line through the base point. -/
private theorem wprep_hasDerivAt_moment_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    HasDerivAt (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α))
      (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) 0 := by
  have hN : AnalyticAt ℂ (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 :=
    wprep_analyticAt_moment_line hρ hρr hfball α
  have hNder := hN.differentiableAt.hasDerivAt
  have hscalar : HasDerivAt (fun t : ℂ => -t) (-1 : ℂ) (0 : ℂ) := by
    have h := (hasDerivAt_id (0 : ℂ)).neg
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rfl
  have hsmul := hscalar.smul hNder
  have hEq := wprep_moment_line_eventuallyEq hρ hρr hfball hg hfg α
  simp only [neg_zero] at hsmul
  have e1 : (0 : ℂ) • deriv (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 = 0 := by
    simp
  rw [e1, zero_add] at hsmul
  have hderiv : ((-1 : ℂ) • ((fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0))
      = (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) := by
    funext m
    change (-1 : ℂ) • (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ)))) = _
    rw [wprep_moment_line_value_zero (E := E) hρ hg hfg (f := f) α m]
    simp
  rw [hderiv] at hsmul
  exact hsmul.congr_of_eventuallyEq hEq

/-- Formula for the Jacobian applied to a vector. -/
private theorem wprep_jacobian_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α)
      = (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) := by
  have hG : AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    wprep_analyticAt_moment hρ hρr hfball
  have hGfd := hG.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℂ => ((0 : E), t • α))
      ((ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α) 0 := by
    have hbase : HasDerivAt (fun y : ℂ => id y • ((0 : E), α))
        ((1 : ℂ) • ((0 : E), α)) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const _
    have hval : ((1 : ℂ) • ((0 : E), (α : Fin d → ℂ)))
        = (ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α := by
      simp
    rw [hval] at hbase
    refine hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have hy : ((0 : E), (0 : Fin d → ℂ)) = ((0 : E), (0 : ℂ) • α) :=
    Prod.ext rfl (by simp)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (hl := hGfd) (hf := hline)
    (hy := hy)
  have hfun : ((fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ∘
      (fun t : ℂ => ((0 : E), t • α)))
      =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α)) :=
    Filter.Eventually.of_forall fun t => rfl
  have hcomp2 := hcomp.congr_of_eventuallyEq hfun
  have hN11 := wprep_hasDerivAt_moment_line hρ hρr hfball hg hfg α
  have heq := hcomp2.unique hN11
  rw [ContinuousLinearMap.comp_apply]
  exact heq

/-- Injectivity of an anti-triangular moment matrix. -/
private theorem wprep_jacobian_injective
    {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hg0 : g (0 : ℂ) ≠ 0)
    (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (hform : ∀ α : Fin d → ℂ, L α = fun m : Fin d => -∑ j : Fin d, α j *
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) :
    Function.Injective L := by
  intro α β hab
  have hsub : L (α - β) = 0 := by
    rw [map_sub, hab, sub_self]
  have hcoord : ∀ m : Fin d, ∑ j : Fin d, (α - β) j *
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) = 0 := by
    intro m
    have hm := congrFun hsub m
    rw [hform (α - β)] at hm
    simpa only [Pi.zero_apply, neg_eq_zero] using hm
  have hc_ge : ∀ k : ℕ, d ≤ k →
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ d) = 0 :=
    fun k hk => wprep_circleIntegral_pow_ratio_eq_zero g ρ hρ hg d k hk
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · funext j
    exact Fin.elim0 j
  · have hc_sub : (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ (d - 1) / ζ ^ d)
        = 2 * Real.pi * Complex.I * g 0 :=
      wprep_circleIntegral_pow_ratio_eq_two_pi_I g ρ hρ hg d (d - 1) (by omega)
    have hc0 : 2 * Real.pi * Complex.I * g (0 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero hg0
    have key : ∀ n : ℕ, ∀ j : Fin d, (j : ℕ) = n → (α - β) j = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hj
        have hmj : ((Fin.rev j : Fin d) : ℕ) = d - ((j : ℕ) + 1) :=
          Fin.val_rev _
        have hmsum : ((Fin.rev j : Fin d) : ℕ) + (j : ℕ) = d - 1 := by
          omega
        have hrow := hcoord (Fin.rev j)
        have h0 : ∀ i ∈ Finset.univ, i ≠ j → (α - β) i *
            (∮ ζ in C((0 : ℂ), ρ),
              g ζ * ζ ^ (((Fin.rev j : Fin d) : ℕ) + (i : ℕ)) / ζ ^ d) = 0 := by
          intro i _ hii
          by_cases hlt : (i : ℕ) < (j : ℕ)
          · have hi0 := ih _ (lt_of_lt_of_le hlt hj.le) i rfl
            rw [hi0, zero_mul]
          · have hji : (j : ℕ) < (i : ℕ) := by
              have hne : (i : ℕ) ≠ (j : ℕ) :=
                fun h => hii (Fin.val_injective h)
              omega
            have hge : d ≤ ((Fin.rev j : Fin d) : ℕ) + (i : ℕ) := by
              omega
            rw [hc_ge _ hge, mul_zero]
        rw [Finset.sum_eq_single j h0 (by simp)] at hrow
        rw [hmsum, hc_sub] at hrow
        exact (mul_eq_zero.mp hrow).resolve_right hc0
    have h0 : α - β = 0 := by
      funext j
      exact key _ j rfl
    exact sub_eq_zero.mp h0

/-- Invertibility of the partial Jacobian in the `b` variable. -/
private theorem wprep_jacobian_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hg0 : g (0 : ℂ) ≠ 0)
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)).IsInvertible := by
  have hform : ∀ α : Fin d → ℂ,
      ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α)
        = (fun m : Fin d => -∑ j : Fin d, α j *
          (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) :=
    fun α => wprep_jacobian_apply hρ hρr hfball hg hfg α
  have hinj : Function.Injective
      ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ))) :=
    wprep_jacobian_injective hρ hg hg0 _ hform
  have hinj' : Function.Injective
      (((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) :
        (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) := hinj
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj').toContinuousLinearEquiv, ?_⟩
  ext x
  simp only [ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_ofInjectiveEndo, ContinuousLinearMap.coe_coe]

/-- The implicit coefficient map. -/
private theorem wprep_implicit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ}
    {d : ℕ} {g : ℂ → ℂ} (hg0 : g (0 : ℂ) ≠ 0)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    (hgball : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    ∃ ψ : E → (Fin d → ℂ), ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧
      ∀ᶠ z in 𝓝 (0 : E),
        (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
          ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
            (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (z, ψ z) = 0 := by
  have := FiniteDimensional.complete ℂ E
  have hG : AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    wprep_analyticAt_moment hρ hρr hfball
  have hGc : ContDiffAt ℂ ω (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    hG.contDiffAt
  have hJ : (fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)).IsInvertible :=
    wprep_jacobian_isInvertible hρ hρr hfball hgball hg0 hfg
  refine ⟨hGc.implicitFunction (by simp) hJ, ?_, ?_, ?_⟩
  · exact hGc.implicitFunction_apply_self (by simp) hJ
  · exact (hGc.contDiffAt_implicitFunction (by simp) hJ).analyticAt
  · have hev := hGc.eventually_apply_implicitFunction (by simp) hJ
    have hbase := wprep_moment_base_zero (E := E) hρ hgball hfg (f := f)
      (d := d)
    filter_upwards [hev] with z hz
    rw [hz]
    exact hbase

/--
Let `E` be finite-dimensional over `ℂ`, `f : E × ℂ → ℂ` analytic at `0` with `f (0, w)=w^d g w`
near `0` for analytic `g`, `g 0 ≠ 0`. Then near `0`, `f p = u p * (p.2^d + ∑ j, a_j p.1 *
p.2^(j:ℕ))` for analytic `a_j : E → ℂ`, `a_j 0=0` and unit `u`, `u 0≠0`. Source: Weierstrass
preparation theorem in several complex variables; see Hörmander; Lean is finite-dimensional E × ℂ
product form, order d slice factorization w^d g w, Weierstrass polynomial with vanishing
coefficients and unit u, local open U, fixed field ℂ specialization.

Proves `Wanted` entry `weierstrass_preparation`.
-/
theorem weierstrass_preparation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ)) (hg0 : g (0 : ℂ) ≠ 0)
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ (a : Fin d → E → ℂ) (u : E × ℂ → ℂ),
      (∀ j, AnalyticAt ℂ (a j) (0 : E)) ∧
      (∀ j, a j (0 : E) = 0) ∧
      AnalyticAt ℂ u (0 : E × ℂ) ∧ u (0 : E × ℂ) ≠ 0 ∧
      ∃ U : Set (E × ℂ), IsOpen U ∧ (0 : E × ℂ) ∈ U ∧
        ∀ p ∈ U, f p = u p * (p.2 ^ d + ∑ j : Fin d, a j p.1 * p.2 ^ (j : ℕ)) := by
  obtain ⟨r, ρ, hρ, hρr, hfball, hgball, hfg, hslice⟩ :=
    wprep_setup hf hg h_order
  obtain ⟨ψ, hψ0, hψan, hψvan⟩ :=
    wprep_implicit hg0 hρ hρr hfball hgball hfg
  have hψcont : ContinuousAt ψ (0 : E) := hψan.continuousAt
  have hlim : Filter.Tendsto ψ (𝓝 (0 : E)) (𝓝 (0 : Fin d → ℂ)) := by
    have h1 : Filter.Tendsto ψ (𝓝 (0 : E)) (𝓝 (ψ (0 : E))) :=
      hψcont.tendsto
    rwa [hψ0] at h1
  have hnonvan : ∀ᶠ z in 𝓝 (0 : E), ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, ψ z j * ζ ^ (j : ℕ) ≠ 0 :=
    hlim.eventually (wprep_monic_ne_zero_eventually d ρ hρ)
  have hr0 : 0 < r := lt_trans hρ hρr
  have hball : ∀ᶠ z in 𝓝 (0 : E), ‖z‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr0] with z hz
    simpa using hz
  have hcomb := hψvan.and (hnonvan.and hball)
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ0, hδ⟩ := hcomb
  have hQ : AnalyticAt ℂ (fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2)))
      ((0, 0), 0) :=
    wprep_analyticAt_quotient hρ hρr hfball
  have hψfst : AnalyticAt ℂ (ψ ∘ fun p : E × ℂ => p.1) (0 : E × ℂ) :=
    AnalyticAt.comp (g := ψ) (f := fun p : E × ℂ => p.1) (x := (0 : E × ℂ))
      hψan analyticAt_fst
  have hΦraw := (analyticAt_fst.prod hψfst).prod analyticAt_snd
  have hΦ : AnalyticAt ℂ (fun p : E × ℂ => ((p.1, ψ p.1), p.2))
      (0 : E × ℂ) := by
    refine hΦraw.congr (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hΦ0 : ((fun p : E × ℂ => ((p.1, ψ p.1), p.2)) (0 : E × ℂ))
      = ((0, 0), 0) := by
    simp [hψ0]
  have hQu : AnalyticAt ℂ ((fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2))) ∘
      (fun p : E × ℂ => ((p.1, ψ p.1), p.2))) (0 : E × ℂ) :=
    hQ.comp_of_eq hΦ hΦ0
  have hu_an : AnalyticAt ℂ (fun p : E × ℂ =>
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
          ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))))
      (0 : E × ℂ) := by
    have hconst : AnalyticAt ℂ (fun _ : E × ℂ => (2 * Real.pi * Complex.I)⁻¹)
        (0 : E × ℂ) := analyticAt_const
    have hmul := hconst.mul hQu
    refine hmul.congr (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hu0val : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) /
        ((ζ ^ d + ∑ j : Fin d, ψ (0 : E) j * ζ ^ (j : ℕ)) * (ζ - (0 : ℂ))))
      = g (0 : ℂ) := by
    have hbase := wprep_quotient_base (E := E) hρ hgball hfg (f := f) (d := d)
    rw [hψ0]
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Prod.snd_zero] using hbase
  refine ⟨fun j z => ψ z j,
    fun p => (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))),
    fun j => analyticAt_pi_iff.mp hψan j,
    fun j => by simp [hψ0],
    hu_an, ?_, Metric.ball (0 : E) δ ×ˢ Metric.ball (0 : ℂ) ρ, ?_, ?_, ?_⟩
  · -- `u 0 = g 0 ≠ 0`
    have hu0 : (fun p : E × ℂ => (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
          ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))))
        (0 : E × ℂ) ≠ 0 := by
      have e := hu0val
      simp only [Prod.fst_zero, Prod.snd_zero] at e ⊢
      rw [e]
      exact hg0
    exact hu0
  · exact IsOpen.prod Metric.isOpen_ball Metric.isOpen_ball
  · exact ⟨Metric.mem_ball_self hδ0, Metric.mem_ball_self hρ⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : ‖p.1‖ < δ := by
      rwa [Metric.mem_ball, dist_zero_right] at hp1
    have hzδ : p.1 ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact h1
    obtain ⟨hi, hii, hiii⟩ := hδ hzδ
    have hmom : ∀ i : ℕ, i < d →
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) * ζ ^ i /
          (ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ))) = 0 := by
      intro i hii2
      have hm := congrFun hi ⟨i, hii2⟩
      simpa using hm
    have hfac := wprep_eq_mul_circleIntegral_of_moments_eq_zero
      (fun ζ => f (p.1, ζ)) ρ hρ (hslice p.1 hiii) d (ψ p.1) hii hmom p.2 hp2
    have hp12 : p = (p.1, p.2) := Prod.mk.eta.symm
    rw [hp12, mul_comm]
    exact hfac

end MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

end

/-!
# Two local holomorphic equations cannot cut out a nonempty compact set in affine three-space

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses the Weierstrass preparation theorem from the Apache-2.0 atlas-lean
adaptation in mo-232728 lines 12 to 1796, included with source in the
combined proof. The argument here uses successive coordinate maxima.

At a point of the compact set, two analytic germs vanish and all nearby
common zeros are assumed to be in the set. Maximize the real part of the
first coordinate, fix the entire first coordinate and repeat twice. On the
last coordinate line one equation must be nonzero as a germ. Arrange this
for both equations by addition, prepare each, and take their resultant.
Every root of either prepared polynomial is small for small parameters.
Thus vanishing of this resultant lifts to an actual common zero.
Prepare the resultant in the second coordinate and apply algebraic
closedness. This produces zeros beyond the first maximum.
-/

namespace ProjectiveElimination
open Set Filter Topology Polynomial
open OMA.S_mo_179573
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma sum_analytic {ι : Type} [Fintype ι] (f : ι → E → ℂ)
    (h : ∀ i, AnalyticAt ℂ (f i) 0) : AnalyticAt ℂ (fun x => ∑ i, f i x) 0 := by
  simpa only [← Finset.sum_apply] using
    (Finset.analyticAt_sum (f := f) Finset.univ (fun i _ => h i))

lemma prod_analytic {ι : Type} [Fintype ι] (f : ι → E → ℂ)
    (h : ∀ i, AnalyticAt ℂ (f i) 0) : AnalyticAt ℂ (fun x => ∏ i, f i x) 0 := by
  simpa only [← Finset.prod_apply] using
    (Finset.analyticAt_prod (f := f) Finset.univ (fun i _ => h i))

lemma det_analytic {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) :
    AnalyticAt ℂ (fun x => (M x).det) 0 := by
  simp only [Matrix.det_apply']
  apply sum_analytic
  intro σ
  apply AnalyticAt.mul analyticAt_const
  apply prod_analytic
  exact fun i => h _ _

lemma resultant_analytic (P Q : E → ℂ[X])
    (hP : ∀ k, AnalyticAt ℂ (fun x => (P x).coeff k) 0)
    (hQ : ∀ k, AnalyticAt ℂ (fun x => (Q x).coeff k) 0) (m n : ℕ) :
    AnalyticAt ℂ (fun x => resultant (P x) (Q x) m n) 0 := by
  apply det_analytic (fun x => sylvester (P x) (Q x) m n)
  intro i j
  induction j using Fin.addCases <;>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
    split <;> first | apply hP | apply hQ | exact analyticAt_const

lemma common (P Q : ℂ[X]) (hP : P.Monic) (m n : ℕ)
    (hm : P.natDegree = m) (hn : Q.natDegree = n) :
    resultant P Q m n = 0 ↔ ∃ z, P.eval z = 0 ∧ Q.eval z = 0 := by
  rw [← hm,resultant_eq_prod_eval _ _ _ hn.le (IsAlgClosed.splits P),
    hP.leadingCoeff,one_pow,one_mul,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [Polynomial.mem_roots hP.ne_zero,IsRoot.def]

lemma root_bound (m : ℕ) (a : Fin m → ℂ) (z : ℂ)
    (hz : z^m + ∑ i : Fin m, a i * z^i.val = 0)
    (r : ℝ) (hr : 0 < r) (ha : ∑ i : Fin m, ‖a i‖ / r^(m-i.val) < 1) :
    ‖z‖ < r := by
  by_contra! hn
  have hpos := hr.trans_le hn
  have h₁ : ‖z‖^m ≤ ∑ i : Fin m, ‖a i‖ * ‖z‖^i.val := by
    rw [← norm_pow,eq_neg_of_add_eq_zero_left hz,norm_neg]
    simpa only [norm_mul,norm_pow] using norm_sum_le Finset.univ
      (fun i : Fin m => a i * z^i.val)
  apply (not_lt_of_ge h₁)
  calc
    _ ≤ (∑ i : Fin m, ‖a i‖ / r^(m-i.val)) * ‖z‖^m := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = (‖a i‖ / ‖z‖^(m-i.val)) * ‖z‖^m := by
          have h : ‖z‖^m = ‖z‖^(m-i.val) * ‖z‖^i.val := by
            rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
          rw [h,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (pow_le_pow_left₀ hr.le hn _)) (by positivity)
    _ < _ := (mul_lt_mul_of_pos_right ha (pow_pos hpos m)).trans_eq (one_mul _)

lemma small_roots {m : ℕ} (a : Fin m → E → ℂ)
    (hc : ∀ i, AnalyticAt ℂ (a i) 0) (hz : ∀ i, a i 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ z : ℂ, z^m + ∑ i : Fin m, a i x * z^i.val = 0 → ‖z‖ < r := by
  let g := fun x => ∑ i : Fin m, ‖a i x‖ / r^(m-i.val)
  have hg : ContinuousAt g 0 := by
    unfold g
    have hh (i : Fin m) := (hc i).continuousAt
    fun_prop (disch := positivity)
  have h0 : g 0 < 1 := by simp [g,hz]
  filter_upwards [hg.eventually (gt_mem_nhds h0)] with x hx
  exact fun z he => root_bound _ (fun i => a i x) z he r hr hx

lemma packaged {m : ℕ} (a : Fin m → E → ℂ)
    (hc : ∀ i, AnalyticAt ℂ (a i) 0) :
    ∃ P : E → ℂ[X], (∀ x z, (P x).eval z = z^m + ∑ i : Fin m, a i x * z^i.val) ∧
      (∀ x, (P x).Monic) ∧ (∀ x, (P x).natDegree = m) ∧
      ∀ k, AnalyticAt ℂ (fun x => (P x).coeff k) 0 := by
  let P := fun x => X^m + ∑ i : Fin m, C (a i x) * X^i.val
  refine ⟨P,?_,fun x => monic_X_pow_add (degree_sum_fin_lt (fun i => a i x)),?_,?_⟩
  · intro x z
    simp [P,eval_finsetSum]
  · intro x
    apply natDegree_eq_of_degree_eq_some
    have hl : (∑ i : Fin m, C (a i x) * X^i.val).degree < (X^m : ℂ[X]).degree := by
      simpa using degree_sum_fin_lt (fun i => a i x)
    unfold P
    rw [degree_add_eq_left_of_degree_lt hl]
    simp
  intro k
  simp only [P,coeff_add,finsetSum_coeff,coeff_C_mul_X_pow]
  apply AnalyticAt.add analyticAt_const
  apply sum_analytic
  intro i
  split <;> first | exact hc i | exact analyticAt_const

lemma near_roots {m : ℕ} (a : Fin m → E → ℂ)
    (hc : ∀ i, AnalyticAt ℂ (a i) 0) (hz : ∀ i, a i 0 = 0)
    {s : Set (E × ℂ)} (hs : s ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ z : ℂ, z^m + ∑ i : Fin m, a i x * z^i.val = 0 → (x,z) ∈ s := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [small_roots a hc hz hr,Metric.ball_mem_nhds (0 : E) hr] with x hx hy
  intro z h
  apply he
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  exact ⟨by simpa using hy,hx z h⟩

open MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

lemma regular [FiniteDimensional ℂ E] (f : E × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = 0)
    (h : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0) {s : Set (E × ℂ)} (hs : s ∈ 𝓝 0) :
    ∃ (m : ℕ) (P : E → ℂ[X]), 0 < m ∧ (∀ x, (P x).Monic) ∧
      (∀ x, (P x).natDegree = m) ∧ (∀ k, AnalyticAt ℂ (fun x => (P x).coeff k) 0) ∧
      (P 0).eval 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : E), ∀ z : ℂ, (P x).eval z = 0 → (x,z) ∈ s ∧ f (x,z) = 0 := by
  have hl : AnalyticAt ℂ (fun z : ℂ => f (0,z)) 0 := by
    have hh : AnalyticAt ℂ (fun z : ℂ => ((0 : E),z)) 0 := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (f := fun z : ℂ => ((0 : E),z)) (x := 0) hf hh
  obtain ⟨m,g,hg,hg₀,he⟩ := hl.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have hp : 0 < m := by
    by_contra! hn
    have he' := he.self_of_nhds
    rw [Nat.eq_zero_of_le_zero hn,pow_zero,one_smul] at he'
    exact hg₀ (he'.symm.trans hf₀)
  obtain ⟨a,u,ha,hz,_,_,V,hV,hv,hu⟩ := weierstrass_preparation hf hg hg₀
    (d := m) (by simpa only [sub_zero,smul_eq_mul] using he)
  obtain ⟨P,e,hP,hN,hc⟩ := packaged a ha
  refine ⟨m,P,hp,hP,hN,hc,?_,?_⟩
  · simp [e,hz,zero_pow hp.ne']
  filter_upwards [near_roots a ha hz (inter_mem hs (hV.mem_nhds hv))] with x hx
  intro z h
  rw [e] at h
  obtain ⟨hs',hv'⟩ := hx z h
  exact ⟨hs',by rw [hu _ hv'];simp only [h,mul_zero]⟩

lemma project_pair [FiniteDimensional ℂ E] (f g : E × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hf' : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0)
    (hg' : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g (0,z) = 0)
    {p : E → Prop} (h : ∀ᶠ y in 𝓝 0, f y = 0 → g y = 0 → p y.1) :
    ∃ R : E → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧ ∀ᶠ x in 𝓝 0, R x = 0 → p x := by
  obtain ⟨m,P,_,hP,dP,cP,eP,tP⟩ := regular f hf hf₀ hf' h
  obtain ⟨n,Q,_,_,dQ,cQ,eQ,tQ⟩ := regular g hg hg₀ hg' (univ_mem (α := E × ℂ))
  refine ⟨_,resultant_analytic P Q cP cQ m n,
    (common _ _ (hP 0) _ _ (dP 0) (dQ 0)).mpr ⟨0,eP,eQ⟩,?_⟩
  filter_upwards [tP,tQ] with x hx hy
  intro hr
  obtain ⟨z,hz,hz'⟩ := (common _ _ (hP x) _ _ (dP x) (dQ x)).mp hr
  obtain ⟨h₁,h₂⟩ := hx z hz
  exact h₁ h₂ (hy z hz').2

lemma project [FiniteDimensional ℂ E] (f g : E × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hr : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0 ∧ g (0,z) = 0)
    {p : E → Prop} (h : ∀ᶠ y in 𝓝 0, f y = 0 → g y = 0 → p y.1) :
    ∃ R : E → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧ ∀ᶠ x in 𝓝 0, R x = 0 → p x := by
  by_cases h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0
  · have h₂ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g (0,z) = 0 := fun he => hr (h₁.and he)
    refine project_pair (f + g) g (hf.add hg) hg (by simp [hf₀,hg₀]) hg₀ ?_ h₂ ?_
    · intro he
      apply h₂
      filter_upwards [he,h₁] with z hz hz'
      simpa only [Pi.add_apply,hz',zero_add] using hz
    filter_upwards [h] with y hy
    intro hs hg'
    exact hy (by simpa only [Pi.add_apply,hg',add_zero] using hs) hg'
  by_cases h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), g (0,z) = 0
  · refine project_pair f (f + g) hf (hf.add hg) hf₀ (by simp [hf₀,hg₀]) h₁ ?_ ?_
    · intro he
      apply h₁
      filter_upwards [he,h₂] with z hz hz'
      simpa only [Pi.add_apply,hz',add_zero] using hz
    filter_upwards [h] with y hy
    intro hf' hs
    exact hy hf' (by simpa only [Pi.add_apply,hf',zero_add] using hs)
  exact project_pair f g hf hg hf₀ hg₀ h₁ h₂ h

lemma project_one [FiniteDimensional ℂ E] (f : E × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = 0)
    (hr : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0)
    {p : E → Prop} (h : ∀ᶠ y in 𝓝 0, f y = 0 → p y.1) : ∀ᶠ x in 𝓝 0, p x := by
  obtain ⟨m,P,hm,_,dP,_,_,tP⟩ := regular f hf hf₀ hr h
  filter_upwards [tP] with x hx
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (P x) (by
    intro he
    have hh : (P x).natDegree = 0 := natDegree_eq_of_degree_eq_some (by simpa using he)
    exact hm.ne' ((dP x).symm.trans hh))
  obtain ⟨h₁,h₂⟩ := hx z hz
  exact h₁ h₂

lemma beyond : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), z.re ≤ 0 := by
  intro h
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  have ht := hh (show ((r/2 : ℝ) : ℂ) ∈ Metric.ball 0 r by
    simp only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  exact (half_pos hr).not_ge (show r/2 ≤ 0 from ht)

theorem boundary (f g : (ℂ × ℂ) × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (h : ∀ᶠ y in 𝓝 0, f y = 0 → g y = 0 →
      y.1.1.re ≤ 0 ∧ (y.1.1 = 0 → y.1.2.re ≤ 0) ∧ (y.1 = 0 → y.2.re ≤ 0)) : False := by
  have hc : Tendsto (fun z : ℂ => ((0 : ℂ × ℂ),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hr : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0 ∧ g (0,z) = 0 := by
    intro he
    apply beyond
    filter_upwards [hc.eventually h,he] with z hz hz'
    exact (hz hz'.1 hz'.2).2.2 rfl
  obtain ⟨R,hR,h₀,he⟩ := project f g hf hg hf₀ hg₀ hr
    (p := fun w => w.1.re ≤ 0 ∧ (w.1 = 0 → w.2.re ≤ 0))
    (h.mono fun _ v a b => ⟨(v a b).1,(v a b).2.1⟩)
  have hc' : Tendsto (fun z : ℂ => ((0 : ℂ),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hr' : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), R (0,z) = 0 := by
    intro hh
    apply beyond
    filter_upwards [hc'.eventually he,hh] with z hz hz'
    exact (hz hz').2 rfl
  exact beyond (project_one R hR h₀ hr' (p := fun z => z.re ≤ 0)
    (he.mono fun _ v a => (v a).1))

lemma maximize {Z : Set (Space 3)} (hc : IsCompact Z) (hne : Z.Nonempty) :
    ∃ x ∈ Z, ∀ y ∈ Z, (y 0).re ≤ (x 0).re ∧
      (y 0 = x 0 → (y 1).re ≤ (x 1).re) ∧
      (y 0 = x 0 → y 1 = x 1 → (y 2).re ≤ (x 2).re) := by
  have h (i : Fin 3) : Continuous (fun z : Space 3 => (z i).re) :=
    Complex.continuous_re.comp (continuous_apply i)
  obtain ⟨a,ha,h₀⟩ := hc.exists_isMaxOn hne (h 0).continuousOn
  let s := Z ∩ {z | z 0 = a 0}
  have hs : IsCompact s := hc.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  obtain ⟨b,hb,h₁⟩ := hs.exists_isMaxOn ⟨a,ha,rfl⟩ (h 1).continuousOn
  let t := s ∩ {z | z 1 = b 1}
  have ht : IsCompact t := hs.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  obtain ⟨x,hx,h₂⟩ := ht.exists_isMaxOn ⟨b,hb,rfl⟩ (h 2).continuousOn
  have ex : x 0 = a 0 := hx.1.2
  have ey : x 1 = b 1 := hx.2
  refine ⟨x,hx.1.1,fun y hy => ⟨?_,fun e => ?_,fun e e' => ?_⟩⟩
  · rw [ex]
    exact h₀ hy
  · rw [ey]
    exact h₁ (show y ∈ s from ⟨hy,e.trans ex⟩)
  exact h₂ (show y ∈ t from ⟨⟨hy,e.trans ex⟩,e'.trans ey⟩)

theorem affine_empty {Z : Set (Space 3)} (hc : IsCompact Z)
    (hl : ∀ x ∈ Z, ∃ f g : Space 3 → ℂ, AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x ∧
      f x = 0 ∧ g x = 0 ∧ ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y ∈ Z) :
    Z = ∅ := by
  by_contra h
  obtain ⟨x,hx,hm⟩ := maximize hc (nonempty_iff_ne_empty.mpr h)
  obtain ⟨f,g,hf,hg,ef,eg,he⟩ := hl x hx
  let l : (ℂ × ℂ) × ℂ → Space 3 := fun z => x + ![z.1.1,z.1.2,z.2]
  have el : l 0 = x := by ext i;fin_cases i <;> simp [l,Matrix.vecHead,Matrix.vecTail]
  have ha : AnalyticAt ℂ l 0 := by
    apply AnalyticAt.add analyticAt_const
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_fst.comp analyticAt_fst
    · exact analyticAt_snd.comp analyticAt_fst
    · exact analyticAt_snd
  have ht : Tendsto l (𝓝 0) (𝓝 x) := el ▸ ha.continuousAt.tendsto
  apply boundary (f ∘ l) (g ∘ l) ((show AnalyticAt ℂ f (l 0) by rwa [el]).comp ha)
    ((show AnalyticAt ℂ g (l 0) by rwa [el]).comp ha)
    (by simpa only [Function.comp_apply,el]) (by simpa only [Function.comp_apply,el])
  filter_upwards [ht.eventually he] with y hy
  intro h₁ h₂
  obtain ⟨h₃,h₄,h₅⟩ := hm (l y) (hy h₁ h₂)
  refine ⟨?_,fun he => ?_,fun he => ?_⟩
  · simpa [l,Matrix.vecHead,Matrix.vecTail] using h₃
  · simpa [l,Matrix.vecHead,Matrix.vecTail] using h₄ (by simp [l,he,Matrix.vecHead,Matrix.vecTail])
  simpa [l,Matrix.vecHead,Matrix.vecTail] using h₅ (by simp [l,he,Matrix.vecHead,Matrix.vecTail]) (by simp [l,he,Matrix.vecHead,Matrix.vecTail])

end ProjectiveElimination

/-!
# One plane suffices for a section of the rank two bundle

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveDirection and WikiProjectiveElimination.

If a holomorphic section has no zero on one coordinate plane, its zeros
form a compact subset in an affine three-space. The two local analytic
equations rule this out by elimination. A nowhere-zero section supplies
the lifted projective direction, hence the requested deformation.
-/

namespace ProjectivePlane
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveElimination ProjectiveDirection Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma coordinate {n : ℕ} (i : Fin n) (z : Space n) :
    AnalyticAt ℂ (fun w : Space n => w i) z :=
  (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).analyticAt z

lemma insert_analytic {n : ℕ} (i : Fin (n+1)) (z : Space n) :
    AnalyticAt ℂ (fun w : Space n =>
      (i.insertNth (α := fun _ => ℂ) 1 w : Space (n+1))) z := by
  rw [analyticAt_pi_iff]
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same];exact analyticAt_const
  | p j => simp only [Fin.insertNth_apply_succAbove];exact coordinate j _

lemma ratios_analytic {n : ℕ} (v : Space (n+1)) (i : Fin (n+1)) (hi : v i ≠ 0) :
    AnalyticAt ℂ (fun w : Space (n+1) => ratios w i) v := by
  unfold ratios
  rw [analyticAt_pi_iff]
  intro j
  exact (coordinate (i.succAbove j) v).div (coordinate i v) hi

lemma analytic_change {n : ℕ} {v : X → Space (n+1)}
    {i j : Fin (n+1)} {e f : OpenPartialHomeomorph X (Space n)}
    (he : ∀ x ∈ e.source, v x i ≠ 0 ∧ e x = ratios (v x) i)
    (hf : ∀ x ∈ f.source, v x j ≠ 0 ∧ f x = ratios (v x) j)
    (x : X) (h : x ∈ e.source) (h' : x ∈ f.source) :
    AnalyticAt ℂ (fun z => f (e.symm z)) (e x) := by
  let u := fun z : Space n => i.insertNth (α := fun _ => ℂ) 1 z
  have eu (a) (ha : a ∈ e.source) : u (e a) = (v a i)⁻¹ • v a := by
    rw [(he a ha).2]
    exact normalize _ _ (he a ha).1
  have hn : u (e x) j ≠ 0 := by
    rw [eu _ h, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (he _ h).1) (hf _ h').1
  have hd := (ratios_analytic _ j hn).comp (insert_analytic i (e x))
  apply hd.congr
  symm
  have ht := e.map_source h
  have hc := e.continuousAt_symm ht
  filter_upwards [e.open_target.mem_nhds ht, hc.preimage_mem_nhds
    (f.open_source.mem_nhds (show e.symm (e x) ∈ f.source by rwa [e.left_inv h]))] with z hz hz'
  change f (e.symm z) = ratios (u z) j
  rw [(hf _ hz').2,show u z = _ from
    (congrArg u (e.right_inv hz).symm).trans (eu _ (e.map_target hz))]
  exact (scale_ratios _ j (inv_ne_zero (he _ (e.map_target hz)).1)).symm

theorem meets_plane (hu : Projective u)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (Z : Set B) (hc : IsCompact Z)
    (hl : ∀ x ∈ Z, ∃ (i : B) (f g : B → ℂ), x ∈ (U i).source ∧
      AnalyticAt ℂ (fun z => f ((U i).symm z)) (U i x) ∧
      AnalyticAt ℂ (fun z => g ((U i).symm z)) (U i x) ∧
      f x = 0 ∧ g x = 0 ∧ ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y ∈ Z)
    (k : Fin 4) (hk : ∀ x ∈ Z, u x k ≠ 0) : Z = ∅ := by
  obtain ⟨e,hs,_,he⟩ := hu.2 k
  have hh : Z ⊆ e.source := by rw [hs];exact fun x hx => hk x hx
  have hm : IsCompact (e '' Z) := hc.image_of_continuousOn (e.continuousOn.mono hh)
  suffices h : e '' Z = ∅ from Set.image_eq_empty.mp h
  apply affine_empty hm
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,f,g,h₁,hf,hg,ef,eg,hl'⟩ := hl x hx
  obtain ⟨j,hj⟩ := hU i
  have h' := hh hx
  have ha := analytic_change (v := u) (i := k) (e := e)
    (fun y hy => ⟨by rwa [hs] at hy,he y hy⟩) hj x h' h₁
  have ht := e.map_source h'
  have hc' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv h'] using (e.continuousAt_symm ht).tendsto
  have han (r : B → ℂ) (hr : AnalyticAt ℂ (fun z => r ((U i).symm z)) (U i x)) :
      AnalyticAt ℂ (fun z => r (e.symm z)) (e x) := by
    rw [← e.left_inv h'] at hr
    apply (hr.comp (f := fun z => U i (e.symm z)) (x := e x) ha).congr
    filter_upwards [hc'.eventually ((U i).open_source.mem_nhds h₁)] with z hz
    simp only [Function.comp_apply,(U i).left_inv hz]
  refine ⟨_,_,han f hf,han g hg,by rwa [e.left_inv h'],by rwa [e.left_inv h'],?_⟩
  filter_upwards [hc'.eventually hl',e.open_target.mem_nhds ht] with z hz hz'
  exact fun a b => ⟨_,hz a b,e.right_inv hz'⟩

theorem plane_test [CompactSpace B] (hu : Projective u)
    (ht : BundleFrames U T)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a,
      AnalyticAt ℂ (fun z => let y := (U i).symm z
        (T i y).mulVec (s y) a) (U i x))
    (k : Fin 4) (hk : ∀ x, u x k = 0 → s x ≠ 0) :
    ∀ x, s x ≠ 0 := by
  let Z := {x | s x = 0}
  have hc : IsCompact Z := (isClosed_eq hs continuous_const).isCompact
  have h' : ∀ x ∈ Z, u x k ≠ 0 := fun x hx he => hk x he hx
  suffices h : Z = ∅ by
    exact fun x hx => (show x ∈ (∅ : Set B) from h ▸ (show x ∈ Z from hx)).elim
  refine meets_plane hu hU Z hc ?_ k h'
  intro x hx
  have he : s x = 0 := hx
  have h := (ht.1 x).1
  refine ⟨x,fun y => (T x y).mulVec (s y) 0,fun y => (T x y).mulVec (s y) 1,h,
    hd x x h 0,hd x x h 1,by simp [he],by simp [he],?_⟩
  filter_upwards [(U x).open_source.mem_nhds h] with y hy
  intro h₀ h₁
  have hm := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ((ht.1 x).2.2 y hy))
  apply Matrix.mulVec_injective_of_isUnit hm
  rw [Matrix.mulVec_zero]
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem by_plane [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a,
      AnalyticAt ℂ (fun z => let y := (U i).symm z
        (T i y).mulVec (s y) a) (U i x))
    (k : Fin 4) (hk : ∀ x, u x k = 0 → s x ≠ 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  refine direction hv ht hA s hs (plane_test hu ht hA.2.1 s hs hd k hk) ?_
  intro i x hx a b hb
  have he : (T i ((U i).symm (U i x))).mulVec (s ((U i).symm (U i x))) b ≠ 0 := by
    rwa [(U i).left_inv hx]
  exact ((hd i x hx a).div (hd i x hx b) he).differentiableAt

end ProjectivePlane

/-!
# Compact zero sets of two analytic equations in the complex plane of dimension two

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveElimination and the Weierstrass preparation theorem.

Maximize the real parts of successive coordinates on the set of accumulation
points, fixing the first coordinate before maximizing the second. Neither
the projection of the set nor the second coordinate of its corresponding
fiber can contain a neighborhood of the selected value. Preparing both
equations and taking their resultant then isolates this accumulation point,
a contradiction. This proves finiteness, even without assuming that the
zero set has dimension zero.
-/

namespace ProjectiveFinite
open Set Filter Topology Polynomial
open OMA.S_mo_179573 ProjectiveElimination

lemma no_open_image {Z : Set (Space 2)} (hc : IsCompact Z) (p : Space 2 → ℂ)
    (hp : Continuous p) (x : Space 2) (hm : ∀ y ∈ derivedSet Z, (p y).re ≤ (p x).re) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ∃ y ∈ Z, p y = p x + z := by
  intro h
  let q := fun y => p y - p x
  have h₁ : q '' Z ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [h] with z hz
    obtain ⟨y,hy,he⟩ := hz
    exact ⟨y,hy,by simp [q,he]⟩
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h₁
  let w : ℂ := (r/2 : ℝ)
  have hw : w ∈ Metric.ball (0 : ℂ) r := by
    simpa only [w,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hr)] using half_lt_self hr
  let s := Z ∩ {y | r/4 ≤ (q y).re}
  have hs : IsCompact s := hc.inter_right
    (isClosed_le continuous_const (Complex.continuous_re.comp (hp.sub continuous_const)))
  have h₂ : q '' s ∈ 𝓝 w := by
    have hlt : r/4 < w.re := by simp only [w,Complex.ofReal_re];linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hw,
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hlt)] with z hz hz'
    obtain ⟨y,hy,ey⟩ := he hz
    exact ⟨y,⟨hy,by change r/4 ≤ (q y).re;rw [ey];exact le_of_lt hz'⟩,ey⟩
  have h₃ : s.Infinite := fun hf => infinite_of_mem_nhds w h₂ (hf.image q)
  obtain ⟨y,hy,ha⟩ := h₃.exists_accPt_of_subset_isCompact hs (Set.Subset.refl _)
  have hd : y ∈ derivedSet Z := mem_derivedSet.mpr (ha.mono (principal_mono.mpr inter_subset_left))
  have hh : r/4 ≤ (p y).re - (p x).re := hy.2
  linarith [hm y hd]

open MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

lemma zero_polynomial (f : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (h : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0)
    {s : Set (ℂ × ℂ)} (hs : s ∈ 𝓝 0) :
    ∃ (m : ℕ) (P : ℂ → ℂ[X]), (∀ x, (P x).Monic) ∧
      (∀ x, (P x).natDegree = m) ∧ (∀ k, AnalyticAt ℂ (fun x => (P x).coeff k) 0) ∧
      (∀ᶠ y in 𝓝 (0 : ℂ × ℂ), f y = 0 → (P y.1).eval y.2 = 0) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), ∀ z : ℂ, (P x).eval z = 0 → (x,z) ∈ s ∧ f (x,z) = 0 := by
  have hl : AnalyticAt ℂ (fun z : ℂ => f (0,z)) 0 := by
    have hh : AnalyticAt ℂ (fun z : ℂ => ((0 : ℂ),z)) 0 := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (f := fun z : ℂ => ((0 : ℂ),z)) (x := 0) hf hh
  obtain ⟨m,g,hg,hg₀,he⟩ := hl.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  obtain ⟨a,u,ha,hz,hua,hu₀,V,hV,hv,hu⟩ := weierstrass_preparation hf hg hg₀
    (d := m) (by simpa only [sub_zero,smul_eq_mul] using he)
  obtain ⟨P,e,hP,hN,hc⟩ := packaged a ha
  refine ⟨m,P,hP,hN,hc,?_,?_⟩
  · filter_upwards [hV.mem_nhds hv,hua.continuousAt.eventually_ne hu₀] with y hy hn
    rw [hu y hy,e]
    exact fun hh => (mul_eq_zero.mp hh).resolve_left hn
  filter_upwards [near_roots a ha hz (inter_mem hs (hV.mem_nhds hv))] with x hx
  intro z h
  rw [e] at h
  obtain ⟨hs',hv'⟩ := hx z h
  exact ⟨hs',by rw [hu _ hv'];simp only [h,mul_zero]⟩

lemma cut (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 → z = 0 := by
  filter_upwards [eventually_nhdsWithin_iff.mp
    (hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left h)] with z hz
  exact fun h' => Classical.byContradiction fun hn => hz hn h'

lemma isolate_regular (f g : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf' : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0)
    (hg' : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g (0,z) = 0)
    (p : ℂ → Prop) (hp : ¬ ∀ᶠ z in 𝓝 0, p z)
    (h : ∀ᶠ y in 𝓝 0, f y = 0 → g y = 0 → p y.1) :
    ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), f y = 0 → g y = 0 → y = 0 := by
  obtain ⟨m,P,hP,dP,cP,eP,tP⟩ := zero_polynomial f hf hf' h
  obtain ⟨n,Q,_,dQ,cQ,eQ,tQ⟩ := zero_polynomial g hg hg' (univ_mem (α := ℂ × ℂ))
  let R := fun z => resultant (P z) (Q z) m n
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), R z = 0 := by
    intro he
    apply hp
    filter_upwards [tP,tQ,he] with z hz hz' hr
    obtain ⟨w,hw,hw'⟩ := (common _ _ (hP z) _ _ (dP z) (dQ z)).mp hr
    exact (hz w hw).1 (hz w hw).2 (hz' w hw').2
  have hr := cut R (resultant_analytic P Q cP cQ m n) hn
  have ht : AnalyticAt ℂ (fun z : ℂ => f (0,z)) 0 :=
    AnalyticAt.comp (f := fun z : ℂ => ((0 : ℂ),z)) (x := 0) hf
      (analyticAt_const.prod analyticAt_id)
  have hl := cut _ ht hf'
  have h₁ : Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have h₂ : Tendsto Prod.snd (𝓝 (0 : ℂ × ℂ)) (𝓝 0) := continuous_snd.continuousAt.tendsto
  filter_upwards [eP,eQ,h₁.eventually hr,h₂.eventually hl] with y he he' hy hy'
  intro hf₀ hg₀
  have heq := hy ((common _ _ (hP y.1) _ _ (dP y.1) (dQ y.1)).mpr
    ⟨y.2,he hf₀,he' hg₀⟩)
  have ee : ((0 : ℂ),y.2) = y := Prod.ext heq.symm rfl
  exact Prod.ext heq (hy' (by rwa [ee]))

lemma isolate (f g : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hr : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0 ∧ g (0,z) = 0)
    (p : ℂ → Prop) (hp : ¬ ∀ᶠ z in 𝓝 0, p z)
    (h : ∀ᶠ y in 𝓝 0, f y = 0 → g y = 0 → p y.1) :
    ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), f y = 0 → g y = 0 → y = 0 := by
  have aux (a b : ℂ × ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
      (h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), a (0,z) = 0)
      (h₂ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b (0,z) = 0)
      (h' : ∀ᶠ y in 𝓝 0, a y = 0 → b y = 0 → p y.1) :
      ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), a y = 0 → b y = 0 → y = 0 := by
    have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), (a+b) (0,z) = 0 := by
      intro he
      apply h₂
      filter_upwards [he,h₁] with z hz hz'
      simpa only [Pi.add_apply,hz',zero_add] using hz
    have ht : ∀ᶠ y in 𝓝 0, (a+b) y = 0 → b y = 0 → p y.1 := by
      filter_upwards [h'] with y hy
      intro hs hb'
      exact hy (by simpa only [Pi.add_apply,hb',add_zero] using hs) hb'
    filter_upwards [isolate_regular _ _ (ha.add hb) hb hn h₂ p hp ht] with y hy
    exact fun he he' => hy (by simp [he,he']) he'
  by_cases h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), f (0,z) = 0
  · exact aux f g hf hg h₁ (fun he => hr (h₁.and he)) h
  by_cases h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), g (0,z) = 0
  · exact (aux g f hg hf h₂ h₁ (h.mono fun _ v a b => v b a)).mono fun _ v a b => v b a
  exact isolate_regular f g hf hg h₁ h₂ p hp h

lemma member {Z : Set (Space 2)} (hc : IsCompact Z) (hne : Z.Infinite) :
    ∃ x ∈ Z, x ∈ derivedSet Z ∧
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), ∃ y ∈ Z, y 0 = x 0 + z) ∧
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), ∃ y ∈ Z ∩ {y | y 0 = x 0}, y 1 = x 1 + z) := by
  obtain ⟨a,_,ha⟩ := hne.exists_accPt_of_subset_isCompact hc (Set.Subset.refl _)
  have hs : derivedSet Z ⊆ Z := (derivedSet_subset_closure Z).trans hc.isClosed.closure_subset
  have hd := hc.of_isClosed_subset (isClosed_derivedSet Z) hs
  have h (i : Fin 2) : Continuous (fun z : Space 2 => (z i).re) :=
    Complex.continuous_re.comp (continuous_apply i)
  obtain ⟨b,hb,hm⟩ := hd.exists_isMaxOn ⟨a,mem_derivedSet.mpr ha⟩ (h 0).continuousOn
  have hb' : IsClosed {y : Space 2 | y 0 = b 0} := isClosed_eq (continuous_apply _) continuous_const
  obtain ⟨x,hx,hx'⟩ := (hd.inter_right hb').exists_isMaxOn ⟨b,hb,rfl⟩ (h 1).continuousOn
  have ex : x 0 = b 0 := hx.2
  refine ⟨x,hs hx.1,hx.1,no_open_image hc _ (continuous_apply _) x ?_,?_⟩
  · intro y hy
    rw [ex]
    exact hm hy
  rw [ex]
  apply no_open_image (hc.inter_right hb') _ (continuous_apply _) x
  intro y hy
  have h₁ := (derivedSet_subset_closure _) hy
  have h₂ := (hc.inter_right hb').isClosed.closure_subset h₁
  exact hx' (show y ∈ derivedSet Z ∩ {y | y 0 = b 0} from
    ⟨mem_derivedSet.mpr ((mem_derivedSet.mp hy).mono (principal_mono.mpr inter_subset_left)),h₂.2⟩)

theorem finite {Z : Set (Space 2)} (hc : IsCompact Z)
    (h : ∀ x ∈ Z, ∃ f g : Space 2 → ℂ, AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0 ∧ g y = 0) : Z.Finite := by
  by_contra hn
  obtain ⟨x,hx,hd,h₁,h₂⟩ := member hc hn
  obtain ⟨f,g,hf,hg,he⟩ := h x hx
  let l := fun z : ℂ × ℂ => ![x 0 + z.1,x 1 + z.2]
  have el : l 0 = x := by ext i;fin_cases i <;> simp [l]
  have ha : AnalyticAt ℂ l 0 := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const.add analyticAt_fst
    · exact analyticAt_const.add analyticAt_snd
  have ht : Tendsto l (𝓝 0) (𝓝 x) := el ▸ ha.continuousAt.tendsto
  have hv : Tendsto (fun z : ℂ => ((0 : ℂ),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hi : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), (f ∘ l) (0,z) = 0 ∧ (g ∘ l) (0,z) = 0 := by
    intro hh
    apply h₂
    filter_upwards [hh,hv.eventually (ht.eventually he)] with z hz hz'
    exact ⟨_,⟨hz'.mpr hz,by simp [l]⟩,rfl⟩
  have hw := isolate (f ∘ l) (g ∘ l) ((show AnalyticAt ℂ f (l 0) by rwa [el]).comp ha)
    ((show AnalyticAt ℂ g (l 0) by rwa [el]).comp ha) hi
    (fun z => ∃ y ∈ Z, y 0 = x 0 + z) h₁
    ((ht.eventually he).mono fun z hz a b => ⟨l z,hz.mpr ⟨a,b⟩,rfl⟩)
  let d := fun y : Space 2 => (y 0 - x 0,y 1 - x 1)
  have hc' : Continuous d := by unfold d;fun_prop
  have ht' : Tendsto d (𝓝 x) (𝓝 0) := by
    have hh : d x = 0 := Prod.ext (sub_self _) (sub_self _)
    simpa only [hh] using (hc'.continuousAt (x := x)).tendsto
  apply accPt_iff_frequently.mp (mem_derivedSet.mp hd)
  filter_upwards [ht'.eventually hw,he] with y hy hy'
  rintro ⟨hne,hm⟩
  have ee : l (d y) = y := by ext i;fin_cases i <;> simp [l,d]
  have h₀ := hy (by simpa only [Function.comp_apply,ee] using (hy'.mp hm).1)
    (by simpa only [Function.comp_apply,ee] using (hy'.mp hm).2)
  exact hne (ee.symm.trans ((congrArg l h₀).trans el))

end ProjectiveFinite


/-!
# A Jacobian obstruction for a compact zero set in two complex dimensions

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.

A twice continuously differentiable map between real vector spaces of the same
positive dimension which is constant off a compact set has zero integral of
its determinant. Integrate one determinant column by parts. For each other
column the resulting terms cancel under the transposition of the derivative
directions by symmetry of the second derivative. Passing to coordinatewise
primitives gives a weighted formula. On complex two-space, if the constant
at infinity is nonzero and the map is holomorphic near its zeros, localize
to a small box around zero in the target. The determinant there is a squared
norm. The weighted integral rules out any zero with nonsingular derivative.
-/

namespace ProjectiveJacobian
open OMA.S_mo_179573 Set MeasureTheory Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma d_smooth (f : E → ℝ) (h : ContDiff ℝ 2 f) (v : E) :
    ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma d_symm (f : E → ℝ) (h : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
    fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hh := (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderiv_clm_apply hh (differentiableAt_const v),
    fderiv_clm_apply hh (differentiableAt_const w)]
  simpa using (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq w v

lemma d_support (f : E → ℝ) (h : HasCompactSupport f) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ f x v) := by
  apply HasCompactSupport.of_support_subset_isCompact (h.fderiv ℝ)
  intro x hx
  apply subset_tsupport
  intro he
  exact hx (by change fderiv ℝ f x v = 0;rw [he];rfl)

lemma swap_cancel {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Equiv.Perm ι → ℝ) (i j : ι) (h : i ≠ j)
    (hs : ∀ σ, f (σ * Equiv.swap i j) = f σ) :
    ∑ σ : Equiv.Perm ι, (↑(↑σ.sign : ℤ) : ℝ) * f σ = 0 := by
  let g := fun σ : Equiv.Perm ι => (↑(↑σ.sign : ℤ) : ℝ) * f σ
  have ht (σ : Equiv.Perm ι) : g (σ * Equiv.swap i j) = -g σ := by
    simp [g,map_mul,Equiv.Perm.sign_swap h,hs]
  have he := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) g
  change (∑ σ, g (σ * Equiv.swap i j)) = _ at he
  simp only [ht,Finset.sum_neg_distrib] at he
  change (∑ σ, g σ) = 0
  exact eq_zero_of_neg_eq he

lemma cancel {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (v : ι → E) (i : ι) (x : E) :
    ∑ σ : Equiv.Perm ι, (↑(↑σ.sign : ℤ) : ℝ) *
      (fderiv ℝ (fun y => ∏ j ∈ Finset.univ.erase i, fderiv ℝ (f j) y (v (σ j)))
        x (v (σ i))) = 0 := by
  let s := Finset.univ.erase i
  let d := fun (σ : Equiv.Perm ι) j (y : E) => fderiv ℝ (f j) y (v (σ j))
  have hd (σ : Equiv.Perm ι) (j : ι) (_ : j ∈ s) : DifferentiableAt ℝ (d σ j) x :=
    (d_smooth _ (hf j) _).differentiable one_ne_zero _
  have he (σ : Equiv.Perm ι) :
      fderiv ℝ (fun y => ∏ j ∈ s, d σ j y) x (v (σ i)) =
      ∑ j ∈ s, (∏ k ∈ s.erase j, d σ k x) * fderiv ℝ (d σ j) x (v (σ i)) := by
    rw [fderiv_finsetProd (hd σ)]
    simp only [sum_apply,smul_apply,smul_eq_mul]
  change (∑ σ : Equiv.Perm ι, (↑(↑σ.sign : ℤ) : ℝ) * fderiv ℝ
    (fun y => ∏ j ∈ s, d σ j y) x (v (σ i))) = 0
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  apply swap_cancel _ i j hji.symm
  intro σ
  have hh : (∏ k ∈ s.erase j, d (σ * Equiv.swap i j) k x) =
      ∏ k ∈ s.erase j, d σ k x := by
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hk
    simp only [d,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
      (Finset.mem_erase.mp h₂).1 h₁]
  rw [hh]
  simp only [d,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [d_symm _ (hf j)]

lemma parts [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f g : E → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (v : E) :
    Integrable (fun x => fderiv ℝ f x v * g x) μ ∧
    Integrable (fun x => f x * fderiv ℝ g x v) μ ∧
    (∫ x, f x * fderiv ℝ g x v ∂μ) = -∫ x, fderiv ℝ f x v * g x ∂μ := by
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : Integrable (fun x => fderiv ℝ f x v * g x) μ :=
    ((d_smooth f hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (d_support f hc v).mul_right
  have h₂ : Integrable (fun x => f x * fderiv ℝ g x v) μ :=
    (hf.continuous.mul hd).integrable_of_hasCompactSupport hc.mul_right
  have h₃ : Integrable (fun x => f x * g x) μ :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  exact ⟨h₁,h₂,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    h₁ h₂ h₃ (fun x _ => hf.differentiable (by norm_num) x)
      (fun x _ => hg.differentiable one_ne_zero x)⟩

theorem compact_integral [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (v : ι → E) (i : ι)
    (hc : HasCompactSupport (f i)) :
    (∫ x, (Matrix.of fun a b => fderiv ℝ (f b) x (v a)).det ∂μ) = 0 := by
  let s := Finset.univ.erase i
  let g := fun (σ : Equiv.Perm ι) (x : E) => ∏ j ∈ s, fderiv ℝ (f j) x (v (σ j))
  have hg (σ : Equiv.Perm ι) : ContDiff ℝ 1 (g σ) := by
    have hd (j : ι) := d_smooth _ (hf j) (v (σ j))
    unfold g
    fun_prop
  let a := fun (σ : Equiv.Perm ι) => (↑(↑σ.sign : ℤ) : ℝ)
  let F := fun (σ : Equiv.Perm ι) x => a σ * (fderiv ℝ (f i) x (v (σ i)) * g σ x)
  let G := fun (σ : Equiv.Perm ι) x => a σ * (f i x * fderiv ℝ (g σ) x (v (σ i)))
  have h (σ : Equiv.Perm ι) := parts μ _ _ (hf i) hc (hg σ) (v (σ i))
  have hF (σ : Equiv.Perm ι) (_ : σ ∈ Finset.univ) : Integrable (F σ) μ :=
    (h σ).1.const_mul _
  have hG (σ : Equiv.Perm ι) (_ : σ ∈ Finset.univ) : Integrable (G σ) μ :=
    (h σ).2.1.const_mul _
  have he (x : E) : (Matrix.of fun a b => fderiv ℝ (f b) x (v a)).det = ∑ σ, F σ x := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rfl
  have h₀ (x : E) : ∑ σ, G σ x = 0 := by
    have hh := congrArg (fun r : ℝ => f i x * r) (cancel f hf v i x)
    simp only [Finset.mul_sum,mul_zero] at hh
    simpa only [G,a,g,s,mul_left_comm] using hh
  have h₁ (σ : Equiv.Perm ι) : (∫ x, F σ x ∂μ) = -∫ x, G σ x ∂μ := by
    unfold F G
    rw [integral_const_mul,integral_const_mul,(h σ).2.2,mul_neg,neg_neg]
  simp only [he]
  rw [integral_finsetSum _ hF]
  simp only [h₁,Finset.sum_neg_distrib,← integral_finsetSum _ hG,h₀,integral_zero,neg_zero]

lemma primitive (r : ℝ) (hr : 0 < r) :
    ∃ (F b : ℝ → ℝ), ContDiff ℝ 2 F ∧ (∀ x, HasDerivAt F (b x) x) ∧
      b 0 = 1 ∧ (∀ x, 0 ≤ b x) ∧ ∀ x, b x ≠ 0 → ‖x‖ < r := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let F := fun u => ∫ x in (0 : ℝ)..u, b x
  have hd (x : ℝ) : HasDerivAt F (b x) x :=
    intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
      b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt
  refine ⟨F,b,?_,hd,?_,fun _ => b.nonneg,?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    rw [show deriv F = ⇑b from funext fun x => (hd x).deriv]
    exact b.contDiff (n := 1)
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  intro x hx
  by_contra! h
  exact hx (b.zero_of_le_dist (by rw [dist_zero_right];exact h))

lemma det_cont [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => (fderiv ℝ f x).det) := by
  let b := Module.finBasis ℝ E
  have h (x : E) : (fderiv ℝ f x).det =
      (LinearMap.toMatrix b b (fderiv ℝ f x).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp only [h]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix_apply]
  change Continuous (fun x => b.coord i (fderiv ℝ f x (b j)))
  exact (b.coord i).continuous_of_finiteDimensional.comp
    ((hf.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := b j)))

lemma weighted [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ E) (i : ι) (f : E → E) (hf : ContDiff ℝ 2 f)
    (c : E) (hfc : ∀ᶠ x in cocompact E, f x = c)
    (F b : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (h : ∀ x, HasDerivAt F (b x) x) :
    (∫ x, (∏ j, b (B.coord j (f x))) * (fderiv ℝ f x).det ∂μ) = 0 := by
  let L := fun j => (B.coord j).toContinuousLinearMap
  let g := fun j x => F (L j (f x)) - F (L j c)
  have hg (j : ι) : ContDiff ℝ 2 (g j) :=
    (hF.comp ((L j).contDiff.comp hf)).sub contDiff_const
  have hc : HasCompactSupport (g i) := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [hfc] with x hx
    simp only [g,hx,sub_self,Pi.zero_apply]
  have hd (x : E) (j k : ι) : fderiv ℝ (g j) x (B k) =
      b (B.coord j (f x)) * (LinearMap.toMatrix B B (fderiv ℝ f x).toLinearMap) j k := by
    have h₁ := (L j).hasFDerivAt.comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)
    have h₂ := (h (L j (f x))).comp_hasFDerivAt (f := L j ∘ f) x h₁
    have h₃ := (h₂.sub_const (F (L j c))).fderiv
    unfold g
    change fderiv ℝ (fun x => (F ∘ L j ∘ f) x - F (L j c)) x (B k) = _
    rw [h₃,LinearMap.toMatrix_apply]
    rfl
  have e (x : E) : (Matrix.of fun a j => fderiv ℝ (g j) x (B a)).det =
      (∏ j, b (B.coord j (f x))) * (fderiv ℝ f x).det := by
    let M := LinearMap.toMatrix B B (fderiv ℝ f x).toLinearMap
    simp only [hd]
    change (Matrix.of fun a j => b (B.coord j (f x)) * M.transpose a j).det = _
    rw [Matrix.det_mul_row,Matrix.det_transpose]
    exact congrArg (fun r => _ * r) (LinearMap.det_toMatrix B (fderiv ℝ f x).toLinearMap)
  simpa only [e] using compact_integral μ g hg B i hc

lemma near [FiniteDimensional ℝ E] (f : E → E) (hf : Continuous f)
    (c : E) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact E, f x = c)
    {p : E → Prop} (h : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, p y) :
    ∃ s : Set E, IsCompact s ∧ ∀ᶠ z in 𝓝 (0 : E), ∀ x, f x = z → x ∈ s ∧ p x := by
  obtain ⟨s,hs,he⟩ := mem_cocompact.mp hfc
  let t := interior {x | p x}
  have ho : IsOpen t := isOpen_interior
  have hn : (0 : E) ∉ f '' (s \ t) := by
    rintro ⟨x,hx,hx'⟩
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (h x hx'))
  refine ⟨s,hs,?_⟩
  filter_upwards [((hs.diff ho).image hf).isClosed.isOpen_compl.mem_nhds hn,
    isOpen_compl_singleton.mem_nhds (show (0 : E) ∈ ({c} : Set E)ᶜ from hc.symm)]
      with z hz hz'
  rintro x rfl
  have hx : x ∈ s := by
    by_contra h'
    exact hz' (he (show x ∈ sᶜ from h'))
  have ht : x ∈ t := by
    by_contra h'
    exact hz ⟨x,⟨hx,h'⟩,rfl⟩
  exact ⟨hx,interior_subset ht⟩

lemma orientation {f : Space 2 → Space 2} {x : Space 2} (h : DifferentiableAt ℂ f x) :
    (fderiv ℝ f x).det = Complex.normSq (fderiv ℂ f x).det := by
  rw [h.fderiv_restrictScalars ℝ]
  change LinearMap.det ((fderiv ℂ f x).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]

theorem smooth_obstruction (f : Space 2 → Space 2) (hf : ContDiff ℝ 2 f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (h : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    (x : Space 2) (hx : f x = 0) (hn : (fderiv ℂ f x).det ≠ 0) : False := by
  let B := Module.finBasis ℝ (Space 2)
  let L := B.equivFun.toContinuousLinearEquiv
  obtain ⟨s,hs,hz⟩ := near f hf.continuous c hc hfc h
  have hh : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    simpa using L.symm.continuous.continuousAt (x := 0) |>.tendsto
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hh.eventually hz)
  obtain ⟨F,b,hF,hb,hb₀,hb',hr'⟩ := primitive r hr
  let w := fun y => ∏ j, b (B.coord j (f y))
  have ho (y : Space 2) (hy : w y ≠ 0) : y ∈ s ∧ DifferentiableAt ℂ f y := by
    have ht : L (f y) ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
      intro i
      exact hr' _ ((Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ i))
    exact he ht y (L.symm_apply_apply _).symm
  let J := fun y => w y * (fderiv ℝ f y).det
  have hcon : Continuous J := by
    apply Continuous.mul _ (det_cont hf)
    have hcb : Continuous b := by
      rw [show b = deriv F from (funext fun y => (hb y).deriv).symm]
      exact hF.continuous_deriv (by norm_num)
    unfold w
    have hl (i) : Continuous (B.coord i) := (B.coord i).continuous_of_finiteDimensional
    fun_prop
  have hsup : HasCompactSupport J :=
    HasCompactSupport.of_support_subset_isCompact hs fun y hy =>
      (ho y (left_ne_zero_of_mul (show J y ≠ 0 from hy))).1
  have hpos : 0 ≤ J := by
    intro y
    change 0 ≤ w y * _
    by_cases h₁ : w y = 0
    · simp [h₁]
    rw [orientation (ho y h₁).2]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hb' _) (Complex.normSq_nonneg _)
  have hne : J x ≠ 0 := by
    simp only [J,w,hx,map_zero,hb₀,Finset.prod_const_one,one_mul,
      orientation (h x hx).self_of_nhds,ne_eq,Complex.normSq_eq_zero]
    exact hn
  have ht : 0 < ∫ y, J y :=
    hcon.integral_pos_of_hasCompactSupport_nonneg_nonzero hsup hpos hne
  let i : Fin (Module.finrank ℝ (Space 2)) := ⟨0,Module.finrank_pos⟩
  exact ht.ne' (weighted volume B i f hf c hfc F b hF hb)

end ProjectiveJacobian

/-!
# From local frames to a global Jacobian obstruction

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on ProjectiveJacobian.

Replace a continuous map by a smooth approximation agreeing near its zeros.
A compactly supported perturbation which is linear near all new zeros can
make one chosen zero regular while preserving holomorphicity near the zeros.
For a finite zero set, each continuous local frame making the map holomorphic
can be installed near its center without changing any other zero or the map
at infinity. Thus a map constant and nonzero at infinity, with a finite zero
set and local holomorphic frames at all zeros, is nowhere zero.
-/

namespace ProjectivePerturb
open OMA.S_mo_179573 Set MeasureTheory Filter Topology ProjectiveJacobian
open scoped ContDiff

lemma uniform (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (ha : ∀ x, f x = 0 → AnalyticAt ℂ f x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ‖f x‖ < r → AnalyticAt ℂ f x := by
  obtain ⟨_,_,hz⟩ := near f hf c hc hfc (p := fun x => AnalyticAt ℂ f x)
    (fun x h => (ha x h).eventually_analyticAt)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hz
  exact ⟨r,hr,fun x hx => (he (show f x ∈ Metric.ball 0 r by simpa using hx) x rfl).2⟩

lemma regular_zero (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (ha : ∀ x, f x = 0 → AnalyticAt ℂ f x)
    (x : Space 2) (hx : f x = 0) (hn : (fderiv ℂ f x).det ≠ 0) : False := by
  obtain ⟨r,hr,he⟩ := uniform f hf c hc hfc ha
  let s := {x | ‖f x‖ ≤ r/2}
  let u := {x | ‖f x‖ < r}
  have hs : IsClosed s := isClosed_le hf.norm continuous_const
  have hu : IsOpen u := isOpen_lt hf.norm continuous_const
  have hsu : u ∈ 𝓝ˢ s := hu.mem_nhdsSet.mpr fun _ h => lt_of_le_of_lt h (half_lt_self hr)
  have h' : ContDiffOn ℝ 2 (fun y => f y - c) u := by
    intro y hy
    exact (((he y hy).contDiffAt.restrict_scalars ℝ).sub contDiffAt_const).contDiffWithinAt
  obtain ⟨g,hg,hd,eq,sub⟩ := Continuous.exists_contDiff_approx_and_eqOn 2
    (hf.sub (continuous_const (y := c))) continuous_const (fun _ => half_pos hr) hs hsu h'
  let G := fun y => g y + c
  have heq (y : Space 2) (hy : ‖f y‖ < r/2) : G =ᶠ[𝓝 y] f := by
    filter_upwards [hf.norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
    exact (congrArg (· + c) (eq (show z ∈ s from le_of_lt hz))).trans (sub_add_cancel _ _)
  have hlim : ∀ᶠ y in cocompact (Space 2), G y = c := by
    filter_upwards [hfc] with y hy
    have h₀ : g y = 0 := by
      by_contra hn'
      exact sub hn' (by simp [hy])
    simp [G,h₀]
  have hx' := heq x (by rw [hx,norm_zero];exact half_pos hr)
  refine smooth_obstruction G (hg.add contDiff_const) c hc hlim ?_ x
    (hx'.self_of_nhds.trans hx) (by rwa [hx'.fderiv_eq])
  intro y hy
  have hsmall : ‖f y‖ < r/2 := by
    have ht := hd y
    rw [dist_eq_norm,Pi.sub_apply,sub_sub_eq_add_sub] at ht
    change g y + c = 0 at hy
    simpa [hy] using ht
  exact ((he y (hsmall.trans (half_lt_self hr))).congr (heq y hsmall).symm).eventually_analyticAt.mono
    fun _ h => h.differentiableAt

lemma nonsingular (D : Space 2 →L[ℂ] Space 2) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℂ, ‖t‖ < r ∧ (D - t • ContinuousLinearMap.id ℂ (Space 2)).det ≠ 0 := by
  have h : (Metric.ball (0 : ℂ) r).Infinite :=
    infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  obtain ⟨t,ht,he⟩ := h.exists_notMem_finite (Module.End.finite_spectrum D.toLinearMap)
  refine ⟨t,by simpa using ht,?_⟩
  have hh := (spectrum.notMem_iff.mp he).neg
  rw [neg_sub] at hh
  exact (LinearMap.isUnit_det _ hh).ne_zero

lemma tilt (f : Space 2 → Space 2) (x : Space 2) (hf : AnalyticAt ℂ f x)
    {r : ℝ} (hr : 0 < r) :
    ∃ t : ℂ, ‖t‖ < r ∧ (fderiv ℂ (fun z => f z - t • (z-x)) x).det ≠ 0 := by
  obtain ⟨t,ht,hn⟩ := nonsingular (fderiv ℂ f x) hr
  refine ⟨t,ht,?_⟩
  have h₁ := ((hasFDerivAt_id (𝕜 := ℂ) x).sub_const x).const_smul t
  change (fderiv ℂ (f - t • fun z => id z - x) x).det ≠ 0
  rw [(hf.differentiableAt.hasFDerivAt.sub h₁).fderiv]
  exact hn

lemma localized (x : Space 2) (K : Set (Space 2)) (hk : IsCompact K) :
    ∃ v : Space 2 → Space 2, Continuous v ∧
      (∀ y ∈ K, v y = y - x) ∧ (∀ᶠ y in cocompact (Space 2), v y = 0) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ y, ‖v y‖ ≤ R := by
  obtain ⟨b,hb,_,hc,_⟩ := exists_continuous_one_zero_of_isCompact hk
    isClosed_empty (by simp)
  let v := fun y => b y • (y-x)
  have hv : Continuous v := by unfold v;fun_prop
  have hs : IsCompact (tsupport b) := hc
  have hz (y : Space 2) (hy : y ∉ tsupport b) : v y = 0 := by
    have he : b y = 0 := by
      by_contra hn
      exact hy (subset_tsupport _ hn)
    simp [v,he]
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨v,hv,fun y hy => ?_,?_,max R 1,by positivity,fun y => ?_⟩
  · have h : b y = 1 := hb hy
    simp [v,h]
  · filter_upwards [hs.compl_mem_cocompact] with y hy
    exact hz y hy
  by_cases hy : y ∈ tsupport b
  · exact (hR y hy).trans (le_max_left _ _)
  rw [hz y hy,norm_zero]
  exact zero_le_one.trans (le_max_right _ _)

theorem holomorphic_zeros (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (ha : ∀ x, f x = 0 → AnalyticAt ℂ f x) (x : Space 2) : f x ≠ 0 := by
  intro hx
  obtain ⟨K,hk,hz⟩ := near f hf c hc hfc (p := fun x => AnalyticAt ℂ f x)
    (fun y h => (ha y h).eventually_analyticAt)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hz
  obtain ⟨v,hv,ev,hvc,R,hR,hb⟩ := localized x K hk
  obtain ⟨t,ht,hn⟩ := tilt f x (ha x hx) (div_pos hr hR)
  let G := fun y => f y - t • v y
  have hlim : ∀ᶠ y in cocompact (Space 2), G y = c := by
    filter_upwards [hfc,hvc] with y hy hy'
    simp [G,hy,hy']
  have eh (y : Space 2) (hy : f y ∈ Metric.ball 0 r) :
      G =ᶠ[𝓝 y] (fun z => f z - t • (z-x)) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy)]
      with z hz'
    exact congrArg (fun u => f z - t • u) (ev _ (he hz' z rfl).1)
  have hh := eh x (by rw [hx];exact Metric.mem_ball_self hr)
  refine regular_zero G (hf.sub ((continuous_const (y := t)).smul hv)) c hc hlim ?_ x
    (by rw [hh.self_of_nhds];simp [hx]) (by rwa [hh.fderiv_eq])
  intro y hy
  have hsmall : f y ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,sub_eq_zero.mp hy,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg t)).trans_lt ((lt_div_iff₀ hR).mp ht)
  apply AnalyticAt.congr _ (eh y hsmall).symm
  have ht' : AnalyticAt ℂ (fun _ : Space 2 => t) y := analyticAt_const
  have hu : AnalyticAt ℂ (fun z => z-x) y := analyticAt_id.sub analyticAt_const
  exact (he hsmall y rfl).2.sub (ht'.smul hu)

lemma localize (x : Space 2) (U : Set (Space 2)) (hu : U ∈ 𝓝 x) :
    ∃ (r : Space 2 → Space 2) (s : Set (Space 2)), Continuous r ∧
      IsCompact s ∧ s ⊆ U ∧ (∀ y, r y ∈ U) ∧ (∀ᶠ y in 𝓝 x, r y = y) ∧
      ∀ y ∉ s, r y = x := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hu
  let a := R/2
  have ha : 0 < a := half_pos hR
  let s := Metric.closedBall x a
  have hs : s ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hR)).trans h
  obtain ⟨b,hb,hb',hb''⟩ := exists_continuous_zero_one_of_isClosed
    (Metric.isOpen_ball (x := x) (ε := a)).isClosed_compl
    (Metric.isClosed_closedBall (x := x) (ε := a/2))
    (disjoint_left.mpr fun _ h₁ h₂ => h₁ (Metric.closedBall_subset_ball (half_lt_self ha) h₂))
  let r := fun y => x + b y • (y-x)
  have ho (y : Space 2) (hy : y ∉ s) : r y = x := by
    have hz : b y = 0 := hb (show y ∉ Metric.ball x a from
      fun h => hy (Metric.ball_subset_closedBall h))
    simp [r,hz]
  refine ⟨r,s,by unfold r;fun_prop,isCompact_closedBall x a,hs,?_,?_,ho⟩
  · intro y
    by_cases hy : y ∈ s
    · apply hs
      unfold s
      rw [Metric.mem_closedBall,dist_eq_norm]
      unfold r
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb'' y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb'' y).2).trans
        (by simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp hy))
    rw [ho y hy]
    exact mem_of_mem_nhds hu
  filter_upwards [Metric.closedBall_mem_nhds x (half_pos ha)] with y hy
  have he : b y = 1 := hb' hy
  simp [r,he]

lemma improve (f : Space 2 → Space 2) (hf : Continuous f) (x : Space 2)
    (Z : Set (Space 2)) (hz : Z.Finite) (hx : x ∉ Z)
    (T : Space 2 → Frame) {U : Set (Space 2)} (hu : U ∈ 𝓝 x)
    (ht : ContinuousOn T U) (hn : ∀ y ∈ U, (T y).det ≠ 0)
    (ha : AnalyticAt ℂ (fun y => (T y).mulVec (f y)) x) :
    ∃ g : Space 2 → Space 2, Continuous g ∧ AnalyticAt ℂ g x ∧
      (∀ y, g y = 0 ↔ f y = 0) ∧ g =ᶠ[cocompact (Space 2)] f ∧
      ∀ z ∈ Z, g =ᶠ[𝓝 z] f := by
  obtain ⟨r,s,hr,hs,hs',hu',he,ho⟩ := localize x (U ∩ Zᶜ)
    (inter_mem hu (hz.isClosed.isOpen_compl.mem_nhds hx))
  let g := fun y => (T x)⁻¹.mulVec ((T (r y)).mulVec (f y))
  have hx' := isUnit_iff_ne_zero.mpr (hn x (mem_of_mem_nhds hu))
  have h₀ (y : Space 2) (hy : y ∉ s) : g y = f y := by
    unfold g
    rw [ho y hy,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hx',Matrix.one_mulVec]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · have hc : Continuous (fun y => T (r y)) := ht.comp_continuous hr (fun y => (hu' y).1)
    exact (continuous_const (y := (T x)⁻¹)).matrix_mulVec (hc.matrix_mulVec hf)
  · have h := ((T x)⁻¹.mulVecLin.toContinuousLinearMap.analyticAt _).comp ha
    apply h.congr
    filter_upwards [he] with y hy
    change _ = (T x)⁻¹.mulVec ((T (r y)).mulVec (f y))
    rw [hy]
    rfl
  · intro y
    have hi := Matrix.mulVec_injective_of_isUnit
      (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hx'))
    have hj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hn _ (hu' y).1)))
    constructor
    · intro hy
      apply hj
      apply hi
      rwa [Matrix.mulVec_zero,Matrix.mulVec_zero]
    intro hy
    unfold g
    rw [hy,Matrix.mulVec_zero,Matrix.mulVec_zero]
  · filter_upwards [hs.compl_mem_cocompact] with y hy
    exact h₀ y hy
  intro z hz'
  have hh : z ∈ sᶜ := fun h => (hs' h).2 hz'
  filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hh] with y hy
  exact h₀ y hy

lemma patch (f : Space 2 → Space 2) (hf : Continuous f)
    (Z : Set (Space 2)) (hz : Z.Finite)
    (h : ∀ x ∈ Z, ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => (T y).mulVec (f y)) x)
    (s : Set (Space 2)) (hs : s.Finite) (he : s ⊆ Z) :
    ∃ g : Space 2 → Space 2, Continuous g ∧ (∀ y, g y = 0 ↔ f y = 0) ∧
      g =ᶠ[cocompact (Space 2)] f ∧ (∀ x ∈ s, AnalyticAt ℂ g x) ∧
      ∀ z ∈ Z, z ∉ s → g =ᶠ[𝓝 z] f := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨f,hf,fun _ => Iff.rfl,.rfl,by simp,fun _ _ _ => .rfl⟩
  | @insert x s hx hs ih =>
    have hsub := (Set.insert_subset_iff.mp he)
    obtain ⟨g,hg,hg₀,hgf,ha,heq⟩ := ih hsub.2
    obtain ⟨T,U,hU,hT,hn,ht⟩ := h x hsub.1
    have ht' : AnalyticAt ℂ (fun y => (T y).mulVec (g y)) x := by
      apply ht.congr
      filter_upwards [heq x hsub.1 hx] with y hy
      rw [hy]
    obtain ⟨k,hk,han,hk₀,hkg,he'⟩ := improve g hg x (Z \ {x}) hz.sdiff
      (fun h => h.2 rfl) T hU hT hn ht'
    refine ⟨k,hk,fun y => (hk₀ y).trans (hg₀ y),hkg.trans hgf,?_,?_⟩
    · intro y hy
      rcases mem_insert_iff.mp hy with rfl|hys
      · exact han
      exact (ha y hys).congr (he' y ⟨hsub.2 hys,fun hyx => hx ((show y = x from hyx) ▸ hys)⟩).symm
    intro y hy hy'
    exact (he' y ⟨hy,fun hyx => hy' (Or.inl hyx)⟩).trans (heq y hy (fun h => hy' (Or.inr h)))

theorem finite_obstruction (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (hz : {x | f x = 0}.Finite)
    (h : ∀ x, f x = 0 → ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => (T y).mulVec (f y)) x)
    (x : Space 2) : f x ≠ 0 := by
  obtain ⟨g,hg,hg₀,hgf,ha,_⟩ := patch f hf _ hz h _ hz (Set.Subset.refl _)
  exact fun hx => holomorphic_zeros g hg c hc (hgf.trans (show f =ᶠ[cocompact (Space 2)] (fun _ => c) from hfc))
    (fun y hy => ha y ((hg₀ y).mp hy)) x ((hg₀ x).mpr hx)

end ProjectivePerturb

/-!
# Making a section constant near a projective line

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.

A continuous map from the complex line into complex two-space admits a
uniform approximation whose image misses a given real line. Smooth the
map and translate by a small vector outside a set of Hausdorff dimension
at most three. Apply this on one coordinate patch of the line at infinity.
Cutoffs give a global modification of a nonvanishing boundary value to a
constant on a neighborhood of that line. All zeros and their germs are
preserved.
-/

namespace ProjectiveInfinity
open OMA.S_mo_179573 Set Filter Topology
variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]

lemma cutoff {K U : Set B} (hk : IsClosed K) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ b : B → ℝ, Continuous b ∧ (∀ x, b x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, b y = 1) ∧ ∀ x ∉ U, ∀ᶠ y in 𝓝 x, b y = 0 := by
  obtain ⟨V,hv,hk',hU⟩ := normal_exists_closure_subset hk hu h
  obtain ⟨W,hw,hv',hw'⟩ := normal_exists_closure_subset isClosed_closure hu hU
  obtain ⟨b,hb,hb',hc⟩ := exists_continuous_zero_one_of_isClosed hw.isClosed_compl
    isClosed_closure (disjoint_left.mpr fun _ h₁ h₂ => h₁ (hv' h₂))
  refine ⟨b,b.continuous,hc,?_,?_⟩
  · intro x hx
    filter_upwards [hv.mem_nhds (hk' hx)] with y hy
    exact hb' (subset_closure hy)
  intro x hx
  have hh : x ∈ (closure W)ᶜ := fun h' => hx (hw' h')
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hh] with y hy
  exact hb (fun h' => hy (subset_closure h'))

lemma approximation (f : ℂ → Space 2) (hf : Continuous f) (v : Space 2) {r : ℝ} (hr : 0 < r) :
    ∃ g : ℂ → Space 2, Continuous g ∧ (∀ z, dist (g z) (f z) < r) ∧
      ∀ z (t : ℝ), g z ≠ t • v := by
  obtain ⟨h,hh,hd,_⟩ := hf.exists_contDiff_approx 1 continuous_const (fun _ => half_pos hr)
  let M := fun p : ℂ × ℝ => p.2 • v - h p.1
  have hm : ContDiff ℝ 1 M := by
    have h₁ : ContDiff ℝ 1 h := hh
    unfold M
    fun_prop
  have ht : Dense (range M)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply (hm.dimH_range_le).trans_lt
    norm_num [Space,Module.finrank_pi_fintype,Module.finrank_prod,Complex.finrank_real_complex]
  obtain ⟨a,ha,h₁⟩ := ht.exists_dist_lt 0 (half_pos hr)
  refine ⟨fun z => h z + a,hh.continuous.add continuous_const,?_,?_⟩
  · intro z
    have he : dist (h z + a) (h z) < r/2 := by
      simpa [dist_comm] using h₁
    exact (dist_triangle _ (h z) _).trans_lt ((add_lt_add he (hd z)).trans_eq (add_halves _))
  intro z t he
  exact ha ⟨(z,t),by change t • v - h z = a;rw [← he,add_sub_cancel_left]⟩

lemma blend_bound (x y : Space 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    dist (x + t • (y-x)) x ≤ dist y x := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma near_value (x y : Space 2) (h : dist x y < ‖y‖) (t : ℝ) (ht : t ∈ Icc 0 1) :
    x + t • (y-x) ≠ 0 := by
  intro he
  have hh := blend_bound y x (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [show y + (1-t) • (x-y) = x + t • (y-x) by
    rw [sub_smul,one_smul,← neg_sub y x,smul_neg]
    abel,he,dist_zero_left] at hh
  exact h.not_ge hh

lemma off_line (x y : Space 2) (hy : y ≠ 0) (h : ∀ t : ℝ, x ≠ t • y)
    (t : ℝ) (_ht : t ∈ Icc 0 1) : x + t • (y-x) ≠ 0 := by
  intro he
  by_cases he' : t = 1
  · exact hy (by simpa [he'] using he)
  have hn : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm he')
  have hh : (1-t) • x = (-t) • y := by
    rw [sub_smul,one_smul,neg_smul]
    rw [smul_sub] at he
    exact eq_neg_of_add_eq_zero_left (by rw [← he];abel)
  apply h ((1-t)⁻¹ * -t)
  rw [mul_smul,← hh,inv_smul_smul₀ hn]

theorem flatten {L : Set B} (hl : IsClosed L) (s : B → Space 2) (hs : Continuous s)
    (c : Space 2) (hn : ∀ x ∈ L, ∀ t : ℝ, t ∈ Icc 0 1 → s x + t • (c - s x) ≠ 0) :
    ∃ g : B → Space 2, Continuous g ∧ (∀ x ∈ L, ∀ᶠ y in 𝓝 x, g y = c) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  let h := fun p : B × ℝ => s p.1 + p.2 • (c - s p.1)
  have hc : Continuous h := by unfold h;fun_prop
  obtain ⟨U,V,hu,_,hL,hV,he⟩ := generalized_tube_lemma hl.isCompact (isCompact_Icc (a := 0) (b := (1:ℝ)))
    (isOpen_ne_fun hc continuous_const) (fun p hp => hn _ hp.1 _ hp.2)
  obtain ⟨b,hb,ht,h₁,h₀⟩ := cutoff hl hu hL
  let g := fun x => s x + b x • (c - s x)
  have he' (x : B) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc 0 1) : s x + t • (c - s x) ≠ 0 :=
    he (show (x,t) ∈ U ×ˢ V from ⟨hx,hV ht⟩)
  have hg (x : B) (hx : x ∉ U) : g =ᶠ[𝓝 x] s := by
    filter_upwards [h₀ x hx] with y hy
    simp [g,hy]
  have hz (x : B) (hx : x ∈ U) : s x ≠ 0 := by simpa using he' x hx 0 (by simp)
  refine ⟨g,by unfold g;fun_prop,?_,?_,fun x hx => hg x (fun h => hz x h hx)⟩
  · intro x hx
    filter_upwards [h₁ x hx] with y hy
    simp [g,hy]
  intro x
  by_cases hx : x ∈ U
  · exact iff_of_false (he' x hx _ (ht x)) (hz x hx)
  rw [(hg x hx).self_of_nhds]

lemma prepare {L : Set B} (hl : IsClosed L) (s : B → Space 2) (hs : Continuous s)
    (c : Space 2) (hc : c ≠ 0) (hn : ∀ x ∈ L, s x ≠ 0)
    (U : Set B) (hu : IsOpen U)
    (hk : ∀ x ∈ L, x ∉ U → s x = c)
    (a : B → ℂ) (ha : ContinuousOn a U)
    (f : ℂ → Space 2) (hf : Continuous f) (he : ∀ x ∈ L, x ∈ U → f (a x) = s x) :
    ∃ g : B → Space 2, Continuous g ∧
      (∀ x ∈ L, ∀ t : ℝ, t ∈ Icc 0 1 → g x + t • (c - g x) ≠ 0) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  have hp := norm_pos_iff.mpr hc
  let K := L ∩ {x | ‖c‖/2 ≤ dist (s x) c}
  have hK : IsClosed K := hl.inter (isClosed_le continuous_const (hs.dist continuous_const))
  have hKU : K ⊆ U := by
    intro x hx
    by_contra h
    have hh : ‖c‖/2 ≤ dist (s x) c := hx.2
    rw [hk _ hx.1 h,dist_self] at hh
    exact (half_pos hp).not_ge hh
  have hm : (0 : Space 2) ∉ s '' L := by rintro ⟨x,hx,hh⟩;exact hn x hx hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((hl.isCompact.image hs).isClosed.isOpen_compl.mem_nhds hm)
  have hmin (x : B) (hx : x ∈ L) : r ≤ ‖s x‖ := by
    by_contra! h
    exact hr' (show s x ∈ Metric.ball 0 r by simpa using h) ⟨x,hx,rfl⟩
  let ε := min r (‖c‖/2)
  have hε : 0 < ε := lt_min hr (half_pos hp)
  obtain ⟨q,hq,hq',hne⟩ := approximation f hf c hε
  let v := fun x => q (a x)
  have hv : ContinuousOn v U := hq.comp_continuousOn ha
  let V := U ∩ {x | dist (v x) (s x) < ε ∧ dist (v x) (s x) < ‖s x‖}
  have ho : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h := hu.mem_nhds hx.1
    have hd := (hv.continuousAt h).dist (hs.continuousAt (x := x))
    filter_upwards [h,hd.eventually (gt_mem_nhds hx.2.1),
      hd.eventually_lt hs.norm.continuousAt hx.2.2] with y hy h₁ h₂
    exact ⟨hy,h₁,h₂⟩
  have hkv : K ⊆ V := by
    intro x hx
    have he' := hq' (a x)
    rw [he x hx.1 (hKU hx)] at he'
    exact ⟨hKU hx,he',he'.trans_le ((min_le_left _ _).trans (hmin x hx.1))⟩
  obtain ⟨b,hb,ht,h₁,h₀⟩ := cutoff hK ho hkv
  let g := fun x => s x + b x • (v x - s x)
  have hg (x : B) (hx : x ∉ V) : g =ᶠ[𝓝 x] s := by
    filter_upwards [h₀ x hx] with y hy
    simp [g,hy]
  have hbd (x : B) (hx : x ∈ V) : dist (g x) (s x) ≤ dist (v x) (s x) :=
    blend_bound _ _ _ (ht x)
  have hz (x : B) (hx : x ∈ V) : s x ≠ 0 := norm_pos_iff.mp
    ((dist_nonneg (x := v x) (y := s x)).trans_lt hx.2.2)
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_,?_,fun x h => hg x (fun hx => hz x hx h)⟩
  · intro x
    by_cases hx : x ∈ V
    · exact hs.continuousAt.add (hb.continuousAt.smul
        ((hv.continuousAt (hu.mem_nhds hx.1)).sub hs.continuousAt))
    exact hs.continuousAt.congr (hg x hx).symm
  · intro x hx
    by_cases he' : x ∈ K
    · have hh : g x = v x := by simp [g,(h₁ x he').self_of_nhds]
      rw [hh]
      exact off_line _ c hc (hne _)
    have h₁ : dist (s x) c < ‖c‖/2 := lt_of_not_ge fun h => he' ⟨hx,h⟩
    have h₂ : dist (g x) (s x) < ‖c‖/2 := by
      by_cases hx' : x ∈ V
      · exact (hbd x hx').trans_lt (hx'.2.1.trans_le (min_le_right _ _))
      rw [(hg x hx').self_of_nhds,dist_self]
      exact half_pos hp
    exact near_value _ _ ((dist_triangle _ _ _).trans_lt
      ((add_lt_add h₂ h₁).trans_eq (add_halves _)))
  intro x
  by_cases hx : x ∈ V
  · exact iff_of_false (fun he => by
      have hl := (hbd x hx).trans_lt hx.2.2
      rw [he,dist_zero_left] at hl
      exact lt_irrefl _ hl) (hz x hx)
  rw [(hg x hx).self_of_nhds]

theorem constant_near {L : Set B} (hl : IsClosed L) (s : B → Space 2) (hs : Continuous s)
    (c : Space 2) (hc : c ≠ 0) (hn : ∀ x ∈ L, s x ≠ 0)
    (U : Set B) (hu : IsOpen U)
    (hk : ∀ x ∈ L, x ∉ U → s x = c)
    (a : B → ℂ) (ha : ContinuousOn a U)
    (f : ℂ → Space 2) (hf : Continuous f) (he : ∀ x ∈ L, x ∈ U → f (a x) = s x) :
    ∃ g : B → Space 2, Continuous g ∧ (∀ x ∈ L, ∀ᶠ y in 𝓝 x, g y = c) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := prepare hl s hs c hc hn U hu hk a ha f hf he
  obtain ⟨g,hg,hg',hg₀,hug⟩ := flatten hl u h₁ c h₂
  exact ⟨g,hg,hg',fun x => (hg₀ x).trans (h₃ x),fun x hx =>
    (hug x ((h₃ x).mpr hx)).trans (h₄ x hx)⟩

end ProjectiveInfinity

/-!
# Nonvanishing on just one projective line

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectivePlane, WikiProjectiveFinite, WikiProjectivePerturb
and ProjectiveInfinity. The combined file includes Weierstrass preparation
with its original credits.

A section nonvanishing on the line cut out by coordinates zero and one
has no zeros at all. Make the section constant near that line in the
continuous frame, leaving every zero germ unchanged. Restrict to any
affine two-plane in the pencil through the line. The common zeros in
this plane are compact, hence finite by analytic elimination. The
localized Jacobian integral rules out even one such zero. The lifted
direction then gives the desired deformation to the product.
-/

namespace ProjectiveLine
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveInfinity Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem affine (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (h : ∀ x, f x = 0 → ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => (T y).mulVec (f y)) x)
    (x : Space 2) : f x ≠ 0 := by
  refine ProjectivePerturb.finite_obstruction f hf c hc hfc ?_ h x
  have hk : IsCompact {z | f z = 0} := by
    obtain ⟨K,hK,he⟩ := mem_cocompact.mp hfc
    apply hK.of_isClosed_subset (isClosed_eq hf continuous_const)
    intro z hz
    by_contra h'
    exact hc ((show f z = c from he h').symm.trans hz)
  apply ProjectiveFinite.finite hk
  intro y hy
  obtain ⟨M,U,hU,_,hn,ha⟩ := h y hy
  let g := fun z => (M z).mulVec (f z)
  have h₁ (i : Fin 2) : AnalyticAt ℂ (fun z => g z i) y :=
    (coordinate i _).comp (f := g) ha
  refine ⟨_,_,h₁ 0,h₁ 1,?_⟩
  filter_upwards [hU] with z hz
  constructor
  · intro h'
    simp only [g,show f z = 0 from h',Matrix.mulVec_zero,Pi.zero_apply,and_self]
  intro h'
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hn z hz))
  apply Matrix.mulVec_injective_of_isUnit hi
  rw [Matrix.mulVec_zero]
  ext i
  fin_cases i
  · exact h'.1
  · exact h'.2

lemma closed_eq (hu : Projective u) (i j : Fin 4) (a : ℂ) :
    IsClosed {x | u x i = a * u x j} := by
  rw [isClosed_iff_frequently]
  intro x hx
  have hk : ∃ k, u x k ≠ 0 := by
    by_contra! h
    exact (hu.1 x) (funext h)
  obtain ⟨k,hk⟩ := hk
  obtain ⟨e,hs,_,he⟩ := hu.2 k
  have hv : x ∈ e.source := by rwa [hs]
  let w := fun y => k.insertNth (α := fun _ => ℂ) 1 (e y)
  have hw : ContinuousAt w x :=
    (insert_analytic k (e x)).continuousAt.comp (e.continuousAt hv)
  have hh (y : B) (hy : y ∈ e.source) : w y i = a * w y j ↔ u y i = a * u y j := by
    unfold w
    rw [he y hy]
    rw [hs] at hy
    have hn : u y k ≠ 0 := hy
    rw [normalize _ _ hn,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm a]
    exact mul_right_inj' (inv_ne_zero hn)
  apply (hh x hv).mp
  by_contra h
  apply hx
  have h₁ := (continuous_apply i).continuousAt.comp hw
  have h₂ := (continuous_const (y := a)).continuousAt.mul
    ((continuous_apply j).continuousAt.comp hw)
  filter_upwards [e.open_source.mem_nhds hv,(h₁.sub h₂).eventually_ne (sub_ne_zero.mpr h)] with y hy hy'
  exact fun heq => hy' (sub_eq_zero.mpr ((hh y hy).mpr heq))

lemma closed_zero (hu : Projective u) (i : Fin 4) : IsClosed {x | u x i = 0} := by
  simpa only [zero_mul] using closed_eq hu i i 0

lemma line_cut [T2Space B] [CompactSpace B] (hu : Projective u) (s : B → Space 2)
    (hs : Continuous s) (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) :
    ∃ (c : Space 2) (g : B → Space 2), c ≠ 0 ∧ Continuous g ∧
      (∀ x, u x 0 = 0 → u x 1 = 0 → ∀ᶠ y in 𝓝 x, g y = c) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  obtain ⟨p,t,ht,et⟩ := represent hu ![0,0,0,1]
    (fun h => one_ne_zero (congrFun h 3 : (1 : ℂ) = 0))
  let L := {x | u x 0 = 0} ∩ {x | u x 1 = 0}
  have hl : IsClosed L := (closed_zero hu _).inter (closed_zero hu _)
  have hp : p ∈ L := by simp [L,et]
  have hc := hn p hp.1 hp.2
  obtain ⟨e,h₁,h₂,h₃⟩ := hu.2 2
  have he : Continuous e.symm := continuousOn_univ.mp (h₂ ▸ e.symm.continuousOn)
  let a := fun x => e x 2
  let f := fun z : ℂ => s (e.symm ![0,0,z])
  have ha : ContinuousOn a e.source := (continuous_apply _).comp_continuousOn e.continuousOn
  have hf : Continuous f := by
    unfold f
    apply hs.comp
    apply he.comp
    apply continuous_pi
    intro i
    fin_cases i <;> first | exact continuous_const | exact continuous_id
  have hk (x : B) (hx : x ∈ L) (he : x ∉ e.source) : s x = s p := by
    have h : u x 2 = 0 := by simpa [h₁] using he
    have hw : u x = u x 3 • (![0,0,0,1] : Space 4) := by
      ext i
      fin_cases i <;> simp [show u x 0 = 0 from hx.1,show u x 1 = 0 from hx.2,h]
    have hh : u x 3 ≠ 0 := fun hz => hu.1 x (hw.trans (by rw [hz,zero_smul]))
    apply congrArg s
    apply uniqueness hu x p (mul_ne_zero hh (inv_ne_zero ht))
    rw [et,mul_smul,inv_smul_smul₀ ht]
    exact hw
  have eq (x : B) (hx : x ∈ L) (hy : x ∈ e.source) : f (a x) = s x := by
    have hz : (![0,0,a x] : Space 3) = e x := by
      ext i
      fin_cases i
      · change 0 = e x 0
        rw [h₃ _ hy]
        change 0 = u x 0 / u x 2
        rw [hx.1,zero_div]
      · change 0 = e x 1
        rw [h₃ _ hy]
        change 0 = u x 1 / u x 2
        rw [hx.2,zero_div]
      · rfl
    unfold f
    rw [hz,e.left_inv hy]
  obtain ⟨g,hg,hg',hg₀,heq⟩ := constant_near hl s hs _ hc (fun x h => hn x h.1 h.2)
    _ e.open_source hk a ha f hf eq
  exact ⟨s p,g,hc,hg,fun x h h' => hg' x ⟨h,h'⟩,hg₀,heq⟩

lemma plane_limit [CompactSpace B] (hu : Projective u)
    (e : OpenPartialHomeomorph B (Space 3)) (k : Fin 4)
    (hs : e.source = {x | u x k ≠ 0}) (ht : e.target = univ)
    (he : ∀ x ∈ e.source, e x = ratios (u x) k)
    (a : ℂ) (g : B → Space 2) (c : Space 2)
    (h : ∀ x, u x k = 0 → u x (k.succAbove 0) = 0 → ∀ᶠ y in 𝓝 x, g y = c) :
    ∀ᶠ z : Space 2 in cocompact (Space 2), g (e.symm ![a,z 0,z 1]) = c := by
  let V := {x | ∀ᶠ y in 𝓝 x, g y = c}
  have hv : IsOpen V := isOpen_setOfPred_eventually_nhds
  let Z := {x | u x (k.succAbove 0) = a * u x k}
  have hz : IsClosed Z := closed_eq hu _ _ a
  have hZ : Z \ V ⊆ e.source := by
    intro x hx
    rw [hs]
    intro hn
    exact hx.2 (h x hn ((show u x (k.succAbove 0) = _ from hx.1).trans
      (by rw [show u x k = 0 from hn,mul_zero])))
  let r := fun x => ![e x 1,e x 2]
  have hr : ContinuousOn r (Z \ V) := by
    intro x hx
    apply (ContinuousAt.continuousWithinAt)
    have hy := e.continuousAt (hZ hx)
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).continuousAt.comp (f := ⇑e) hy
    · exact (continuous_apply (2 : Fin 3)).continuousAt.comp (f := ⇑e) hy
  have hc := (hz.isCompact.diff hv).image_of_continuousOn hr
  filter_upwards [hc.compl_mem_cocompact] with z hz'
  let w : Space 3 := ![a,z 0,z 1]
  have hw : w ∈ e.target := ht.symm ▸ mem_univ _
  have hx := e.map_target hw
  have hy : e.symm w ∈ Z := by
    have h' : u (e.symm w) k ≠ 0 := by rwa [hs] at hx
    have h₁ := (he _ hx).symm.trans (e.right_inv hw)
    exact (div_eq_iff h').mp (congrFun h₁ 0)
  have hin : e.symm w ∈ V := by
    by_contra h'
    apply hz'
    refine ⟨_,⟨hy,h'⟩,?_⟩
    unfold r
    rw [e.right_inv hw]
    ext i
    fin_cases i <;> rfl
  exact (show ∀ᶠ y in 𝓝 (e.symm w), g y = c from hin).self_of_nhds

theorem chart_nonzero [CompactSpace B] (hu : Projective u)
    (ht : BundleFrames U T)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (g : B → Space 2) (hg : Continuous g)
    (ha : ∀ i, g i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (g y)) (U i i))
    (c : Space 2) (hc : c ≠ 0) (k : Fin 4)
    (h : ∀ x, u x k = 0 → u x (k.succAbove 0) = 0 → ∀ᶠ y in 𝓝 x, g y = c)
    (x : B) (hx : u x k ≠ 0) : g x ≠ 0 := by
  obtain ⟨e,hs,he,eq⟩ := hu.2 k
  have hx' : x ∈ e.source := by rwa [hs]
  let a := e x 0
  let z₀ := (![e x 1,e x 2] : Space 2)
  let v := fun z : Space 2 => (![a,z 0,z 1] : Space 3)
  let l := e.symm ∘ v
  have hv (z : Space 2) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact coordinate 0 _
    · exact coordinate 1 _
  have hl : Continuous l := (continuousOn_univ.mp (he ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have h₁ : v z₀ = e x := by ext i;fin_cases i <;> rfl
  have h₂ : l z₀ = x := by unfold l;rw [Function.comp_apply,h₁,e.left_inv hx']
  suffices hn : (g ∘ l) z₀ ≠ 0 by simpa only [Function.comp_apply,h₂] using hn
  refine affine (g ∘ l) (hg.comp hl) c hc (plane_limit hu e k hs he eq a g c h) ?_ z₀
  intro z hz
  let i := l z
  have hi : l z ∈ (U i).source := (ht.1 i).1
  let w := l ⁻¹' (U i).source
  have hw : w ∈ 𝓝 z := (hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hi))
  refine ⟨fun p => T i (l p),w,hw,(ht.1 i).2.1.comp hl.continuousOn (fun _ h => h),
    fun y hy => (ht.1 i).2.2 _ hy,?_⟩
  have hev : v z ∈ e.target := he.symm ▸ mem_univ _
  obtain ⟨j,hj⟩ := hU i
  have h₃ := analytic_change (v := u) (i := k) (e := e)
    (fun y hy => ⟨by rwa [hs] at hy,eq y hy⟩) hj (e.symm (v z)) (e.map_target hev) hi
  rw [e.right_inv hev] at h₃
  have h₄ : AnalyticAt ℂ (fun p => U i (l p)) z := h₃.comp (hv z)
  apply ((ha i hz).comp (f := fun p => U i (l p)) (x := z) h₄).congr
  filter_upwards [hw] with y hy
  simp only [Function.comp_apply,(U i).left_inv (show l y ∈ (U i).source from hy)]

theorem line_test [T2Space B] [CompactSpace B] (hu : Projective u)
    (ht : BundleFrames U T)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (s : B → Space 2) (hs : Continuous s)
    (ha : ∀ i, s i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i i))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) (x : B) : s x ≠ 0 := by
  obtain ⟨c,g,hc,hg,h,he,he'⟩ := line_cut hu s hs hn
  have ht' (i : B) (hi : g i = 0) : AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (g y)) (U i i) := by
    have hi' := (he i).mp hi
    apply (ha i hi').congr
    have ht := (ht.1 i).1
    have h' : Tendsto (U i).symm (𝓝 (U i i)) (𝓝 i) := by
      simpa only [(U i).left_inv ht] using ((U i).continuousAt_symm ((U i).map_source ht)).tendsto
    filter_upwards [h'.eventually (he' i hi')] with z hz
    simp only [hz]
  by_cases hx : u x 0 = 0
  · by_cases hy : u x 1 = 0
    · exact hn x hx hy
    exact fun hz => chart_nonzero hu ht hU g hg ht' c hc 1 (fun y h₁ h₀ => h y h₀ h₁)
      x hy ((he x).mpr hz)
  exact fun hz => chart_nonzero hu ht hU g hg ht' c hc 0 (fun y h₀ h₁ => h y h₀ h₁)
    x hx ((he x).mpr hz)

theorem by_line [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  have hh := line_test hu ht hA.2.1 s hs (fun i _ => hd i i (ht.1 i).1) hn
  refine direction hv ht hA s hs hh ?_
  intro i x hx a b hb
  let f := fun z => (T i ((U i).symm z)).mulVec (s ((U i).symm z))
  have hf (j : Fin 2) : AnalyticAt ℂ (fun z => f z j) (U i x) :=
    (coordinate j _).comp (f := f) (hd i x hx)
  have he : f (U i x) b ≠ 0 := by unfold f;rwa [(U i).left_inv hx]
  exact ((hf a).div (hf b) he).differentiableAt

end ProjectiveLine

/-!
# Testing a section on an arbitrary projective line

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveLine including its dependencies and original credits.

The previous line argument only needs local frames at the zeros.
This property pulls back under projective changes of coordinates.
The homogeneous representatives are arbitrary and may be discontinuous,
so normalize in each chart to establish continuity and analyticity.
If there is even one zero then every line meets the zero set.
-/

namespace ProjectiveShear
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveInfinity ProjectiveLine Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem local_chart [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (ht : ∀ i, ∃ W ∈ 𝓝 i, ContinuousOn (T i) W ∧ ∀ y ∈ W, (T i y).det ≠ 0)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (g : B → Space 2) (hg : Continuous g)
    (ha : ∀ i, g i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (g y)) (U i i))
    (c : Space 2) (hc : c ≠ 0) (k : Fin 4)
    (h : ∀ x, u x k = 0 → u x (k.succAbove 0) = 0 → ∀ᶠ y in 𝓝 x, g y = c)
    (x : B) (hx : u x k ≠ 0) : g x ≠ 0 := by
  obtain ⟨e,hs,he,eq⟩ := hu.2 k
  have hx' : x ∈ e.source := by rwa [hs]
  let a := e x 0
  let z₀ := (![e x 1,e x 2] : Space 2)
  let v := fun z : Space 2 => (![a,z 0,z 1] : Space 3)
  let l := e.symm ∘ v
  have hv (z : Space 2) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact coordinate 0 _
    · exact coordinate 1 _
  have hl : Continuous l := (continuousOn_univ.mp (he ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have h₁ : v z₀ = e x := by ext i;fin_cases i <;> rfl
  have h₂ : l z₀ = x := by unfold l;rw [Function.comp_apply,h₁,e.left_inv hx']
  suffices hn : (g ∘ l) z₀ ≠ 0 by simpa only [Function.comp_apply,h₂] using hn
  refine affine (g ∘ l) (hg.comp hl) c hc (plane_limit hu e k hs he eq a g c h) ?_ z₀
  intro z hz
  let i := l z
  have hi : l z ∈ (U i).source := hcU i
  let w := l ⁻¹' (U i).source
  have hw : w ∈ 𝓝 z := (hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hi))
  obtain ⟨W,hW,hc',hd⟩ := ht i
  refine ⟨fun p => T i (l p),l ⁻¹' W,hl.continuousAt.preimage_mem_nhds hW,
    hc'.comp hl.continuousOn (fun _ h => h),fun y hy => hd _ hy,?_⟩
  have hev : v z ∈ e.target := he.symm ▸ mem_univ _
  obtain ⟨j,hj⟩ := hU i
  have h₃ := analytic_change (v := u) (i := k) (e := e)
    (fun y hy => ⟨by rwa [hs] at hy,eq y hy⟩) hj (e.symm (v z)) (e.map_target hev) hi
  rw [e.right_inv hev] at h₃
  have h₄ : AnalyticAt ℂ (fun p => U i (l p)) z := h₃.comp (hv z)
  apply ((ha i hz).comp (f := fun p => U i (l p)) (x := z) h₄).congr
  filter_upwards [hw] with y hy
  simp only [Function.comp_apply,(U i).left_inv (show l y ∈ (U i).source from hy)]

theorem local_test [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (ht : ∀ i, ∃ W ∈ 𝓝 i, ContinuousOn (T i) W ∧ ∀ y ∈ W, (T i y).det ≠ 0)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (s : B → Space 2) (hs : Continuous s)
    (ha : ∀ i, s i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i i))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) (x : B) : s x ≠ 0 := by
  obtain ⟨c,g,hc,hg,h,he,he'⟩ := line_cut hu s hs hn
  have ht' (i : B) (hi : g i = 0) : AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (g y)) (U i i) := by
    have hi' := (he i).mp hi
    apply (ha i hi').congr
    have ht := hcU i
    have h' : Tendsto (U i).symm (𝓝 (U i i)) (𝓝 i) := by
      simpa only [(U i).left_inv ht] using ((U i).continuousAt_symm ((U i).map_source ht)).tendsto
    filter_upwards [h'.eventually (he' i hi')] with z hz
    simp only [hz]
  by_cases hx : u x 0 = 0
  · by_cases hy : u x 1 = 0
    · exact hn x hx hy
    exact fun hz => local_chart hu hcU ht hU g hg ht' c hc 1 (fun y h₁ h₀ => h y h₀ h₁)
      x hy ((he x).mpr hz)
  exact fun hz => local_chart hu hcU ht hU g hg ht' c hc 0 (fun y h₀ h₁ => h y h₀ h₁)
    x hx ((he x).mpr hz)

theorem induced (hu : Projective u) (M : Space 4 ≃L[ℂ] Space 4) :
    ∃ φ : B → B, Function.Surjective φ ∧ Continuous φ ∧
      ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x) := by
  have he (x : B) := represent hu (M (u x)) (M.map_ne_zero_iff.mpr (hu.1 x))
  choose φ hφ using he
  refine ⟨φ,?_,?_,hφ⟩
  · intro y
    obtain ⟨x,c,hc,hx⟩ := represent hu (M.symm (u y)) (M.symm.map_ne_zero_iff.mpr (hu.1 y))
    obtain ⟨t,ht,hx'⟩ := hφ x
    refine ⟨x,uniqueness hu _ _ (mul_ne_zero ht hc) ?_⟩
    rw [hx',hx,map_smul,M.apply_symm_apply,mul_smul]
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L,hL,hl⟩ := choose_coordinates hu
  obtain ⟨i,hi⟩ := hl x
  let w := fun z : Space 3 => i.insertNth (α := fun _ => ℂ) 1 z
  have hw : ContinuousAt (fun y => M (w (L x y))) x :=
    M.continuous.continuousAt.comp
      ((insert_analytic i (L x x)).continuousAt.comp ((L x).continuousAt (hL x)))
  apply continuous_projectiveAt hu φ _ x hw
  filter_upwards [(L x).open_source.mem_nhds (hL x)] with y hy
  obtain ⟨t,ht,he⟩ := hφ y
  have hn := (hi y hy).1
  refine ⟨t * u y i,mul_ne_zero ht hn,?_⟩
  have h : w (L x y) = (u y i)⁻¹ • u y := by
    rw [(hi y hy).2]
    exact normalize _ _ hn
  rw [he,h,map_smul,mul_smul,smul_inv_smul₀ hn]

theorem induced_analytic (M : Space 4 ≃L[ℂ] Space 4)
    (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x))
    {e f : OpenPartialHomeomorph B (Space 3)} {i j : Fin 4}
    (he : ∀ x ∈ e.source, u x i ≠ 0 ∧ e x = ratios (u x) i)
    (hf : ∀ x ∈ f.source, u x j ≠ 0 ∧ f x = ratios (u x) j)
    (x : B) (hx : x ∈ e.source) (hy : φ x ∈ f.source) :
    AnalyticAt ℂ (fun z => f (φ (e.symm z))) (e x) := by
  let w := fun z : Space 3 => i.insertNth (α := fun _ => ℂ) 1 z
  have hw (y : B) (h : y ∈ e.source) : ∃ c : ℂ, c ≠ 0 ∧ M (w (e y)) = c • u (φ y) := by
    obtain ⟨t,ht,he'⟩ := hφ y
    have hn := (he y h).1
    have h' : w (e y) = (u y i)⁻¹ • u y := by
      rw [(he y h).2]
      exact normalize _ _ hn
    refine ⟨(u y i)⁻¹ * t⁻¹,mul_ne_zero (inv_ne_zero hn) (inv_ne_zero ht),?_⟩
    rw [h',map_smul,he',mul_smul,inv_smul_smul₀ ht]
  have hn : M (w (e x)) j ≠ 0 := by
    obtain ⟨c,hc',h⟩ := hw x hx
    rw [h,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hc' (hf _ hy).1
  have ha : AnalyticAt ℂ (fun z => M (w z)) (e x) :=
    (M.toContinuousLinearMap.analyticAt _).comp (insert_analytic _ _)
  apply ((ratios_analytic _ j hn).comp (f := fun z => M (w z)) ha).congr
  have ht := e.map_source hx
  have ht' : φ (e.symm (e x)) ∈ f.source := by rwa [e.left_inv hx]
  filter_upwards [e.open_target.mem_nhds ht,
    (hc.continuousAt.comp (e.continuousAt_symm ht)).preimage_mem_nhds (f.open_source.mem_nhds ht')] with z hz hz'
  obtain ⟨c,hc',h⟩ := hw _ (e.map_target hz)
  rw [e.right_inv hz] at h
  change ratios (M (w z)) j = f (φ (e.symm z))
  rw [h,scale_ratios _ _ hc']
  exact (hf _ hz').2.symm

def LocalSection (U : B → OpenPartialHomeomorph B (Space 3)) (s : B → Space 2) :=
  Continuous s ∧ ∀ i, s i = 0 → ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 i ∧
    ContinuousOn G W ∧ (∀ y ∈ W, (G y).det ≠ 0) ∧
    AnalyticAt ℂ (fun z => let y := (U i).symm z
      (G y).mulVec (s y)) (U i i)

theorem local_of_bundle (ht : BundleFrames U T)
    {s : B → Space 2} (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x)) : LocalSection U s :=
  ⟨hs,fun i _ => ⟨T i,(U i).source,(U i).open_source.mem_nhds (ht.1 i).1,
    (ht.1 i).2.1,(ht.1 i).2.2,hd i i (ht.1 i).1⟩⟩

theorem pullback (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s)
    (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x)) :
    LocalSection U (s ∘ φ) := by
  refine ⟨hs.1.comp hc,?_⟩
  intro x hx
  obtain ⟨G,W,hw,hg,hn,ha⟩ := hs.2 (φ x) hx
  refine ⟨G ∘ φ,φ ⁻¹' W,hc.continuousAt.preimage_mem_nhds hw,
    hg.comp hc.continuousOn (fun _ h => h),fun _ h => hn _ h,?_⟩
  obtain ⟨i,hi⟩ := hU x
  obtain ⟨j,hj⟩ := hU (φ x)
  have ht := induced_analytic M φ hc hφ hi hj x (hcU x) (hcU (φ x))
  have he : (U x).symm (U x x) = x := (U x).left_inv (hcU x)
  have he' : Tendsto (fun z => φ ((U x).symm z)) (𝓝 (U x x)) (𝓝 (φ x)) := by
    simpa only [Function.comp_apply,he] using! (hc.continuousAt.comp
      ((U x).continuousAt_symm ((U x).map_source (hcU x)))).tendsto
  have ht' : U (φ x) (φ x) = U (φ x) (φ ((U x).symm (U x x))) := by rw [he]
  rw [ht'] at ha
  apply (ha.comp (f := fun z => U (φ x) (φ ((U x).symm z))) ht).congr
  filter_upwards [he'.eventually ((U (φ x)).open_source.mem_nhds (hcU (φ x)))] with z hz
  simp only [Function.comp_apply,(U (φ x)).left_inv hz]

theorem test [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ x, s x = 0) :
    ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 := by
  have hh (i : B) : ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 i ∧
      ContinuousOn G W ∧ (∀ y ∈ W, (G y).det ≠ 0) ∧
      (s i = 0 → AnalyticAt ℂ (fun z => let y := (U i).symm z
        (G y).mulVec (s y)) (U i i)) := by
    by_cases h : s i = 0
    · obtain ⟨G,W,hw,hg,hn,ha⟩ := hs.2 i h
      exact ⟨G,W,hw,hg,hn,fun _ => ha⟩
    exact ⟨fun _ => 1,univ,univ_mem,continuousOn_const,by simp,fun he => (h he).elim⟩
  choose G W hw hg hn ha using hh
  by_contra! h
  obtain ⟨x,hx⟩ := hz
  exact local_test hu hcU (T := G) (fun i => ⟨W i,hw i,hg i,hn i⟩) hU s hs.1 ha h x hx

theorem move_point (hu : Projective u) (x y : B) :
    ∃ (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B), φ x = y ∧ Function.Surjective φ ∧
      Continuous φ ∧ ∀ a, ∃ t : ℂ, t ≠ 0 ∧ u (φ a) = t • M (u a) := by
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ _ (u x) (hu.1 x)
  let g := LinearEquiv.toSpanNonzeroSingleton ℂ _ (u y) (hu.1 y)
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  have hl := hL (f 1)
  rw [LinearEquiv.trans_apply,f.symm_apply_apply] at hl
  have he : L (u x) = u y := by
    simpa [f,g] using hl.symm
  let M := L.toContinuousLinearEquiv
  obtain ⟨φ,hs,hc,hφ⟩ := induced hu M
  refine ⟨M,φ,?_,hs,hc,hφ⟩
  obtain ⟨t,ht,he'⟩ := hφ x
  apply uniqueness hu _ _ ht
  exact he'.trans (congrArg (fun z => t • z) he)

theorem shear (w : Space 2) : ∃ M : Space 4 ≃L[ℂ] Space 4,
    ∀ v, M v = ![v 0 + w 0 * v 2, v 1 + w 1 * v 2, v 2, v 3] := by
  let L : Space 4 ≃ₗ[ℂ] Space 4 :=
    { toFun := fun v => ![v 0 + w 0 * v 2, v 1 + w 1 * v 2, v 2, v 3]
      invFun := fun v => ![v 0 - w 0 * v 2, v 1 - w 1 * v 2, v 2, v 3]
      left_inv := by intro v;ext i;fin_cases i <;> simp
      right_inv := by intro v;ext i;fin_cases i <;> simp
      map_add' := by intro a b;ext i;fin_cases i <;> simp <;> ring
      map_smul' := by intro c a;ext i;fin_cases i <;> simp <;> ring }
  exact ⟨L.toContinuousLinearEquiv,fun _ => rfl⟩

theorem incidence [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ x, s x = 0) (w : Space 2) :
    ∃ x, u x 0 = w 0 * u x 2 ∧ u x 1 = w 1 * u x 2 ∧ s x = 0 := by
  obtain ⟨M,hM⟩ := shear w
  obtain ⟨φ,hp,hc,hφ⟩ := induced hu M
  have hg := pullback hcU hU hs M φ hc hφ
  obtain ⟨y,hy⟩ := hz
  obtain ⟨a,rfl⟩ := hp y
  obtain ⟨x,h₀,h₁,hx⟩ := test hu hcU hU hg ⟨a,hy⟩
  obtain ⟨t,_,ht⟩ := hφ x
  refine ⟨φ x,?_,?_,hx⟩ <;> rw [ht,hM] <;> simp [h₀,h₁] <;> ring

theorem meets [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ x, s x = 0)
    (M : Space 4 ≃L[ℂ] Space 4) :
    ∃ x, M (u x) 0 = 0 ∧ M (u x) 1 = 0 ∧ s x = 0 := by
  obtain ⟨φ,hp,hc,hφ⟩ := induced hu M.symm
  have hg := pullback hcU hU hs M.symm φ hc hφ
  obtain ⟨y,hy⟩ := hz
  obtain ⟨a,rfl⟩ := hp y
  obtain ⟨x,h₀,h₁,hx⟩ := test hu hcU hU hg ⟨a,hy⟩
  obtain ⟨t,_,ht⟩ := hφ x
  refine ⟨φ x,?_,?_,hx⟩ <;> rw [ht,map_smul,M.apply_symm_apply] <;> simp [h₀,h₁]

theorem by_any_line [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (M : Space 4 ≃L[ℂ] Space 4)
    (hn : ∀ x, M (u x) 0 = 0 → M (u x) 1 = 0 → s x ≠ 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  apply by_line hu hv ht hA s hs hd
  intro x _ _ hx
  obtain ⟨y,h₀,h₁,hy⟩ := meets hu (fun i => (ht.1 i).1) hA.2.1
    (local_of_bundle ht hs hd) ⟨x,hx⟩ M
  exact hn y h₀ h₁ hy

end ProjectiveShear

/-!
# The line test for one holomorphic and one conjugate holomorphic equation

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveLine and its dependencies.

Assume that in suitable local continuous complex frames around its zeros
the section becomes analytic after conjugating its second component.
On an affine plane with compact zero set, the zeros are finite by analytic
elimination. Realize the local changes of frame by modifications supported
in disjoint neighborhoods, using paths in the complex general linear group.
Conjugate the second coordinate globally and apply the holomorphic zero
obstruction. The pencil argument shows that any nonempty zero set must
meet the line at infinity.
-/

namespace ProjectiveMixed
open OMA.S_mo_179573 Set Filter Topology
open scoped ComplexConjugate

open Polynomial in
theorem connect (M : Frame) (hm : M.det ≠ 0) :
    ∃ p : unitInterval → Frame, Continuous p ∧ p 0 = 1 ∧ p 1 = M ∧ ∀ t, (p t).det ≠ 0 := by
  let L := fun t : ℂ => (1-t) • (1 : Frame) + t • M
  have hl : Continuous L := by unfold L;fun_prop
  have h₀ : L 0 = 1 := by simp [L]
  have h₁ : L 1 = M := by simp [L]
  let q := fun i j => (1-X) * C ((1 : Frame) i j) + X * C (M i j)
  let P := q 0 0 * q 1 1 - q 0 1 * q 1 0
  have he (z : ℂ) : P.eval z = (L z).det := by
    simp only [P,q,eval_sub,eval_mul,eval_add,eval_one,eval_X,eval_C,Matrix.det_fin_two]
    rfl
  have hp : P ≠ 0 := by
    intro h
    have hh := he 0
    simp [h,h₀] at hh
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex];norm_num
  have hc := Set.Countable.isPathConnected_compl_of_one_lt_rank hr P.roots.toFinset.finite_toSet.countable
  have ha (t : ℂ) : t ∈ (↑P.roots.toFinset : Set ℂ)ᶜ ↔ (L t).det ≠ 0 := by
    simp [mem_roots hp,IsRoot,he]
  obtain ⟨γ,hγ⟩ := hc.joinedIn 0 ((ha _).mpr (by simp [h₀])) 1 ((ha _).mpr (by rwa [h₁]))
  exact ⟨L ∘ γ,hl.comp γ.continuous,by simp [h₀],by simp [h₁],fun t => (ha _).mp (hγ t)⟩

noncomputable def flip (x : Space 2) : Space 2 := ![x 0,conj (x 1)]

theorem flip_cont : Continuous flip := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply _
  · exact Complex.continuous_conj.comp (continuous_apply _)

@[simp] theorem flip_zero : flip 0 = 0 := by ext i;fin_cases i <;> simp [flip]

@[simp] theorem flip_flip (x : Space 2) : flip (flip x) = x := by
  ext i
  fin_cases i <;> simp [flip]

@[simp] theorem flip_eq (x : Space 2) : flip x = 0 ↔ x = 0 :=
  ⟨fun h => by simpa using congrArg flip h,fun h => by rw [h,flip_zero]⟩

theorem supported (x : Space 2) (U : Set (Space 2)) (hu : U ∈ 𝓝 x)
    (M : Frame) (hm : M.det ≠ 0) :
    ∃ (G : Space 2 → Frame) (K : Set (Space 2)), Continuous G ∧
      (∀ y, (G y).det ≠ 0) ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ᶠ y in 𝓝 x, G y = M) ∧ ∀ y ∉ K, G y = 1 := by
  obtain ⟨p,hp,h₀,h₁,hn⟩ := connect M hm
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hu
  have hr' := half_pos hr
  obtain ⟨b,hb,hb',hb''⟩ := exists_continuous_zero_one_of_isClosed
    (Metric.isOpen_ball (x := x) (ε := r/2)).isClosed_compl
    (Metric.isClosed_closedBall (x := x) (ε := r/2/2))
    (disjoint_left.mpr fun _ h₁ h₂ => h₁ (Metric.closedBall_subset_ball (half_lt_self hr') h₂))
  let c := fun y => (⟨b y,hb'' y⟩ : unitInterval)
  refine ⟨p ∘ c,Metric.closedBall x (r/2),hp.comp (b.continuous.subtype_mk _),fun _ => hn _,
    isCompact_closedBall _ _,(Metric.closedBall_subset_ball (half_lt_self hr)).trans he,?_,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x (half_pos hr')] with y hy
    have hy' : c y = 1 := Subtype.ext (hb' hy)
    rw [Function.comp_apply,hy',h₁]
  intro y hy
  have hy' : c y = 0 := Subtype.ext (hb (show y ∉ Metric.ball x (r/2) from
    fun h => hy (Metric.ball_subset_closedBall h)))
  rw [Function.comp_apply,hy',h₀]

lemma improve (f : Space 2 → Space 2) (hf : Continuous f) (x : Space 2)
    (Z : Set (Space 2)) (hz : Z.Finite) (hx : x ∉ Z)
    (T : Space 2 → Frame) {U : Set (Space 2)} (hu : U ∈ 𝓝 x)
    (ht : ContinuousOn T U) (hn : ∀ y ∈ U, (T y).det ≠ 0)
    (ha : AnalyticAt ℂ (fun y => flip ((T y).mulVec (f y))) x) :
    ∃ g : Space 2 → Space 2, Continuous g ∧ AnalyticAt ℂ (flip ∘ g) x ∧
      (∀ y, g y = 0 ↔ f y = 0) ∧ g =ᶠ[cocompact (Space 2)] f ∧
      ∀ z ∈ Z, g =ᶠ[𝓝 z] f := by
  have hv := inter_mem hu (hz.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨r,s,hr,hs,hs',hu',he,ho⟩ := ProjectivePerturb.localize x _ hv
  obtain ⟨G,K,hG,hGK,hK,hK',h₁,h₂⟩ := supported x _ hv (T x) (hn x (mem_of_mem_nhds hu))
  let g := fun y => (G y).mulVec ((T x)⁻¹.mulVec ((T (r y)).mulVec (f y)))
  have hx' := isUnit_iff_ne_zero.mpr (hn x (mem_of_mem_nhds hu))
  have h₀ (y : Space 2) (hy : y ∉ s ∪ K) : g y = f y := by
    unfold g
    rw [ho y (fun h => hy (.inl h)),h₂ y (fun h => hy (.inr h)),Matrix.one_mulVec,
      Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hx',Matrix.one_mulVec]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · have hc : Continuous (fun y => T (r y)) := ht.comp_continuous hr (fun y => (hu' y).1)
    exact hG.matrix_mulVec ((continuous_const (y := (T x)⁻¹)).matrix_mulVec (hc.matrix_mulVec hf))
  · apply ha.congr
    filter_upwards [he,h₁] with y hy hy'
    simp only [Function.comp_apply,g,hy',hy,Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hx',Matrix.one_mul]
  · intro y
    have hi := Matrix.mulVec_injective_of_isUnit
      (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hx'))
    have hj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hn _ (hu' y).1)))
    have hl := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hGK y)))
    constructor
    · intro hy
      apply hj
      apply hi
      apply hl
      rwa [Matrix.mulVec_zero,Matrix.mulVec_zero,Matrix.mulVec_zero]
    intro hy
    simp [g,hy]
  · filter_upwards [(hs.union hK).compl_mem_cocompact] with y hy
    exact h₀ y hy
  intro z hz'
  have hh : z ∈ (s ∪ K)ᶜ := fun h => ((union_subset hs' hK') h).2 hz'
  filter_upwards [(hs.union hK).isClosed.isOpen_compl.mem_nhds hh] with y hy
  exact h₀ y hy

lemma patch (f : Space 2 → Space 2) (hf : Continuous f)
    (Z : Set (Space 2)) (hz : Z.Finite)
    (h : ∀ x ∈ Z, ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => flip ((T y).mulVec (f y))) x)
    (s : Set (Space 2)) (hs : s.Finite) (he : s ⊆ Z) :
    ∃ g : Space 2 → Space 2, Continuous g ∧ (∀ y, g y = 0 ↔ f y = 0) ∧
      g =ᶠ[cocompact (Space 2)] f ∧ (∀ x ∈ s, AnalyticAt ℂ (flip ∘ g) x) ∧
      ∀ z ∈ Z, z ∉ s → g =ᶠ[𝓝 z] f := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨f,hf,fun _ => Iff.rfl,.rfl,by simp,fun _ _ _ => .rfl⟩
  | @insert x s hx hs ih =>
    have hsub := (Set.insert_subset_iff.mp he)
    obtain ⟨g,hg,hg₀,hgf,ha,heq⟩ := ih hsub.2
    obtain ⟨T,U,hU,hT,hn,ht⟩ := h x hsub.1
    have ht' : AnalyticAt ℂ (fun y => flip ((T y).mulVec (g y))) x := by
      apply ht.congr
      filter_upwards [heq x hsub.1 hx] with y hy
      simp only [hy]
    obtain ⟨k,hk,han,hk₀,hkg,he'⟩ := improve g hg x (Z \ {x}) hz.sdiff
      (fun h => h.2 rfl) T hU hT hn ht'
    refine ⟨k,hk,fun y => (hk₀ y).trans (hg₀ y),hkg.trans hgf,?_,?_⟩
    · intro y hy
      rcases mem_insert_iff.mp hy with rfl|hys
      · exact han
      apply (ha y hys).congr
      filter_upwards [he' y ⟨hsub.2 hys,fun hyx => hx ((show y = x from hyx) ▸ hys)⟩]
        with z hz' using congrArg flip hz'.symm
    intro y hy hy'
    exact (he' y ⟨hy,fun hyx => hy' (Or.inl hyx)⟩).trans (heq y hy (fun h => hy' (Or.inr h)))

theorem finite_obstruction (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (hz : {x | f x = 0}.Finite)
    (h : ∀ x, f x = 0 → ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => flip ((T y).mulVec (f y))) x)
    (x : Space 2) : f x ≠ 0 := by
  obtain ⟨g,hg,hg₀,hgf,ha,_⟩ := patch f hf _ hz h _ hz (Set.Subset.refl _)

  have hc' : flip c ≠ 0 := mt (flip_eq _).mp hc
  have h' : ∀ᶠ y in cocompact (Space 2), (flip ∘ g) y = flip c := by
    filter_upwards [hgf,hfc] with y hy hy' using congrArg flip (hy.trans hy')
  have he (y : Space 2) : (flip ∘ g) y = 0 ↔ f y = 0 := (flip_eq _).trans (hg₀ y)
  exact fun hx => ProjectivePerturb.holomorphic_zeros (flip ∘ g) (flip_cont.comp hg) _
    hc' h' (fun y hy => ha y ((he y).mp hy)) x ((he x).mpr hx)

open ProjectivePlane
theorem affine (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (h : ∀ x, f x = 0 → ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => flip ((T y).mulVec (f y))) x)
    (x : Space 2) : f x ≠ 0 := by
  refine finite_obstruction f hf c hc hfc ?_ h x
  have hk : IsCompact {z | f z = 0} := by
    obtain ⟨K,hK,he⟩ := mem_cocompact.mp hfc
    apply hK.of_isClosed_subset (isClosed_eq hf continuous_const)
    intro z hz
    by_contra h'
    exact hc ((show f z = c from he h').symm.trans hz)
  apply ProjectiveFinite.finite hk
  intro y hy
  obtain ⟨M,U,hU,_,hn,ha⟩ := h y hy
  let g := fun z => flip ((M z).mulVec (f z))
  have h₁ (i : Fin 2) : AnalyticAt ℂ (fun z => g z i) y :=
    (coordinate i _).comp (f := g) ha
  refine ⟨_,_,h₁ 0,h₁ 1,?_⟩
  filter_upwards [hU] with z hz
  constructor
  · intro h'
    simp only [g,show f z = 0 from h',Matrix.mulVec_zero,flip_zero,Pi.zero_apply,and_self]
  intro h'
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hn z hz))
  apply Matrix.mulVec_injective_of_isUnit hi
  rw [Matrix.mulVec_zero]
  apply (flip_eq _).mp
  ext i
  fin_cases i
  · exact h'.1
  · exact h'.2


open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveInfinity ProjectiveLine Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem local_chart [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (ht : ∀ i, ∃ W ∈ 𝓝 i, ContinuousOn (T i) W ∧ ∀ y ∈ W, (T i y).det ≠ 0)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (g : B → Space 2) (hg : Continuous g)
    (ha : ∀ i, g i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        flip ((T i y).mulVec (g y))) (U i i))
    (c : Space 2) (hc : c ≠ 0) (k : Fin 4)
    (h : ∀ x, u x k = 0 → u x (k.succAbove 0) = 0 → ∀ᶠ y in 𝓝 x, g y = c)
    (x : B) (hx : u x k ≠ 0) : g x ≠ 0 := by
  obtain ⟨e,hs,he,eq⟩ := hu.2 k
  have hx' : x ∈ e.source := by rwa [hs]
  let a := e x 0
  let z₀ := (![e x 1,e x 2] : Space 2)
  let v := fun z : Space 2 => (![a,z 0,z 1] : Space 3)
  let l := e.symm ∘ v
  have hv (z : Space 2) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact coordinate 0 _
    · exact coordinate 1 _
  have hl : Continuous l := (continuousOn_univ.mp (he ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have h₁ : v z₀ = e x := by ext i;fin_cases i <;> rfl
  have h₂ : l z₀ = x := by unfold l;rw [Function.comp_apply,h₁,e.left_inv hx']
  suffices hn : (g ∘ l) z₀ ≠ 0 by simpa only [Function.comp_apply,h₂] using hn
  refine affine (g ∘ l) (hg.comp hl) c hc (plane_limit hu e k hs he eq a g c h) ?_ z₀
  intro z hz
  let i := l z
  have hi : l z ∈ (U i).source := hcU i
  let w := l ⁻¹' (U i).source
  have hw : w ∈ 𝓝 z := (hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hi))
  obtain ⟨W,hW,hc',hd⟩ := ht i
  refine ⟨fun p => T i (l p),l ⁻¹' W,hl.continuousAt.preimage_mem_nhds hW,
    hc'.comp hl.continuousOn (fun _ h => h),fun y hy => hd _ hy,?_⟩
  have hev : v z ∈ e.target := he.symm ▸ mem_univ _
  obtain ⟨j,hj⟩ := hU i
  have h₃ := analytic_change (v := u) (i := k) (e := e)
    (fun y hy => ⟨by rwa [hs] at hy,eq y hy⟩) hj (e.symm (v z)) (e.map_target hev) hi
  rw [e.right_inv hev] at h₃
  have h₄ : AnalyticAt ℂ (fun p => U i (l p)) z := h₃.comp (hv z)
  apply ((ha i hz).comp (f := fun p => U i (l p)) (x := z) h₄).congr
  filter_upwards [hw] with y hy
  simp only [Function.comp_apply,(U i).left_inv (show l y ∈ (U i).source from hy)]

theorem local_test [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (ht : ∀ i, ∃ W ∈ 𝓝 i, ContinuousOn (T i) W ∧ ∀ y ∈ W, (T i y).det ≠ 0)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (s : B → Space 2) (hs : Continuous s)
    (ha : ∀ i, s i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        flip ((T i y).mulVec (s y))) (U i i))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) (x : B) : s x ≠ 0 := by
  obtain ⟨c,g,hc,hg,h,he,he'⟩ := line_cut hu s hs hn
  have ht' (i : B) (hi : g i = 0) : AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        flip ((T i y).mulVec (g y))) (U i i) := by
    have hi' := (he i).mp hi
    apply (ha i hi').congr
    have ht := hcU i
    have h' : Tendsto (U i).symm (𝓝 (U i i)) (𝓝 i) := by
      simpa only [(U i).left_inv ht] using ((U i).continuousAt_symm ((U i).map_source ht)).tendsto
    filter_upwards [h'.eventually (he' i hi')] with z hz
    simp only [hz]
  by_cases hx : u x 0 = 0
  · by_cases hy : u x 1 = 0
    · exact hn x hx hy
    exact fun hz => local_chart hu hcU ht hU g hg ht' c hc 1 (fun y h₁ h₀ => h y h₀ h₁)
      x hy ((he x).mpr hz)
  exact fun hz => local_chart hu hcU ht hU g hg ht' c hc 0 (fun y h₀ h₁ => h y h₀ h₁)
    x hx ((he x).mpr hz)

open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveInfinity ProjectiveLine Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

def MixedSection (U : B → OpenPartialHomeomorph B (Space 3)) (s : B → Space 2) :=
  Continuous s ∧ ∀ i, s i = 0 → ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 i ∧
    ContinuousOn G W ∧ (∀ y ∈ W, (G y).det ≠ 0) ∧
    AnalyticAt ℂ (fun z => let y := (U i).symm z
      flip ((G y).mulVec (s y))) (U i i)

theorem test [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : MixedSection U s) (hz : ∃ x, s x = 0) :
    ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 := by
  have hh (i : B) : ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 i ∧
      ContinuousOn G W ∧ (∀ y ∈ W, (G y).det ≠ 0) ∧
      (s i = 0 → AnalyticAt ℂ (fun z => let y := (U i).symm z
        flip ((G y).mulVec (s y))) (U i i)) := by
    by_cases h : s i = 0
    · obtain ⟨G,W,hw,hg,hn,ha⟩ := hs.2 i h
      exact ⟨G,W,hw,hg,hn,fun _ => ha⟩
    exact ⟨fun _ => 1,univ,univ_mem,continuousOn_const,by simp,fun he => (h he).elim⟩
  choose G W hw hg hn ha using hh
  by_contra! h
  obtain ⟨x,hx⟩ := hz
  exact local_test hu hcU (T := G) (fun i => ⟨W i,hw i,hg i,hn i⟩) hU s hs.1 ha h x hx

end ProjectiveMixed

/-!
# Intersecting a locally principal zero set with a small translate

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveShear and WikiProjectiveMixed with their original credits.

Suppose a continuous vector locally factors as a holomorphic scalar times a
continuous nonzero direction. Add the vector to the quaternionic rotation
of a small projective translate. Locally the two columns still form a basis
by compactness, so the resulting zeros are precisely the common zeros.
In these bases one component is holomorphic and one conjugate holomorphic.
Consequently any nonempty intersection also meets the distinguished line.
-/

namespace ProjectivePair
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveShear Filter Topology
open scoped ComplexConjugate
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

noncomputable def turn (a : Space 2) : Space 2 := ![-conj (a 1),conj (a 0)]
noncomputable def pair (a b : Space 2) : Frame := !![a 0,-conj (b 1);a 1,conj (b 0)]

theorem turn_cont : Continuous turn := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Complex.continuous_conj.comp (continuous_apply (1 : Fin 2))).neg
  · exact Complex.continuous_conj.comp (continuous_apply (0 : Fin 2))

theorem pair_cont : Continuous (fun z : Space 2 × Space 2 => pair z.1 z.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact (continuous_apply (0 : Fin 2)).comp (f := Prod.fst) continuous_fst
  · exact (Complex.continuous_conj.comp ((continuous_apply (1 : Fin 2)).comp (f := Prod.snd) continuous_snd)).neg
  · exact (continuous_apply (1 : Fin 2)).comp (f := Prod.fst) continuous_fst
  · exact Complex.continuous_conj.comp ((continuous_apply (0 : Fin 2)).comp (f := Prod.snd) continuous_snd)

open Complex in
theorem pair_det (a : Space 2) (hn : a ≠ 0) : (pair a a).det ≠ 0 := by
  have he : (pair a a).det = ((normSq (a 0) + normSq (a 1) : ℝ) : ℂ) := by
    simp [pair,Matrix.det_fin_two,neg_mul,mul_comm (starRingEnd ℂ (a 1)),mul_conj]
  rw [he,ofReal_ne_zero]
  intro h
  have h₀ := normSq_nonneg (a 0)
  have h₁ := normSq_nonneg (a 1)
  apply hn
  ext i
  fin_cases i
  · exact normSq_eq_zero.mp (by linarith : normSq (a 0) = 0)
  · exact normSq_eq_zero.mp (by linarith : normSq (a 1) = 0)

theorem pair_mul (a b : Space 2) (z w : ℂ) :
    (pair a b).mulVec ![z,conj w] = z • a + turn (w • b) := by
  ext i
  fin_cases i <;> simp [pair,turn,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem pair_eq (a b : Space 2) (h : (pair a b).det ≠ 0) (z w : ℂ) :
    z • a + turn (w • b) = 0 ↔ z • a = 0 ∧ w • b = 0 := by
  constructor
  · intro he
    have hi := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    have hv : (![z,conj w] : Space 2) = 0 := hi (by rw [pair_mul,he,Matrix.mulVec_zero])
    have hz : z = 0 := congrFun hv 0
    have hw : w = 0 := by simpa using (show conj w = 0 from congrFun hv 1)
    simp [hz,hw]
  rintro ⟨hz,hw⟩
  rw [hz,hw,zero_add]
  ext i
  fin_cases i <;> simp [turn]

theorem pair_inv (a b : Space 2) (h : (pair a b).det ≠ 0) (z w : ℂ) :
    ProjectiveMixed.flip ((pair a b)⁻¹.mulVec (z • a + turn (w • b))) = ![z,w] := by
  rw [← pair_mul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [ProjectiveMixed.flip]

def FactorAt (U : B → OpenPartialHomeomorph B (Space 3)) (s : B → Space 2)
    (r : B → Space 2) (f : B → ℂ) (x : B) : Prop :=
  ContinuousAt r x ∧ (∀ᶠ y in 𝓝 x, s y = f y • r y) ∧
    AnalyticAt ℂ (fun z => f ((U x).symm z)) (U x x)

def Principal (U : B → OpenPartialHomeomorph B (Space 3)) (s : B → Space 2) : Prop :=
  ∀ x, ∃ (r : B → Space 2) (f : B → ℂ), r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, FactorAt U s r f y

def Good (U : B → OpenPartialHomeomorph B (Space 3)) (s : B → Space 2) (x y : B) : Prop :=
  ∃ (r q : B → Space 2) (f g : B → ℂ), (pair (r x) (q y)).det ≠ 0 ∧
    (∀ᶠ a in 𝓝 x, FactorAt U s r f a) ∧ ∀ᶠ b in 𝓝 y, FactorAt U s q g b

theorem diagonal {s : B → Space 2} (h : Principal U s) (x : B) :
    ∀ᶠ z in 𝓝 (x,x), Good U s z.1 z.2 := by
  obtain ⟨r,f,hr,hf⟩ := h x
  have hc := hf.self_of_nhds.1
  have hh : ContinuousAt (fun z : B × B => (r z.1,r z.2)) (x,x) :=
    (hc.comp (f := Prod.fst) continuous_fst.continuousAt).prodMk (hc.comp (f := Prod.snd) continuous_snd.continuousAt)
  have hd : ContinuousAt (fun z : B × B => (pair (r z.1) (r z.2)).det) (x,x) :=
    pair_cont.matrix_det.continuousAt.comp (f := fun z : B × B => (r z.1,r z.2)) hh
  have he := eventually_eventually_nhds.mpr hf
  filter_upwards [hd.eventually_ne (pair_det _ hr),(continuous_fst.continuousAt (x := (x,x))).eventually he,
    (continuous_snd.continuousAt (x := (x,x))).eventually he] with z hz hz₁ hz₂
  exact ⟨r,r,f,f,hz,hz₁,hz₂⟩

theorem small [CompactSpace B] {s : B → Space 2} (h : Principal U s)
    (φ : ℂ → B → B) (hc : Continuous (Function.uncurry φ))
    (he : ∀ x, φ 0 x = x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x, Good U s x (φ t x) := by
  let S := {z : ℂ × B | Good U s z.2 (φ z.1 z.2)}
  have hs : ({0} : Set ℂ) ×ˢ (univ : Set B) ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    have hd : Tendsto (fun z : ℂ × B => (z.2,φ z.1 z.2)) (𝓝 (0,x)) (𝓝 (x,x)) := by
      simpa only [Function.uncurry_apply_pair,he] using!
        (continuous_snd.prodMk hc).continuousAt.tendsto (x := ((0 : ℂ),x))
    exact hd.eventually (diagonal h x)
  obtain ⟨A,D,ho,_,ha,hd,h'⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hs
  filter_upwards [ho.mem_nhds (ha (mem_singleton _))] with t ht x
  exact interior_subset (s := S) (a := (t,x)) (h' (show (t,x) ∈ A ×ˢ D from ⟨ht,hd (mem_univ _)⟩))

theorem factor_pull (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x))
    {s r : B → Space 2} {f : B → ℂ} {x : B} (h : FactorAt U s r f (φ x)) :
    FactorAt U (s ∘ φ) (r ∘ φ) (f ∘ φ) x := by
  obtain ⟨hr,hf,ha⟩ := h
  refine ⟨hr.comp hc.continuousAt,hc.continuousAt.eventually hf,?_⟩
  obtain ⟨i,hi⟩ := hU x
  obtain ⟨j,hj⟩ := hU (φ x)
  have ht := induced_analytic M φ hc hφ hi hj x (hcU x) (hcU (φ x))
  have he : (U x).symm (U x x) = x := (U x).left_inv (hcU x)
  have he' : Tendsto (fun z => φ ((U x).symm z)) (𝓝 (U x x)) (𝓝 (φ x)) := by
    simpa only [Function.comp_apply,he] using! (hc.continuousAt.comp
      ((U x).continuousAt_symm ((U x).map_source (hcU x)))).tendsto
  have ht' : U (φ x) (φ x) = U (φ x) (φ ((U x).symm (U x x))) := by rw [he]
  rw [ht'] at ha
  apply (ha.comp (f := fun z => U (φ x) (φ ((U x).symm z))) ht).congr
  filter_upwards [he'.eventually ((U (φ x)).open_source.mem_nhds (hcU (φ x)))] with z hz
  simp only [Function.comp_apply,(U (φ x)).left_inv hz]

theorem principal_pull (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x))
    {s : B → Space 2} (hs : Principal U s) : Principal U (s ∘ φ) := by
  intro x
  obtain ⟨r,f,hr,hf⟩ := hs (φ x)
  refine ⟨r ∘ φ,f ∘ φ,hr,?_⟩
  filter_upwards [hc.continuousAt.eventually hf] with y hy
  exact factor_pull hcU hU M φ hc hφ hy

theorem local_pair {s t r q : B → Space 2} {f g : B → ℂ} {x : B}
    (hx : x ∈ (U x).source)
    (hr : ∀ᶠ y in 𝓝 x, FactorAt U s r f y)
    (hq : ∀ᶠ y in 𝓝 x, FactorAt U t q g y)
    (hn : (pair (r x) (q x)).det ≠ 0) :
    ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 x ∧ ContinuousOn G W ∧
      (∀ y ∈ W, (G y).det ≠ 0) ∧
      AnalyticAt ℂ (fun z => let y := (U x).symm z
        ProjectiveMixed.flip ((G y).mulVec (s y + turn (t y)))) (U x x) := by
  let L := fun y => pair (r y) (q y)
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt L y := by
    filter_upwards [hr,hq] with y hy hy'
    exact pair_cont.continuousAt.comp (f := fun z => (r z,q z)) (hy.1.prodMk hy'.1)
  have hd : ContinuousAt (fun y => (L y).det) x :=
    (continuous_id (X := Frame)).matrix_det.continuousAt.comp (f := L) hc.self_of_nhds
  have hh := hd.eventually_ne hn
  obtain ⟨W,hw,h⟩ := (hc.and hh).exists_mem
  have hn' : ∀ y ∈ W, (L y).det ≠ 0 := fun y hy => (h y hy).2
  refine ⟨fun y => (L y)⁻¹,W,hw,continuous_inversion L W
    (fun y hy => (h y hy).1.continuousWithinAt) hn',?_,?_⟩
  · intro y hy
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (hn' y hy)
  have h₀ := hr.self_of_nhds
  have h₁ := hq.self_of_nhds
  have ha : AnalyticAt ℂ (fun z => ![f ((U x).symm z),g ((U x).symm z)]) (U x x) := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact h₀.2.2
    · exact h₁.2.2
  apply ha.congr
  have ht : Tendsto (U x).symm (𝓝 (U x x)) (𝓝 x) := by
    simpa only [(U x).left_inv hx] using ((U x).continuousAt_symm ((U x).map_source hx)).tendsto
  filter_upwards [ht.eventually h₀.2.1,ht.eventually h₁.2.1,ht.eventually hh] with z hz hz' he
  simp only [hz,hz']
  exact (pair_inv _ _ he _ _).symm

theorem mixed (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x))
    {s : B → Space 2} (hs : Continuous s) (h : ∀ x, Good U s x (φ x)) :
    ∃ a : B → Space 2, ProjectiveMixed.MixedSection U a ∧
      ∀ x, a x = 0 ↔ s x = 0 ∧ s (φ x) = 0 := by
  refine ⟨fun x => s x + turn (s (φ x)),⟨hs.add (turn_cont.comp (hs.comp hc)),?_⟩,?_⟩
  · intro x _
    obtain ⟨r,q,f,g,hn,hr,hq⟩ := h x
    have hh : ∀ᶠ y in 𝓝 x, FactorAt U (s ∘ φ) (q ∘ φ) (g ∘ φ) y := by
      filter_upwards [hc.continuousAt.eventually hq] with y hy
      exact factor_pull hcU hU M φ hc hφ hy
    have hlocal := local_pair (s := s) (t := s ∘ φ) (r := r) (q := q ∘ φ) (f := f) (g := g ∘ φ) (hcU x) hr hh hn
    simp only [Function.comp_apply] at hlocal
    exact hlocal
  intro x
  obtain ⟨r,q,f,g,hn,hr,hq⟩ := h x
  change s x + turn (s (φ x)) = 0 ↔ _
  rw [hr.self_of_nhds.2.1.self_of_nhds,hq.self_of_nhds.2.1.self_of_nhds]
  exact pair_eq _ _ hn _ _

theorem intersection [CompactSpace B] [T2Space B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s)
    (M : ℂ → Space 4 ≃L[ℂ] Space 4) (φ : ℂ → B → B)
    (hc : Continuous (Function.uncurry φ)) (he : ∀ x, φ 0 x = x)
    (hφ : ∀ t x, ∃ c : ℂ, c ≠ 0 ∧ u (φ t x) = c • M t (u x)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (∃ x, s x = 0 ∧ s (φ t x) = 0) →
      ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ s (φ t x) = 0 := by
  filter_upwards [small hp φ hc he] with t ht
  rintro ⟨x,hx⟩
  have ht' : Continuous (φ t) :=
    hc.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,ha'⟩ := mixed hcU hU (M t) _ ht' (hφ t) hs ht
  obtain ⟨y,h₀,h₁,hy⟩ := ProjectiveMixed.test hu hcU hU ha ⟨x,(ha' x).mpr hx⟩
  exact ⟨y,h₀,h₁,(ha' y).mp hy⟩

end ProjectivePair

/-!
# A nontrivial section with locally principal zeros cannot vanish

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectivePair with its dependencies and original credits.

Take a continuous vector valued map on projective three-space which
locally factors as a holomorphic scalar times a continuous nonzero vector.
Move a nonzero value to the vertex at infinity on the distinguished line.
The zeros on that line are now finite. A small shear acts by translation
on the affine part of the line, and fixes another line pointwise.
If there is any zero then there is a fixed zero. The intersection theorem
forces every small translation to be a difference between two line zeros,
an impossibility. Apply this to holomorphic sections of a bundle.
-/

namespace ProjectivePrincipal
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveShear ProjectivePair Filter Topology
open scoped ComplexConjugate
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem family (hu : Projective u) (M : ℂ → Space 4 ≃L[ℂ] Space 4)
    (hm : Continuous (fun z : ℂ × Space 4 => M z.1 z.2))
    (he : ∀ w, M 0 w = w) :
    ∃ φ : ℂ → B → B, Continuous (Function.uncurry φ) ∧ (∀ x, φ 0 x = x) ∧
      ∀ t x, ∃ c : ℂ, c ≠ 0 ∧ u (φ t x) = c • M t (u x) := by
  choose φ _ _ hφ using fun t => induced hu (M t)
  refine ⟨φ,?_,?_,hφ⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    obtain ⟨L,hL,hl⟩ := choose_coordinates hu
    obtain ⟨i,hi⟩ := hl x
    let w := fun z : Space 3 => i.insertNth (α := fun _ => ℂ) 1 z
    have h₁ : ContinuousAt (fun q : ℂ × B => w (L x q.2)) (t,x) :=
      (show ContinuousAt (fun y => w (L x y)) x from
        (insert_analytic i (L x x)).continuousAt.comp (f := ⇑(L x)) ((L x).continuousAt (hL x))).comp
          (f := Prod.snd) (x := (t,x)) continuous_snd.continuousAt
    have hw : ContinuousAt (fun q : ℂ × B => M q.1 (w (L x q.2))) (t,x) :=
      hm.continuousAt.comp (f := fun q : ℂ × B => (q.1,w (L x q.2)))
        (continuous_fst.continuousAt.prodMk h₁)
    apply continuous_projectiveAt hu _ _ _ hw
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((L x).open_source.mem_nhds (hL x))] with q hy
    obtain ⟨c,hc,hq⟩ := hφ q.1 q.2
    have hn := (hi q.2 hy).1
    refine ⟨c * u q.2 i,mul_ne_zero hc hn,?_⟩
    have h : w (L x q.2) = (u q.2 i)⁻¹ • u q.2 := by
      rw [(hi q.2 hy).2]
      exact normalize _ _ hn
    rw [Function.uncurry_apply_pair,hq,h,map_smul,mul_smul,smul_inv_smul₀ hn]
  intro x
  obtain ⟨c,hc,h⟩ := hφ 0 x
  exact uniqueness hu _ _ hc (by rwa [he] at h)

theorem shift :
    ∃ M : ℂ → Space 4 ≃L[ℂ] Space 4, Continuous (fun z : ℂ × Space 4 => M z.1 z.2) ∧
      ∀ t v, M t v = ![v 0,v 1,v 2,v 3 + t * (v 2 - v 1)] := by
  let L : ℂ → Space 4 ≃ₗ[ℂ] Space 4 := fun t =>
    { toFun := fun v => ![v 0,v 1,v 2,v 3 + t * (v 2 - v 1)]
      invFun := fun v => ![v 0,v 1,v 2,v 3 - t * (v 2 - v 1)]
      left_inv := by intro v;ext i;fin_cases i <;> simp
      right_inv := by intro v;ext i;fin_cases i <;> simp
      map_add' := by intro a b;ext i;fin_cases i <;> simp;ring
      map_smul' := by intro c a;ext i;fin_cases i <;> simp;ring }
  refine ⟨fun t => (L t).toContinuousLinearEquiv,?_,fun _ _ => rfl⟩
  change Continuous (fun z : ℂ × Space 4 => ![z.2 0,z.2 1,z.2 2,z.2 3 + z.1 * (z.2 2 - z.2 1)])
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem meets [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s)
    (hz : ∃ x, s x = 0) :
    ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 := by
  obtain ⟨x,hx⟩ := hz
  have h := intersection hu hcU hU hs hp (fun _ => ContinuousLinearEquiv.refl ℂ _)
    (fun _ => id) continuous_snd (fun _ => rfl)
    (fun _ y => ⟨1,one_ne_zero,(one_smul ℂ (u y)).symm⟩)
  obtain ⟨y,h₀,h₁,hy,_⟩ := h.self_of_nhds ⟨x,hx,hx⟩
  exact ⟨y,h₀,h₁,hy⟩

theorem fixed_zero [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s)
    (hz : ∃ x, s x = 0) :
    ∃ x, u x 2 = u x 1 ∧ s x = 0 := by
  obtain ⟨M,hM⟩ := shear ![0,1]
  obtain ⟨φ,hp',hc,hφ⟩ := induced hu M
  have hg := principal_pull hcU hU M φ hc hφ hp
  obtain ⟨y,hy⟩ := hz
  obtain ⟨a,rfl⟩ := hp' y
  obtain ⟨x,_,h₁,hx⟩ := meets hu hcU hU (hs.comp hc) hg ⟨a,hy⟩
  obtain ⟨t,_,ht⟩ := hφ x
  refine ⟨φ x,?_,hx⟩
  rw [ht,hM]
  simp [h₁]

theorem common [CompactSpace B] [T2Space B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s) (hz : ∃ x, s x = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ x y, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ s y = 0 ∧
      ∃ c : ℂ, c ≠ 0 ∧ u y = c • (![0,0,u x 2,u x 3 + t * u x 2] : Space 4) := by
  obtain ⟨M,hm,hM⟩ := shift
  have he (w : Space 4) : M 0 w = w := by
    rw [hM]
    ext i
    fin_cases i <;> simp
  obtain ⟨φ,hc,h₀,hφ⟩ := family hu M hm he
  obtain ⟨a,ha,ha'⟩ := fixed_zero hu hcU hU hs hp hz
  filter_upwards [intersection hu hcU hU hs hp M φ hc h₀ hφ] with t ht
  have he' : φ t a = a := by
    obtain ⟨c,hc',h⟩ := hφ t a
    apply uniqueness hu _ _ hc'
    rw [h,hM]
    congr 1
    ext i
    fin_cases i <;> simp [ha]
  obtain ⟨x,h₁,h₂,hx,hy⟩ := ht ⟨a,ha',by rwa [he']⟩
  obtain ⟨c,hc',h⟩ := hφ t x
  refine ⟨x,φ t x,h₁,h₂,hx,hy,c,hc',?_⟩
  rw [h,hM,h₁,h₂,sub_zero]

theorem compact_scalar (S : Set ℂ) (hc : IsCompact S)
    (h : ∀ z ∈ S, ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ f w = 0) :
    S.Finite := by
  have hcl : IsClosed (interior S) := by
    rw [isClosed_iff_frequently]
    intro z hz
    have hs : z ∈ S := isClosed_iff_frequently.mp hc.isClosed z
      (hz.mono fun _ h => interior_subset h)
    obtain ⟨f,hf,he⟩ := h z hs
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with he' | he'
    · apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [he,he'] with w hw hw' using hw.mpr hw'
    by_contra hn
    apply hz
    filter_upwards [he,eventually_nhdsWithin_iff.mp he'] with w hw hw'
    intro hh
    by_cases heq : w = z
    · exact hn (heq ▸ hh)
    exact hw' heq (hw.mp (interior_subset hh))
  have hnt (z : ℂ) : z ∉ interior S := by
    intro hz
    have he := IsClopen.eq_univ (s := interior S) ⟨hcl,isOpen_interior⟩ ⟨z,hz⟩
    obtain ⟨w,hw⟩ := Filter.nonempty_of_mem hc.compl_mem_cocompact
    exact hw (interior_subset (show w ∈ interior S by rw [he];trivial))
  apply hc.finite
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  rw [inf_principal_eq_bot]
  obtain ⟨f,hf,he⟩ := h z hz
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hh | hh
  · exfalso
    apply hnt z
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [he,hh] with w hw hw' using hw.mpr hw'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hh] with w hw hw' using fun h => hw' (hw.mp h)

theorem finite_on_line [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0) :
    {z : ℂ | ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ u x 3 / u x 2 = z}.Finite := by
  obtain ⟨e,he,ht,heq⟩ := hu.2 2
  let K := {x | u x 0 = 0} ∩ {x | u x 1 = 0} ∩ {x | s x = 0}
  have hk : IsClosed K := ((closed_zero hu _).inter (closed_zero hu _)).inter
    (isClosed_eq hs continuous_const)
  have hsub : K ⊆ e.source := by
    rintro x ⟨⟨h₀,h₁⟩,hx⟩
    rw [he]
    exact fun h => hn x h₀ h₁ h hx
  let S := (fun x => e x 2) '' K
  have hc : IsCompact S := hk.isCompact.image_of_continuousOn
    ((continuous_apply _).comp_continuousOn (e.continuousOn.mono hsub))
  have he' (x : B) (hx : x ∈ K) : e x 2 = u x 3 / u x 2 := by rw [heq x (hsub hx)];rfl
  suffices hf : S.Finite by
    apply hf.subset
    rintro _ ⟨x,h₀,h₁,hx,rfl⟩
    exact ⟨x,⟨⟨h₀,h₁⟩,hx⟩,he' x ⟨⟨h₀,h₁⟩,hx⟩⟩
  let v := fun z : ℂ => (![0,0,z] : Space 3)
  let l := e.symm ∘ v
  have hv (z : ℂ) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_id
  have hl : Continuous l := (continuousOn_univ.mp (ht ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have hvt (z : ℂ) : v z ∈ e.target := ht.symm ▸ mem_univ _
  have eq (z : ℂ) : z ∈ S ↔ s (l z) = 0 := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : v (e x 2) = e x := by
        rw [heq x (hsub hx)]
        ext i
        fin_cases i
        · exact (div_eq_zero_iff.mpr (Or.inl (show u x 0 = 0 from hx.1.1) :
            u x 0 = 0 ∨ u x 2 = 0)).symm
        · exact (div_eq_zero_iff.mpr (Or.inl (show u x 1 = 0 from hx.1.2) :
            u x 1 = 0 ∨ u x 2 = 0)).symm
        · rfl
      unfold l
      rw [Function.comp_apply,hh,e.left_inv (hsub hx)]
      exact hx.2
    intro hz
    have hx := e.map_target (hvt z)
    have h₂ : u (l z) 2 ≠ 0 := by rwa [he] at hx
    have h := (heq _ hx).symm.trans (e.right_inv (hvt z))
    refine ⟨l z,⟨⟨?_,?_⟩,hz⟩,congrFun (e.right_inv (hvt z)) 2⟩
    · exact ((div_eq_iff h₂).mp (show u (l z) 0 / u (l z) 2 = 0 from congrFun h 0)).trans
        (zero_mul _)
    exact ((div_eq_iff h₂).mp (show u (l z) 1 / u (l z) 2 = 0 from congrFun h 1)).trans
      (zero_mul _)
  apply compact_scalar S hc
  intro z _
  let i := l z
  obtain ⟨r,f,hr,hf⟩ := hp i
  have hh := hf.self_of_nhds
  obtain ⟨j,hj⟩ := hU i
  have ha := analytic_change (v := u) (i := 2) (e := e)
    (fun x hx => ⟨by rwa [he] at hx,heq x hx⟩) hj _ (e.map_target (hvt z)) (hcU i)
  rw [e.right_inv (hvt z)] at ha
  have ha' : AnalyticAt ℂ (fun w => U i (l w)) z := ha.comp (hv z)
  refine ⟨f ∘ l,?_,?_⟩
  · apply (hh.2.2.comp (f := fun w => U i (l w)) (x := z) ha').congr
    filter_upwards [hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds (hcU i))]
      with w hw
    simp only [Function.comp_apply,(U i).left_inv (show l w ∈ (U i).source from hw)]
  filter_upwards [hl.continuousAt.eventually hh.2.1,
    hl.continuousAt.eventually (hh.1.eventually_ne hr)] with w hw hw'
  rw [eq w,hw,smul_eq_zero,or_iff_left hw']
  rfl

theorem at_vertex [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0)
    (x : B) : s x ≠ 0 := by
  intro hx
  let S := {z : ℂ | ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ u x 3 / u x 2 = z}
  have hf : S.Finite := finite_on_line hu hcU hU hs hp hn
  let d := fun p : ℂ × ℂ => p.2 - p.1
  have hm : d '' (S ×ˢ S) ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [common hu hcU hU hs hp ⟨x,hx⟩] with t ht
    obtain ⟨a,b,h₀,h₁,ha,hb,c,hc,he⟩ := ht
    have h₂ : u a 2 ≠ 0 := fun h => hn a h₀ h₁ h ha
    have hb₀ : u b 0 = 0 := by simp [he]
    have hb₁ : u b 1 = 0 := by simp [he]
    refine ⟨(u a 3 / u a 2,u b 3 / u b 2),
      ⟨⟨a,h₀,h₁,ha,rfl⟩,⟨b,hb₀,hb₁,hb,rfl⟩⟩,?_⟩
    simp [d,he]
    field_simp
    ring
  exact infinite_of_mem_nhds _ hm ((hf.prod hf).image d)

theorem nowhere [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : Principal U s)
    (hn : ∃ y, s y ≠ 0) (x : B) : s x ≠ 0 := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨e,he,ht,heq⟩ := hu.2 3
  let p := e.symm 0
  have hh (x : B) (h₀ : u x 0 = 0) (h₁ : u x 1 = 0) (h₂ : u x 2 = 0) : x = p := by
    have h₃ : u x 3 ≠ 0 := by
      intro h
      apply hu.1 x
      ext i
      fin_cases i <;> assumption
    have hx : x ∈ e.source := by rwa [he]
    have he' : e x = 0 := by
      rw [heq _ hx]
      ext i
      fin_cases i
      · exact (div_eq_zero_iff.mpr (Or.inl h₀ : u x 0 = 0 ∨ u x 3 = 0))
      · exact (div_eq_zero_iff.mpr (Or.inl h₁ : u x 1 = 0 ∨ u x 3 = 0))
      · exact (div_eq_zero_iff.mpr (Or.inl h₂ : u x 2 = 0 ∨ u x 3 = 0))
    unfold p
    rw [← he',e.left_inv hx]
  obtain ⟨M,φ,hpy,hp',hc,hφ⟩ := move_point hu p y
  have hg := principal_pull hcU hU M φ hc hφ hp
  have hv (a : B) (h₀ : u a 0 = 0) (h₁ : u a 1 = 0) (h₂ : u a 2 = 0) :
      (s ∘ φ) a ≠ 0 := by rw [Function.comp_apply,hh a h₀ h₁ h₂,hpy];exact hy
  obtain ⟨z,rfl⟩ := hp' x
  exact at_vertex hu hcU hU (hs.comp hc) hg hv z

theorem by_principal [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hp : Principal U s) (hn : ∃ y, s y ≠ 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  apply by_line hu hv ht hA s hs hd
  exact fun x _ _ => nowhere hu (fun i => (ht.1 i).1) hA.2.1 hs hp hn x

end ProjectivePrincipal

/-!
# The nonprincipal locus meets each plane through a point off the zero set

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectivePrincipal with its dependencies and original credits.

Call a point regular if the vector locally factors as an analytic scalar
times a continuous nonzero vector. In the translate argument it suffices
to have this property along the plane containing the test and fixed lines.
Thus if a section has any zero, every plane through a nonzero point contains
a nonregular point. In particular for a nontrivial section the nonregular
locus is uncountable whenever the zero set is nonempty. Use a one-parameter
family of planes in which each nonregular point occurs at most twice.
-/

namespace ProjectiveBaseLocus
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveShear ProjectivePair Filter Topology
open scoped ComplexConjugate
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem plane_chart [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (ht : ∀ i, u i 0 = 0 → ∃ W ∈ 𝓝 i, ContinuousOn (T i) W ∧ ∀ y ∈ W, (T i y).det ≠ 0)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (g : B → Space 2) (hg : Continuous g)
    (ha : ∀ i, u i 0 = 0 → g i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        ProjectiveMixed.flip ((T i y).mulVec (g y))) (U i i))
    (c : Space 2) (hc : c ≠ 0) 
    (h : ∀ x, u x 0 = 0 → u x 1 = 0 → ∀ᶠ y in 𝓝 x, g y = c)
    (x : B) (hx₀ : u x 0 = 0) (hx : u x 1 ≠ 0) : g x ≠ 0 := by
  obtain ⟨e,hs,he,eq⟩ := hu.2 1
  have hx' : x ∈ e.source := by rwa [hs]
  let a := e x 0
  let z₀ := (![e x 1,e x 2] : Space 2)
  let v := fun z : Space 2 => (![a,z 0,z 1] : Space 3)
  let l := e.symm ∘ v
  have hv (z : Space 2) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact coordinate 0 _
    · exact coordinate 1 _
  have hl : Continuous l := (continuousOn_univ.mp (he ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have h₁ : v z₀ = e x := by ext i;fin_cases i <;> rfl
  have h₂ : l z₀ = x := by unfold l;rw [Function.comp_apply,h₁,e.left_inv hx']
  suffices hn : (g ∘ l) z₀ ≠ 0 by simpa only [Function.comp_apply,h₂] using hn
  refine ProjectiveMixed.affine (g ∘ l) (hg.comp hl) c hc (plane_limit hu e 1 hs he eq a g c (fun y h₁ h₀ => h y h₀ h₁)) ?_ z₀
  intro z hz
  let i := l z
  have hi : l z ∈ (U i).source := hcU i
  let w := l ⁻¹' (U i).source
  have hw : w ∈ 𝓝 z := (hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hi))
  have hev : v z ∈ e.target := he.symm ▸ mem_univ _
  have hi' : u i 0 = 0 := by
    have ha' : a = 0 := by
      unfold a
      rw [eq _ hx']
      exact div_eq_zero_iff.mpr (.inl hx₀)
    have h' := (eq _ (e.map_target hev)).symm.trans (e.right_inv hev)
    have hd' : u i 0 / u i 1 = a := congrFun h' 0
    have hn : u i 1 ≠ 0 := by
      have hh := e.map_target hev
      rwa [hs] at hh
    exact (div_eq_zero_iff.mp (hd'.trans ha')).resolve_right hn
  obtain ⟨W,hW,hc',hd⟩ := ht i hi'
  refine ⟨fun p => T i (l p),l ⁻¹' W,hl.continuousAt.preimage_mem_nhds hW,
    hc'.comp hl.continuousOn (fun _ h => h),fun y hy => hd _ hy,?_⟩
  obtain ⟨j,hj⟩ := hU i
  have h₃ := analytic_change (v := u) (i := 1) (e := e)
    (fun y hy => ⟨by rwa [hs] at hy,eq y hy⟩) hj (e.symm (v z)) (e.map_target hev) hi
  rw [e.right_inv hev] at h₃
  have h₄ : AnalyticAt ℂ (fun p => U i (l p)) z := h₃.comp (hv z)
  apply ((ha i hi' hz).comp (f := fun p => U i (l p)) (x := z) h₄).congr
  filter_upwards [hw] with y hy
  simp only [Function.comp_apply,(U i).left_inv (show l y ∈ (U i).source from hy)]


theorem plane_test [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (ht : ∀ i, u i 0 = 0 → ∃ W ∈ 𝓝 i, ContinuousOn (T i) W ∧ ∀ y ∈ W, (T i y).det ≠ 0)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (s : B → Space 2) (hs : Continuous s)
    (ha : ∀ i, u i 0 = 0 → s i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        ProjectiveMixed.flip ((T i y).mulVec (s y))) (U i i))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) (x : B) (hx₀ : u x 0 = 0) : s x ≠ 0 := by
  obtain ⟨c,g,hc,hg,h,he,he'⟩ := line_cut hu s hs hn
  have ht' (i : B) (hi₀ : u i 0 = 0) (hi : g i = 0) : AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        ProjectiveMixed.flip ((T i y).mulVec (g y))) (U i i) := by
    have hi' := (he i).mp hi
    apply (ha i hi₀ hi').congr
    have ht := hcU i
    have h' : Tendsto (U i).symm (𝓝 (U i i)) (𝓝 i) := by
      simpa only [(U i).left_inv ht] using ((U i).continuousAt_symm ((U i).map_source ht)).tendsto
    filter_upwards [h'.eventually (he' i hi')] with z hz
    simp only [hz]

  by_cases hy : u x 1 = 0
  · exact hn x hx₀ hy
  exact fun hz => plane_chart hu hcU ht hU g hg ht' c hc h x hx₀ hy ((he x).mpr hz)

def Regular (U : B → OpenPartialHomeomorph B (Space 3)) (s : B → Space 2) (x : B) : Prop :=
  ∃ (r : B → Space 2) (f : B → ℂ), r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, FactorAt U s r f y

theorem regular_open {s : B → Space 2} : IsOpen {x | Regular U s x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r,f,hr,hf⟩
  filter_upwards [hf.self_of_nhds.1.eventually_ne hr,
    eventually_eventually_nhds.mpr hf] with y hy hy'
  exact ⟨r,f,hy,hy'⟩

theorem regular_of_ne {s : B → Space 2} (hs : Continuous s) (x : B) (hx : s x ≠ 0) :
    Regular U s x := by
  refine ⟨s,fun _ => 1,hx,Eventually.of_forall fun y => ?_⟩
  exact ⟨hs.continuousAt,Eventually.of_forall fun _ => (one_smul ℂ _).symm,analyticAt_const⟩

theorem diagonal {s : B → Space 2} (x : B) (h : Regular U s x) :
    ∀ᶠ z in 𝓝 (x,x), Good U s z.1 z.2 := by
  obtain ⟨r,f,hr,hf⟩ := h
  have hc := hf.self_of_nhds.1
  have hh : ContinuousAt (fun z : B × B => (r z.1,r z.2)) (x,x) :=
    (hc.comp (f := Prod.fst) continuous_fst.continuousAt).prodMk (hc.comp (f := Prod.snd) continuous_snd.continuousAt)
  have hd : ContinuousAt (fun z : B × B => (pair (r z.1) (r z.2)).det) (x,x) :=
    pair_cont.matrix_det.continuousAt.comp (f := fun z : B × B => (r z.1,r z.2)) hh
  have he := eventually_eventually_nhds.mpr hf
  filter_upwards [hd.eventually_ne (pair_det _ hr),(continuous_fst.continuousAt (x := (x,x))).eventually he,
    (continuous_snd.continuousAt (x := (x,x))).eventually he] with z hz hz₁ hz₂
  exact ⟨r,r,f,f,hz,hz₁,hz₂⟩

theorem small {s : B → Space 2} {K : Set B} (hk : IsCompact K) (h : ∀ x ∈ K, Regular U s x)
    (φ : ℂ → B → B) (hc : Continuous (Function.uncurry φ))
    (he : ∀ x, φ 0 x = x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∈ K, Good U s x (φ t x) := by
  let S := {z : ℂ × B | Good U s z.2 (φ z.1 z.2)}
  have hs : ({0} : Set ℂ) ×ˢ K ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    have hd : Tendsto (fun z : ℂ × B => (z.2,φ z.1 z.2)) (𝓝 (0,x)) (𝓝 (x,x)) := by
      simpa only [Function.uncurry_apply_pair,he] using!
        (continuous_snd.prodMk hc).continuousAt.tendsto (x := ((0 : ℂ),x))
    exact hd.eventually (diagonal x (h x hx))
  obtain ⟨A,D,ho,_,ha,hd,h'⟩ := generalized_tube_lemma isCompact_singleton
    hk isOpen_interior hs
  filter_upwards [ho.mem_nhds (ha (mem_singleton _))] with t ht x hx
  exact interior_subset (s := S) (a := (t,x)) (h' (show (t,x) ∈ A ×ˢ D from ⟨ht,hd hx⟩))

theorem slice [CompactSpace B] [T2Space B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x))
    {s : B → Space 2} (hs : Continuous s) (h : ∀ x, u x 0 = 0 → Good U s x (φ x))
    (hz : ∃ x, u x 0 = 0 ∧ s x = 0 ∧ s (φ x) = 0) :
    ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ s (φ x) = 0 := by
  let a := fun x => s x + turn (s (φ x))
  have ha : Continuous a := hs.add (turn_cont.comp (hs.comp hc))
  have he (x) (hx : u x 0 = 0) : a x = 0 ↔ s x = 0 ∧ s (φ x) = 0 := by
    obtain ⟨r,q,f,g,hn,hr,hq⟩ := h x hx
    unfold a
    rw [hr.self_of_nhds.2.1.self_of_nhds,hq.self_of_nhds.2.1.self_of_nhds]
    exact pair_eq _ _ hn _ _
  have hh (x : B) : ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 x ∧ ContinuousOn G W ∧
      (∀ y ∈ W, (G y).det ≠ 0) ∧
      (u x 0 = 0 → AnalyticAt ℂ (fun z => let y := (U x).symm z
        ProjectiveMixed.flip ((G y).mulVec (a y))) (U x x)) := by
    by_cases hx : u x 0 = 0
    · obtain ⟨r,q,f,g,hn,hr,hq⟩ := h x hx
      have hq' : ∀ᶠ y in 𝓝 x, FactorAt U (s ∘ φ) (q ∘ φ) (g ∘ φ) y := by
        filter_upwards [hc.continuousAt.eventually hq] with y hy
        exact factor_pull hcU hU M φ hc hφ hy
      have hlocal := local_pair (s := s) (t := s ∘ φ) (r := r) (q := q ∘ φ)
        (f := f) (g := g ∘ φ) (hcU x) hr hq' hn
      simp only [Function.comp_apply] at hlocal
      obtain ⟨G,W,hw,hg,hn',he'⟩ := hlocal
      exact ⟨G,W,hw,hg,hn',fun _ => he'⟩
    exact ⟨fun _ => 1,univ,univ_mem,continuousOn_const,by simp,fun e => (hx e).elim⟩
  choose G W hw hg hn hd using hh
  obtain ⟨x,hx,hz'⟩ := hz
  by_contra h'
  refine plane_test hu hcU (T := G) (fun i _ => ⟨W i,hw i,hg i,hn i⟩) hU a ha
    (fun i hi _ => hd i hi) ?_ x hx ((he x hx).mpr hz')
  exact fun y hy hy' h₀ => h' ⟨y,hy,hy',(he y hy).mp h₀⟩

theorem common [CompactSpace B] [T2Space B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hp : ∀ i, u i 0 = 0 → Regular U s i) (hz : ∃ x, s x = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ x y, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ s y = 0 ∧
      ∃ c : ℂ, c ≠ 0 ∧ u y = c • (![0,0,u x 2,u x 3 + t * u x 2] : Space 4) := by
  obtain ⟨M,hm,hM⟩ := ProjectivePrincipal.shift
  have he (w : Space 4) : M 0 w = w := by
    rw [hM]
    ext i
    fin_cases i <;> simp
  obtain ⟨φ,hc,h₀,hφ⟩ := ProjectivePrincipal.family hu M hm he
  obtain ⟨a,hₐ,hₐ',ha'⟩ := incidence hu hcU hU hs hz ![0,1]
  have ha₀ : u a 0 = 0 := by simpa using hₐ
  have ha : u a 1 = u a 2 := by simpa using hₐ'
  filter_upwards [small (closed_zero hu 0).isCompact hp φ hc h₀] with t ht
  have he' : φ t a = a := by
    obtain ⟨c,hc',h⟩ := hφ t a
    apply uniqueness hu _ _ hc'
    rw [h,hM]
    congr 1
    ext i
    fin_cases i <;> simp [ha]
  have ht' : Continuous (φ t) :=
    hc.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)
  obtain ⟨x,h₁,h₂,hx,hy⟩ := slice hu hcU hU (M t) (φ t) ht' (hφ t) hs.1 ht
    ⟨a,ha₀,ha',by rwa [he']⟩
  obtain ⟨c,hc',h⟩ := hφ t x
  refine ⟨x,φ t x,h₁,h₂,hx,hy,c,hc',?_⟩
  rw [h,hM,h₁,h₂,sub_zero]

theorem finite_on_line [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : Continuous s) (hp : ∀ i, u i 0 = 0 → Regular U s i)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0) :
    {z : ℂ | ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ u x 3 / u x 2 = z}.Finite := by
  obtain ⟨e,he,ht,heq⟩ := hu.2 2
  let K := {x | u x 0 = 0} ∩ {x | u x 1 = 0} ∩ {x | s x = 0}
  have hk : IsClosed K := ((closed_zero hu _).inter (closed_zero hu _)).inter
    (isClosed_eq hs continuous_const)
  have hsub : K ⊆ e.source := by
    rintro x ⟨⟨h₀,h₁⟩,hx⟩
    rw [he]
    exact fun h => hn x h₀ h₁ h hx
  let S := (fun x => e x 2) '' K
  have hc : IsCompact S := hk.isCompact.image_of_continuousOn
    ((continuous_apply _).comp_continuousOn (e.continuousOn.mono hsub))
  have he' (x : B) (hx : x ∈ K) : e x 2 = u x 3 / u x 2 := by rw [heq x (hsub hx)];rfl
  suffices hf : S.Finite by
    apply hf.subset
    rintro _ ⟨x,h₀,h₁,hx,rfl⟩
    exact ⟨x,⟨⟨h₀,h₁⟩,hx⟩,he' x ⟨⟨h₀,h₁⟩,hx⟩⟩
  let v := fun z : ℂ => (![0,0,z] : Space 3)
  let l := e.symm ∘ v
  have hv (z : ℂ) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_id
  have hl : Continuous l := (continuousOn_univ.mp (ht ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have hvt (z : ℂ) : v z ∈ e.target := ht.symm ▸ mem_univ _
  have eq (z : ℂ) : z ∈ S ↔ s (l z) = 0 := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : v (e x 2) = e x := by
        rw [heq x (hsub hx)]
        ext i
        fin_cases i
        · exact (div_eq_zero_iff.mpr (Or.inl (show u x 0 = 0 from hx.1.1) :
            u x 0 = 0 ∨ u x 2 = 0)).symm
        · exact (div_eq_zero_iff.mpr (Or.inl (show u x 1 = 0 from hx.1.2) :
            u x 1 = 0 ∨ u x 2 = 0)).symm
        · rfl
      unfold l
      rw [Function.comp_apply,hh,e.left_inv (hsub hx)]
      exact hx.2
    intro hz
    have hx := e.map_target (hvt z)
    have h₂ : u (l z) 2 ≠ 0 := by rwa [he] at hx
    have h := (heq _ hx).symm.trans (e.right_inv (hvt z))
    refine ⟨l z,⟨⟨?_,?_⟩,hz⟩,congrFun (e.right_inv (hvt z)) 2⟩
    · exact ((div_eq_iff h₂).mp (show u (l z) 0 / u (l z) 2 = 0 from congrFun h 0)).trans
        (zero_mul _)
    exact ((div_eq_iff h₂).mp (show u (l z) 1 / u (l z) 2 = 0 from congrFun h 1)).trans
      (zero_mul _)
  apply ProjectivePrincipal.compact_scalar S hc
  intro z _
  let i := l z
  have hi : u i 0 = 0 := by
    have hx := e.map_target (hvt z)
    have hn' : u i 2 ≠ 0 := by rwa [he] at hx
    have h := (heq _ hx).symm.trans (e.right_inv (hvt z))
    exact (div_eq_zero_iff.mp (show u i 0 / u i 2 = 0 from congrFun h 0)).resolve_right hn'
  obtain ⟨r,f,hr,hf⟩ := hp i hi
  have hh := hf.self_of_nhds
  obtain ⟨j,hj⟩ := hU i
  have ha := analytic_change (v := u) (i := 2) (e := e)
    (fun x hx => ⟨by rwa [he] at hx,heq x hx⟩) hj _ (e.map_target (hvt z)) (hcU i)
  rw [e.right_inv (hvt z)] at ha
  have ha' : AnalyticAt ℂ (fun w => U i (l w)) z := ha.comp (hv z)
  refine ⟨f ∘ l,?_,?_⟩
  · apply (hh.2.2.comp (f := fun w => U i (l w)) (x := z) ha').congr
    filter_upwards [hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds (hcU i))]
      with w hw
    simp only [Function.comp_apply,(U i).left_inv (show l w ∈ (U i).source from hw)]
  filter_upwards [hl.continuousAt.eventually hh.2.1,
    hl.continuousAt.eventually (hh.1.eventually_ne hr)] with w hw hw'
  rw [eq w,hw,smul_eq_zero,or_iff_left hw']
  rfl

theorem at_vertex [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hp : ∀ i, u i 0 = 0 → Regular U s i)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0)
    (x : B) : s x ≠ 0 := by
  intro hx
  let S := {z : ℂ | ∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0 ∧ u x 3 / u x 2 = z}
  have hf : S.Finite := finite_on_line hu hcU hU hs.1 hp hn
  let d := fun p : ℂ × ℂ => p.2 - p.1
  have hm : d '' (S ×ˢ S) ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [common hu hcU hU hs hp ⟨x,hx⟩] with t ht
    obtain ⟨a,b,h₀,h₁,ha,hb,c,hc,he⟩ := ht
    have h₂ : u a 2 ≠ 0 := fun h => hn a h₀ h₁ h ha
    have hb₀ : u b 0 = 0 := by simp [he]
    have hb₁ : u b 1 = 0 := by simp [he]
    refine ⟨(u a 3 / u a 2,u b 3 / u b 2),
      ⟨⟨a,h₀,h₁,ha,rfl⟩,⟨b,hb₀,hb₁,hb,rfl⟩⟩,?_⟩
    simp [d,he]
    field_simp
    ring
  exact infinite_of_mem_nhds _ hm ((hf.prod hf).image d)

theorem regular_pull (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (M : Space 4 ≃L[ℂ] Space 4) (φ : B → B) (hc : Continuous φ)
    (hφ : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ u (φ x) = t • M (u x))
    {s : B → Space 2} {x : B} (hs : Regular U s (φ x)) : Regular U (s ∘ φ) x := by
  obtain ⟨r,f,hr,hf⟩ := hs
  refine ⟨r ∘ φ,f ∘ φ,hr,?_⟩
  filter_upwards [hc.continuousAt.eventually hf] with y hy
  exact factor_pull hcU hU M φ hc hφ hy

theorem hit [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ a, s a = 0)
    (M : Space 4 ≃L[ℂ] Space 4)
    (hn : ∀ x, M (u x) 0 = 0 → M (u x) 1 = 0 → M (u x) 2 = 0 → s x ≠ 0) :
    ∃ x, M (u x) 0 = 0 ∧ ¬ Regular U s x := by
  obtain ⟨φ,hp,hc,hφ⟩ := induced hu M.symm
  have he (x : B) (i : Fin 4) (hx : u x i = 0) : M (u (φ x)) i = 0 := by
    obtain ⟨c,_,he⟩ := hφ x
    rw [he,map_smul,M.apply_symm_apply,Pi.smul_apply,hx,smul_zero]
  by_contra! h
  obtain ⟨y,hy⟩ := hz
  obtain ⟨a,rfl⟩ := hp y
  exact at_vertex hu hcU hU (pullback hcU hU hs M.symm φ hc hφ)
    (fun x hx => regular_pull hcU hU M.symm φ hc hφ (h _ (he x 0 hx)))
    (fun x h₀ h₁ h₂ => hn _ (he x 0 h₀) (he x 1 h₁) (he x 2 h₂)) a hy

theorem pencil (t : ℂ) : ∃ M : Space 4 ≃L[ℂ] Space 4,
    ∀ w, M w = ![w 0 + w 1 * t + w 2 * t ^ 2,w 1,w 2,w 3] := by
  let L : Space 4 ≃ₗ[ℂ] Space 4 :=
    { toFun := fun w => ![w 0 + w 1 * t + w 2 * t ^ 2,w 1,w 2,w 3]
      invFun := fun w => ![w 0 - w 2 * t ^ 2 - w 1 * t,w 1,w 2,w 3]
      left_inv := by intro v;ext i;fin_cases i <;> simp
      right_inv := by intro v;ext i;fin_cases i <;> simp
      map_add' := by intro a b;ext i;fin_cases i <;> simp;ring
      map_smul' := by intro c a;ext i;fin_cases i <;> simp;ring }
  exact ⟨L.toContinuousLinearEquiv,fun _ => rfl⟩

open Polynomial in
theorem parameters (w : Space 4) (h : w 0 = 0 → w 1 = 0 → w 2 = 0 → False) :
    {t : ℂ | w 0 + w 1 * t + w 2 * t ^ 2 = 0}.Finite := by
  let p := C (w 0) + C (w 1) * X + C (w 2) * X ^ 2
  have hn : p ≠ 0 := by
    intro hp
    apply h
    · simpa [p,coeff_C_mul_X_pow,coeff_C_mul,coeff_X] using congrArg (fun q : ℂ[X] => q.coeff 0) hp
    · simpa [p,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using
        congrArg (fun q : ℂ[X] => q.coeff 1) hp
    · simpa [p,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using
        congrArg (fun q : ℂ[X] => q.coeff 2) hp
  apply p.roots.toFinset.finite_toSet.subset
  intro t ht
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hn,IsRoot]
  simpa [p] using (show w 0 + w 1 * t + w 2 * t ^ 2 = 0 from ht)

theorem center (hu : Projective u) (y : B) :
    ∃ M : Space 4 ≃L[ℂ] Space 4,
      ∀ x, M (u x) 0 = 0 → M (u x) 1 = 0 → M (u x) 2 = 0 → x = y := by
  let w : Space 4 := ![0,0,0,1]
  have hn : w ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 3)
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ _ (u y) (hu.1 y)
  let g := LinearEquiv.toSpanNonzeroSingleton ℂ _ w hn
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  have hl := hL (f 1)
  rw [LinearEquiv.trans_apply,f.symm_apply_apply] at hl
  let M := L.toContinuousLinearEquiv
  have he : M (u y) = w := by
    change L (u y) = w
    simpa [f,g] using hl.symm
  refine ⟨M,?_⟩
  intro x h₀ h₁ h₂
  have hx : M (u x) = M (u x) 3 • w := by
    ext i
    fin_cases i <;> simp [w,h₀,h₁,h₂]
  have h₃ : M (u x) 3 ≠ 0 := fun h => (M.map_ne_zero_iff.mpr (hu.1 x))
    (hx.trans (by rw [h,zero_smul]))
  apply uniqueness hu _ _ h₃
  apply M.injective
  rw [map_smul,he]
  exact hx

theorem uncountable [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s)
    (hn : ∃ y, s y ≠ 0) (hz : ∃ a, s a = 0) :
    ¬ {x | ¬ Regular U s x}.Countable := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨M,hM⟩ := center hu y
  let H := fun x => {t : ℂ | M (u x) 0 + M (u x) 1 * t + M (u x) 2 * t ^ 2 = 0}
  intro h
  have hc : (⋃ x ∈ {x | ¬ Regular U s x}, H x).Countable := by
    apply h.biUnion
    intro x hx
    apply Set.Finite.countable
    apply parameters
    intro h₀ h₁ h₂
    have hh : ¬ Regular U s x := hx
    rw [hM x h₀ h₁ h₂] at hh
    exact hh (regular_of_ne hs.1 y hy)
  apply not_countable_univ (α := ℝ)
  apply (hc.preimage Complex.ofReal_injective).mono
  intro r _
  let t : ℂ := r
  change t ∈ ⋃ x ∈ {x | ¬ Regular U s x}, H x
  obtain ⟨N,hN⟩ := pencil t
  let A := M.trans N
  have hv (x) (h₀ : A (u x) 0 = 0) (h₁ : A (u x) 1 = 0) (h₂ : A (u x) 2 = 0) :
      s x ≠ 0 := by
    change N (M (u x)) 0 = 0 at h₀
    change N (M (u x)) 1 = 0 at h₁
    change N (M (u x)) 2 = 0 at h₂
    simp [hN] at h₀ h₁ h₂
    rw [h₁,h₂,zero_mul,zero_mul,add_zero,add_zero] at h₀
    rwa [hM x h₀ h₁ h₂]
  obtain ⟨x,hx,hx'⟩ := hit hu hcU hU hs hz A hv
  refine mem_iUnion₂.mpr ⟨x,hx',?_⟩
  change N (M (u x)) 0 = 0 at hx
  rw [hN] at hx
  exact hx

theorem by_countable [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hn : ∃ y, s y ≠ 0) (hc : {x | ¬ Regular U s x}.Countable) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  apply by_line hu hv ht hA s hs hd
  exact fun x _ _ hx => uncountable hu (fun i => (ht.1 i).1) hA.2.1
    (local_of_bundle ht hs hd) hn ⟨x,hx⟩ hc

end ProjectiveBaseLocus

/-!
# A test at one point for a deformation of projective bundles

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on ProjectiveFrames.

On the affine line remove the zeros of a locally analytic section in a
continuous trivialization. The resulting nonvanishing function has a
continuous logarithm, whose increment on a large circle forces zero total
multiplicity when the original section has a nonzero limit at infinity.
Apply this argument along each projective line to the determinant of
two global holomorphic sections in the continuous bundle frame. Linear
independence at even one point implies independence everywhere, and
hence a direct deformation to the product.
-/

namespace ProjectiveZeros
open Set Filter Topology Complex
open OMA.S_mo_179573 ProjectiveDeformation
variable {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
  {u : B → Space 4} {v : F → Space 2}
  {T : B → B → Frame} {U : B → OpenPartialHomeomorph B (Space 3)}
  {A : Atlas (B × F)}

lemma continuous_log (g : ℂ → ℂ) (hg : Continuous g) (hn : ∀ z, g z ≠ 0) :
    ∃ l : ℂ → ℂ, Continuous l ∧ ∀ z, exp (l z) = g z := by
  obtain ⟨l,⟨_,hl⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(ℂ,ℂ)) (a₀ := 0) (exp_log (hn 0)) hn
  exact ⟨l,l.continuous,congrFun hl⟩

lemma exp_constant (f : ℝ → ℂ) (hf : Continuous f) (h : ∀ t, exp (f t) = 1) (s : ℝ) :
    f s = f 0 := by
  have he : f = (fun _ => f 0) := by
    apply isCoveringMap_exp.eq_of_comp_eq hf continuous_const _ 0 rfl
    exact funext fun t => Subtype.ext ((h t).trans (h 0).symm)
  exact congrFun he s

lemma circle {P : ℂ → Prop} (h : ∀ᶠ z in cocompact ℂ, P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, P ((r : ℂ) * exp (t * I)) := by
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp h
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨max R 0 + 1,by positivity,fun t => he ?_⟩
  intro hz
  have hle := hR _ hz
  rw [norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos
    (show 0 < max R 0 + 1 by positivity)] at hle
  linarith [le_max_left R (0 : ℝ)]

theorem winding (g : ℂ → ℂ) (hg : Continuous g) (hne : ∀ z, g z ≠ 0)
    (n : ℕ) (c : ℂ) (hc : c ≠ 0)
    (h : Tendsto (fun z => z^n * g z) (cocompact ℂ) (𝓝 c)) : n = 0 := by
  obtain ⟨l,hl,he⟩ := continuous_log g hg hne
  have ht := h.div_const c
  rw [div_self hc] at ht
  obtain ⟨r,hr,harg⟩ := circle (ht.eventually (isOpen_slitPlane.eventually_mem one_mem_slitPlane))
  let z := fun t : ℝ => (r : ℂ) * exp (t * I)
  let w := fun t : ℝ => (z t)^n * g (z t) / c
  have hz : Continuous z := by unfold z;fun_prop
  have hw : Continuous w := by unfold w;fun_prop
  have hd : Continuous (fun t => log (w t)) := hw.clog harg
  let f := fun t : ℝ => log ((r : ℂ)^n / c) + (n : ℂ) * (t * I) + l (z t) - log (w t)
  have hf : Continuous f := by
    unfold f
    exact (((continuous_const.add (continuous_const.mul
      (continuous_ofReal.mul continuous_const))).add (hl.comp hz))).sub hd
  have h₁ (t) : exp (f t) = 1 := by
    have hn : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hu : w t ≠ 0 := div_ne_zero
      (mul_ne_zero (pow_ne_zero n (mul_ne_zero hn (exp_ne_zero _))) (hne _)) hc
    unfold f
    rw [exp_sub,exp_log hu,exp_add,exp_add,exp_log (div_ne_zero (pow_ne_zero n hn) hc),
      exp_nat_mul,he]
    apply (div_eq_one_iff_eq hu).mpr
    unfold w z
    rw [mul_pow]
    ring
  have hh := exp_constant _ hf h₁ (2 * Real.pi)
  have hper : z (2 * Real.pi) = z 0 := by simp [z,exp_two_pi_mul_I]
  have hper' : w (2 * Real.pi) = w 0 := by unfold w; rw [hper]
  unfold f at hh
  rw [hper,hper',ofReal_zero,zero_mul,mul_zero,add_zero,sub_left_inj,add_left_inj] at hh
  have hzero := add_eq_left.mp hh
  by_contra hn
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (mul_ne_zero
    (ofReal_ne_zero.mpr (by positivity)) I_ne_zero)) hzero

lemma isolate (f : ℂ → ℂ)
    (ha : ∀ z, ∃ u : ℂ → ℂ, ContinuousAt u z ∧ u z ≠ 0 ∧
      AnalyticAt ℂ (fun w => u w * f w) z)
    (hne : ∃ z, f z ≠ 0) (a : ℂ) :
    ¬ ∀ᶠ z in 𝓝 a, f z = 0 := by
  let S := {z | ∀ᶠ w in 𝓝 z, f w = 0}
  have hop : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hcl : IsClosed S := by
    rw [isClosed_iff_frequently]
    intro z hz
    by_contra h
    obtain ⟨u,hu,hn,ht⟩ := ha z
    rcases ht.eventually_eq_zero_or_eventually_ne_zero with he | he
    · apply h
      filter_upwards [hu.eventually_ne hn,he] with w hw hw'
      exact (mul_eq_zero.mp hw').resolve_left hw
    apply hz
    filter_upwards [eventually_nhdsWithin_iff.mp he] with w hw
    intro hw'
    by_cases e : w = z
    · exact h (e ▸ hw')
    have hh : ∀ᶠ y in 𝓝 w, f y = 0 := hw'
    exact hw e (by rw [hh.self_of_nhds,mul_zero])
  intro hh
  have hS := IsClopen.eq_univ (s := S) ⟨hcl,hop⟩ ⟨a,hh⟩
  obtain ⟨z,hz⟩ := hne
  have he : z ∈ S := by rw [hS]; trivial
  exact hz (show ∀ᶠ y in 𝓝 z, f y = 0 from he).self_of_nhds

lemma finite_zeros (f : ℂ → ℂ) (hf : Continuous f)
    (ha : ∀ z, ∃ u : ℂ → ℂ, ContinuousAt u z ∧ u z ≠ 0 ∧
      AnalyticAt ℂ (fun w => u w * f w) z)
    (h : ∀ᶠ z in cocompact ℂ, f z ≠ 0) :
    {z | f z = 0}.Finite := by
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp h
  have hc : IsCompact {z | f z = 0} := hK.of_isClosed_subset (isClosed_eq hf continuous_const)
    (fun z hz => by_contra fun hn => he hn hz)
  apply hc.finite
  rw [isDiscrete_iff_nhdsNE]
  intro a _
  rw [inf_principal_eq_bot]
  obtain ⟨u,hu,hn,ht⟩ := ha a
  rcases ht.eventually_eq_zero_or_eventually_ne_zero with hh | hh
  · exfalso
    apply isolate f ha h.exists a
    filter_upwards [hu.eventually_ne hn,hh] with w hw hw'
    exact (mul_eq_zero.mp hw').resolve_left hw
  filter_upwards [hh] with z hz
  exact fun e => hz (by rw [show f z = 0 from e,mul_zero])

lemma factor_once (f : ℂ → ℂ) (hf : Continuous f)
    (ha : ∀ z, ∃ u : ℂ → ℂ, ContinuousAt u z ∧ u z ≠ 0 ∧
      AnalyticAt ℂ (fun w => u w * f w) z)
    (hne : ∃ z, f z ≠ 0) (a : ℂ) (hz : f a = 0) :
    ∃ (n : ℕ) (g : ℂ → ℂ), 0 < n ∧ Continuous g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z-a)^n * g z := by
  classical
  obtain ⟨u,hu,hn,ht⟩ := ha a
  have h₀ : ¬ ∀ᶠ z in 𝓝 a, u z * f z = 0 := by
    intro h
    apply isolate f ha hne a
    filter_upwards [h,hu.eventually_ne hn] with z he hne'
    exact (mul_eq_zero.mp he).resolve_left hne'
  obtain ⟨n,v,hv,hv',he⟩ := ht.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h₀
  let g := fun z => if z = a then v z / u z else f z / (z-a)^n
  have hp : 0 < n := by
    by_contra! hl
    have h := he.self_of_nhds
    rw [Nat.eq_zero_of_le_zero hl,pow_zero,one_smul,hz,mul_zero] at h
    exact hv' h.symm
  refine ⟨n,g,hp,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro z
    by_cases h : z = a
    · subst z
      apply (hv.continuousAt.div hu hn).congr
      filter_upwards [he,hu.eventually_ne hn] with w hw hw'
      unfold g
      split
      · rfl
      next e =>
        rw [smul_eq_mul] at hw
        exact (div_eq_div_iff hw' (pow_ne_zero n (sub_ne_zero.mpr e))).mpr
          (by rw [mul_comm (v w),← hw,mul_comm])
    apply (hf.continuousAt.div ((continuousAt_id.sub continuousAt_const).pow n)
      (pow_ne_zero n (sub_ne_zero.mpr h))).congr
    filter_upwards [continuousAt_id.eventually_ne h] with w hw
    exact (if_neg hw).symm
  · simpa [g] using div_ne_zero hv' hn
  intro z
  by_cases h : z = a
  · subst z
    simp [hz,hp.ne']
  simp only [g,if_neg h]
  exact (mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr h))).symm

lemma shift_limit (g : ℂ → ℂ) (c a : ℂ) (k n : ℕ)
    (h : Tendsto (fun z => z^k * ((z-a)^n * g z)) (cocompact ℂ) (𝓝 c)) :
    Tendsto (fun z => z^(k+n) * g z) (cocompact ℂ) (𝓝 c) := by
  have ht : Tendsto (fun z : ℂ => 1 - a * z⁻¹) (cocompact ℂ) (𝓝 1) := by
    have hu : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    simpa using tendsto_const_nhds (x := (1:ℂ)) |>.sub (tendsto_const_nhds (x := a) |>.mul hu)
  have hv := h.div (ht.pow n) (by simp)
  rw [one_pow,div_one] at hv
  apply hv.congr'
  filter_upwards [(eventually_cofinite_ne (0:ℂ)).filter_mono cocompact_le_cofinite,
    (eventually_cofinite_ne a).filter_mono cocompact_le_cofinite] with z hz hza
  have he : 1 - a * z⁻¹ = (z-a)/z := by rw [sub_div,div_self hz,div_eq_mul_inv]
  simp only [Pi.div_apply]
  rw [he,div_pow,pow_add]
  have hn := pow_ne_zero n (sub_ne_zero.mpr hza)
  have hz' := pow_ne_zero n hz
  field_simp

lemma zeros_aux (s : Set ℂ) (hs : s.Finite) (c : ℂ) (hc : c ≠ 0)
    (f : ℂ → ℂ) (hf : Continuous f) (he : ∀ z, z ∈ s ↔ f z = 0)
    (ha : ∀ z, ∃ u : ℂ → ℂ, ContinuousAt u z ∧ u z ≠ 0 ∧
      AnalyticAt ℂ (fun w => u w * f w) z)
    (k : ℕ) (ht : Tendsto (fun z => z^k * f z) (cocompact ℂ) (𝓝 c)) :
    k = 0 ∧ s = ∅ := by
  induction s, hs using Set.Finite.induction_on generalizing f k with
  | empty => exact ⟨winding f hf (fun z hz => (he z).mpr hz) _ c hc ht,rfl⟩
  | @insert a s has _ ih =>
    obtain ⟨z,hz⟩ := (ht.eventually_ne hc).exists
    obtain ⟨n,g,hn,hg,hg',eq⟩ := factor_once f hf ha ⟨z,right_ne_zero_of_mul hz⟩ a
      ((he a).mp (mem_insert _ _))
    have hzero (x : ℂ) : x ∈ s ↔ g x = 0 := by
      by_cases h : x = a
      · subst x; simp [has,hg']
      specialize he x
      rwa [mem_insert_iff,or_iff_right h,eq,mul_eq_zero,or_iff_right
        (pow_ne_zero n (sub_ne_zero.mpr h))] at he
    have hloc (x : ℂ) : ∃ u : ℂ → ℂ, ContinuousAt u x ∧ u x ≠ 0 ∧
        AnalyticAt ℂ (fun w => u w * g w) x := by
      by_cases h : x = a
      · subst x
        refine ⟨fun w => (g w)⁻¹,hg.continuousAt.inv₀ hg',inv_ne_zero hg',?_⟩
        apply (analyticAt_const (v := (1:ℂ))).congr
        filter_upwards [hg.continuousAt.eventually_ne hg'] with w hw
        exact (inv_mul_cancel₀ hw).symm
      obtain ⟨u,hu,hu',hu''⟩ := ha x
      refine ⟨fun w => u w * (w-a)^n,hu.mul ((continuousAt_id.sub continuousAt_const).pow n),
        mul_ne_zero hu' (pow_ne_zero n (sub_ne_zero.mpr h)),hu''.congr ?_⟩
      exact Eventually.of_forall fun w => by simp only [eq,mul_assoc]
    have ht' := shift_limit g c a k n (by simpa only [← eq] using ht)
    have := (ih g hg hzero hloc _ ht').1
    omega

theorem no_zero (f : ℂ → ℂ) (hf : Continuous f)
    (ha : ∀ z, ∃ u : ℂ → ℂ, ContinuousAt u z ∧ u z ≠ 0 ∧
      AnalyticAt ℂ (fun w => u w * f w) z)
    (c : ℂ) (hc : c ≠ 0) (ht : Tendsto f (cocompact ℂ) (𝓝 c)) :
    ∀ z, f z ≠ 0 := by
  have h := zeros_aux _ (finite_zeros f hf ha (ht.eventually_ne hc)) c hc f hf
    (fun z => Iff.rfl) ha 0 (by simpa)
  exact fun z hz => (show z ∈ (∅ : Set ℂ) from h.2 ▸ (show z ∈ {z | f z = 0} from hz)).elim

lemma line_rep (hu : Projective u) (x y : B) (hne : x ≠ y) :
    ∃ l : ℂ → B, l 0 = x ∧ Continuous l ∧
      ∀ z, ∃ c : ℂ, c ≠ 0 ∧ u (l z) = c • (u x + z • u y) := by
  have hw (z : ℂ) : u x + z • u y ≠ 0 := by
    intro e
    by_cases h : z = 0
    · apply hu.1 x
      simpa [h] using e
    apply hne
    apply uniqueness hu x y (neg_ne_zero.mpr h)
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left e
  choose l hl using fun z => represent hu _ (hw z)
  refine ⟨l,?_,continuous_iff_continuousAt.mpr (fun z => ?_),hl⟩
  · obtain ⟨c,hc,he⟩ := hl 0
    apply uniqueness hu _ _ hc
    simpa using he
  exact continuous_projectiveAt hu l (fun w : ℂ => u x + w • u y) z
    (by fun_prop) (Eventually.of_forall hl)

lemma line (hu : Projective u) (x y : B) (hne : x ≠ y) :
    ∃ l : ℂ → B, l 0 = x ∧ Continuous l ∧ Tendsto l (cocompact ℂ) (𝓝 y) ∧
      ∀ z, ∃ c : ℂ, c ≠ 0 ∧ u (l z) = c • (u x + z • u y) := by
  obtain ⟨l,hl,hc,he⟩ := line_rep hu x y hne
  obtain ⟨m,hm,hm',eh⟩ := line_rep hu y x hne.symm
  refine ⟨l,hl,hc,?_,he⟩
  have ht : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hh := (hm'.tendsto 0).comp ht
  rw [hm] at hh
  apply hh.congr'
  filter_upwards [(eventually_cofinite_ne (0:ℂ)).filter_mono cocompact_le_cofinite] with z hz
  obtain ⟨c,hc',ec⟩ := he z
  obtain ⟨b,hb,eb⟩ := eh z⁻¹
  apply uniqueness hu (m z⁻¹) (l z) (mul_ne_zero (mul_ne_zero hb (inv_ne_zero hz)) (inv_ne_zero hc'))
  rw [ec,eb,mul_smul,inv_smul_smul₀ hc',mul_smul,smul_add z⁻¹,inv_smul_smul₀ hz,add_comm (u y)]

lemma line_diff (x y : B) (l : ℂ → B) (hl : Continuous l)
    (he : ∀ z, ∃ c : ℂ, c ≠ 0 ∧ u (l z) = c • (u x + z • u y))
    (i : B) (j : Fin 4)
    (hU : ∀ b ∈ (U i).source, u b j ≠ 0 ∧ U i b = ratios (u b) j)
    (z : ℂ) (hz : l z ∈ (U i).source) :
    DifferentiableAt ℂ (fun w => U i (l w)) z := by
  let v := fun w : ℂ => u x + w • u y
  have hn : v z j ≠ 0 := by
    obtain ⟨_,_,eq⟩ := he z
    intro h
    apply (hU _ hz).1
    rw [eq,Pi.smul_apply,show (u x + z • u y) j = 0 from h,smul_zero]
  have hd : DifferentiableAt ℂ v z := by unfold v; fun_prop
  apply ((ratios_diff _ j hn).comp z hd).congr_of_eventuallyEq
  filter_upwards [hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hz)] with w hw
  obtain ⟨c,hc,ec⟩ := he w
  rw [(hU _ hw).2,ec,scale_ratios _ _ hc]
  rfl

theorem propagate (hu : Projective u)
    (hcov : ∀ b, b ∈ (U b).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (f : B → ℂ) (hf : Continuous f)
    (ha : ∀ i, ∃ g : B → ℂ, ContinuousOn g (U i).source ∧
      ∀ x ∈ (U i).source, g x ≠ 0 ∧ DifferentiableAt ℂ
        (fun z => g ((U i).symm z) * f ((U i).symm z)) (U i x))
    (y : B) (hn : f y ≠ 0) (x : B) : f x ≠ 0 := by
  by_cases he : x = y
  · exact he.symm ▸ hn
  obtain ⟨l,h₀,hl,hlim,hc⟩ := line hu x y he
  have ha' (z : ℂ) : ∃ a : ℂ → ℂ, ContinuousAt a z ∧ a z ≠ 0 ∧
      AnalyticAt ℂ (fun w => a w * (f ∘ l) w) z := by
    let i := l z
    obtain ⟨g,hg,hg'⟩ := ha i
    obtain ⟨j,hj⟩ := hU i
    have hh : l z ∈ (U i).source := hcov i
    refine ⟨g ∘ l,(hg.continuousAt ((U i).open_source.mem_nhds hh)).comp hl.continuousAt,
      (hg' _ hh).1,analyticAt_iff_eventually_differentiableAt.mpr ?_⟩
    filter_upwards [hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hh)] with t ht
    have hd := line_diff x y l hl hc i j hj t ht
    apply (((hg' _ ht).2).comp t hd).congr_of_eventuallyEq
    filter_upwards [hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds ht)] with r hr
    simp only [Function.comp_apply,(U i).left_inv hr]
  simpa only [Function.comp_apply,h₀] using no_zero (f ∘ l) (hf.comp hl) ha' (f y) hn
    ((hf.tendsto y).comp hlim) 0

theorem by_point (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (M : B → Frame) (hc : Continuous M) (x : B) (hM : (M x).det ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y * M y) a b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧ Direct A A₀ := by
  refine by_frame hv ht hA M hc ?_ hd
  refine propagate hu (fun i => (ht.1 i).1) hA.2.1 (fun b => (M b).det)
    hc.matrix_det ?_ x hM
  intro i
  refine ⟨fun y => (T i y).det,?_,fun y hy => ⟨(ht.1 i).2.2 y hy,?_⟩⟩
  · intro y hy
    exact ((continuous_id (X := Frame)).matrix_det.continuousAt.comp_continuousWithinAt
      ((ht.1 i).2.1 y hy))
  · simp only [← Matrix.det_mul]
    simp only [Matrix.det_fin_two]
    have h := hd i y hy
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

end ProjectiveZeros

/-!
# The nonprincipal zeros meet every plane

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveBaseLocus and WikiProjectiveZeros with their original credits.

For a nontrivial section with a zero the nonprincipal locus meets every
projective plane. Otherwise a whole family of nearby planes would miss
that locus, so the section would vanish on an open set by the preceding
plane test and hence everywhere by analytic continuation along lines.

For any subset meeting every plane a smooth projection of one of its affine
parts covers the complex line. Indeed, otherwise choose the three coefficients
of a disjoint plane in succession. The subset thus has real Hausdorff dimension
at least two in some chart. This gives another sufficient criterion for the
desired deformation.
-/

namespace ProjectiveResidual
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveShear ProjectivePair ProjectiveBaseLocus Filter Topology
open scoped ComplexConjugate
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem propagate (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (x : B)
    (hx : ∀ᶠ b in 𝓝 x, s b = 0) (y : B) : s y = 0 := by
  by_cases hxy : x = y
  · exact hxy ▸ hx.self_of_nhds
  obtain ⟨l,hl,hc,ht,he⟩ := ProjectiveZeros.line hu x y hxy
  let S := {t : ℂ | ∀ᶠ z in 𝓝 t, s (l z) = 0}
  have ho : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hsub : S ⊆ {z | s (l z) = 0} :=
    fun z h => (show ∀ᶠ w in 𝓝 z, s (l w) = 0 from h).self_of_nhds
  have hcl : IsClosed S := by
    rw [isClosed_iff_frequently]
    intro z hz
    have hz' : s (l z) = 0 := isClosed_iff_frequently.mp
      (isClosed_eq (hs.1.comp hc) continuous_const) z (hz.mono fun _ h => hsub h)
    let i := l z
    obtain ⟨G,W,hw,_,hn,ha⟩ := hs.2 i hz'
    obtain ⟨j,hj⟩ := hU i
    have hd : DifferentiableOn ℂ (fun w => U i (l w)) (l ⁻¹' (U i).source) :=
      fun w h => (ProjectiveZeros.line_diff x y l hc he i j hj w h).differentiableWithinAt
    have hw' : l ⁻¹' (U i).source ∈ 𝓝 z :=
      hc.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds (hcU i))
    have ha' : AnalyticAt ℂ (fun w => (G (l w)).mulVec (s (l w))) z := by
      apply (ha.comp (f := fun w => U i (l w)) (x := z) (hd.analyticAt hw')).congr
      filter_upwards [hw'] with w hh
      simp only [Function.comp_apply,(U i).left_inv (show l w ∈ (U i).source from hh)]
    rcases ha'.eventually_eq_zero_or_eventually_ne_zero with h | h
    · show ∀ᶠ w in 𝓝 z, s (l w) = 0
      filter_upwards [hc.continuousAt.preimage_mem_nhds hw,h] with w hh he'
      apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hn (l w) hh)))
      rwa [Matrix.mulVec_zero]
    by_contra h'
    apply hz
    filter_upwards [eventually_nhdsWithin_iff.mp h] with w hh
    intro hw
    by_cases hwz : w = z
    · exact h' (hwz ▸ hw)
    exact hh hwz (by rw [show s (l w) = 0 from hsub hw,Matrix.mulVec_zero])
  have hx' : ∀ᶠ b in 𝓝 (l 0), s b = 0 := by rwa [hl]
  have hn : (0 : ℂ) ∈ S := (hc.continuousAt (x := 0)).eventually hx'
  have hS := IsClopen.eq_univ (s := S) ⟨hcl,ho⟩ ⟨0,hn⟩
  by_contra h
  obtain ⟨z,hz⟩ := (ht.eventually (hs.1.continuousAt.eventually_ne h)).exists
  exact hz (hsub (show z ∈ S by rw [hS];trivial))

theorem nearby [CompactSpace B] (hu : Projective u)
    {s : B → Space 2} (h : ∀ x, u x 0 = 0 → Regular U s x) :
    ∀ᶠ a in 𝓝 (0 : ℂ), ∀ x, u x 0 = a * u x 3 → Regular U s x := by
  let K := {x | Regular U s x}ᶜ
  have hk : IsCompact K := regular_open.isClosed_compl.isCompact
  obtain ⟨e,he,_,heq⟩ := hu.2 0
  have hsub : K ⊆ e.source := by
    intro x hx
    rw [he]
    exact fun hx' => hx (h x hx')
  let S := (fun x => e x 2) '' K
  have hs : IsCompact S := hk.image_of_continuousOn
    ((continuous_apply _).comp_continuousOn (e.continuousOn.mono hsub))
  let V := {z : ℂ × ℂ | z.1 * z.2 ≠ 1}
  have ho : IsOpen V := isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const
  have hv : ({0} : Set ℂ) ×ˢ S ⊆ V := by
    rintro ⟨a,b⟩ ⟨ha,_⟩
    change a * b ≠ 1
    rw [show a = 0 from ha,zero_mul]
    exact zero_ne_one
  obtain ⟨D,E,hd,_,hd',he',hv'⟩ := generalized_tube_lemma isCompact_singleton hs ho hv
  filter_upwards [hd.mem_nhds (hd' (mem_singleton _))] with a ha x hx
  by_contra hn
  have hx' := hsub (show x ∈ K from hn)
  have hn' : u x 0 ≠ 0 := by rwa [he] at hx'
  have hne : a * e x 2 ≠ 1 :=
    hv' (show (a,e x 2) ∈ D ×ˢ E from ⟨ha,he' ⟨x,hn,rfl⟩⟩)
  apply hne
  rw [heq _ hx']
  change a * (u x 3 / u x 0) = 1
  rw [← mul_div_assoc,← hx,div_self hn']

theorem translate (z : Space 3) : ∃ M : Space 4 ≃L[ℂ] Space 4,
    ∀ w, M w = ![w 0 - z 0 * w 3,w 1 - z 1 * w 3,w 2 - z 2 * w 3,w 3] := by
  let L : Space 4 ≃ₗ[ℂ] Space 4 :=
    { toFun := fun w => ![w 0 - z 0 * w 3,w 1 - z 1 * w 3,w 2 - z 2 * w 3,w 3]
      invFun := fun w => ![w 0 + z 0 * w 3,w 1 + z 1 * w 3,w 2 + z 2 * w 3,w 3]
      left_inv := by intro v;ext i;fin_cases i <;> simp
      right_inv := by intro v;ext i;fin_cases i <;> simp
      map_add' := by intro a b;ext i;fin_cases i <;> simp <;> ring
      map_smul' := by intro c a;ext i;fin_cases i <;> simp <;> ring }
  exact ⟨L.toContinuousLinearEquiv,fun _ => rfl⟩

theorem all_coordinates [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ a, s a = 0)
    (h : ∀ x, u x 0 = 0 → Regular U s x) (y : B) : s y = 0 := by
  obtain ⟨e,he,ht,heq⟩ := hu.2 3
  have hx : (0 : Space 3) ∈ e.target := ht.symm ▸ mem_univ _
  let p := e.symm 0
  have hp : p ∈ e.source := e.map_target hx
  have hp' : e p 0 = 0 := congrFun (e.right_inv hx) 0
  apply propagate hu hcU hU hs p _ y
  have he' : Tendsto (fun x => e x 0) (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_apply,hp'] using!
      ((continuous_apply (0 : Fin 3)).continuousAt.comp (f := ⇑e) (e.continuousAt hp)).tendsto
  filter_upwards [he'.eventually (nearby hu h),e.open_source.mem_nhds hp] with b hb hb'
  by_contra hn
  obtain ⟨M,hM⟩ := translate (e b)
  have hh (x) (h₀ : M (u x) 0 = 0) (h₁ : M (u x) 1 = 0) (h₂ : M (u x) 2 = 0) :
      s x ≠ 0 := by
    simp [hM,sub_eq_zero] at h₀ h₁ h₂
    have h₃ : u x 3 ≠ 0 := by
      intro h'
      apply hu.1 x
      ext i
      fin_cases i <;> simp [h₀,h₁,h₂,h']
    have hv : x ∈ e.source := by rwa [he]
    have he'' : e x = e b := by
      rw [heq _ hv]
      ext i
      fin_cases i
      · exact (div_eq_iff h₃).mpr h₀
      · exact (div_eq_iff h₃).mpr h₁
      · exact (div_eq_iff h₃).mpr h₂
    rwa [e.injOn hv hb' he'']
  obtain ⟨x,h₀,hn'⟩ := hit hu hcU hU hs hz M hh
  simp [hM,sub_eq_zero] at h₀
  exact hn' (hb x h₀)

theorem every_plane [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s)
    (hn : ∃ y, s y ≠ 0) (hz : ∃ a, s a = 0) (M : Space 4 ≃L[ℂ] Space 4) :
    ∃ x, M (u x) 0 = 0 ∧ s x = 0 ∧ ¬ Regular U s x := by
  obtain ⟨φ,hp,hc,hφ⟩ := induced hu M.symm
  have he (x : B) (hx : u x 0 = 0) : M (u (φ x)) 0 = 0 := by
    obtain ⟨c,_,he⟩ := hφ x
    rw [he,map_smul,M.apply_symm_apply,Pi.smul_apply,hx,smul_zero]
  by_contra h
  obtain ⟨y,hy⟩ := hz
  obtain ⟨a,rfl⟩ := hp y
  obtain ⟨b,hb⟩ := hn
  obtain ⟨c,rfl⟩ := hp b
  refine hb (all_coordinates hu hcU hU (pullback hcU hU hs M.symm φ hc hφ) ⟨a,hy⟩ ?_ c)
  intro x hx
  apply regular_pull hcU hU M.symm φ hc hφ
  by_contra h'
  have hz' : s (φ x) = 0 := by_contra fun h₀ => h' (regular_of_ne hs.1 _ h₀)
  exact h ⟨φ x,he x hx,hz',h'⟩

theorem by_one_plane [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hn : ∃ y, s y ≠ 0) (M : Space 4 ≃L[ℂ] Space 4)
    (hp : ∀ x, M (u x) 0 = 0 → s x = 0 → Regular U s x) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  apply by_line hu hv ht hA s hs hd
  intro x _ _ hx
  obtain ⟨a,ha,hz,he⟩ := every_plane hu (fun i => (ht.1 i).1) hA.2.1
    (local_of_bundle ht hs hd) hn ⟨x,hx⟩ M
  exact he (hp a ha hz)

theorem plane (a b c : ℂ) :
    ∃ M : Space 4 ≃L[ℂ] Space 4, ∀ w, M w 0 = w 0 + a*w 1 + b*w 2 + c*w 3 := by
  let L : Space 4 ≃ₗ[ℂ] Space 4 :=
    { toFun := fun w => ![w 0 + a*w 1 + b*w 2 + c*w 3,w 1,w 2,w 3]
      invFun := fun w => ![w 0 - c*w 3 - b*w 2 - a*w 1,w 1,w 2,w 3]
      left_inv := by intro v;ext i;fin_cases i <;> simp
      right_inv := by intro v;ext i;fin_cases i <;> simp
      map_add' := by intro v w;ext i;fin_cases i <;> simp;ring
      map_smul' := by intro t v;ext i;fin_cases i <;> simp;ring }
  exact ⟨L.toContinuousLinearEquiv,fun _ => rfl⟩

def patch (u : B → Space 4) (D : Set B) (i : Fin 4) : Set (Space 3) :=
  (fun x => ratios (u x) i) '' {x | x ∈ D ∧ u x i ≠ 0}

theorem full_projection (hu : Projective u) (D : Set B)
    (h : ∀ M : Space 4 ≃L[ℂ] Space 4, ∃ x ∈ D, M (u x) 0 = 0) :
    ∃ (i : Fin 4) (f : Space 3 → ℂ), ContDiff ℝ 1 f ∧ f '' patch u D i = univ := by
  have hmiss : (∃ (i : Fin 4) (f : Space 3 → ℂ), ContDiff ℝ 1 f ∧ f '' patch u D i = univ) ∨
      ∀ (i : Fin 4) (f : Space 3 → ℂ), ContDiff ℝ 1 f →
        ∃ t, ∀ x ∈ D, u x i ≠ 0 → f (ratios (u x) i) ≠ t := by
    apply or_iff_not_imp_left.mpr
    intro hn i f hf
    by_contra! h'
    apply hn
    refine ⟨i,f,hf,eq_univ_of_forall fun t => ?_⟩
    obtain ⟨x,hx,hi,he⟩ := h' t
    exact ⟨_,⟨x,⟨hx,hi⟩,rfl⟩,he⟩
  rcases hmiss with h' | hm
  · exact h'
  exfalso
  obtain ⟨a,ha⟩ := hm 1 (fun v => -v 0) (by fun_prop)
  obtain ⟨b,hb⟩ := hm 2 (fun v => -(v 0 + a*v 1)) (by fun_prop)
  obtain ⟨c,hc⟩ := hm 3 (fun v => -(v 0 + a*v 1 + b*v 2)) (by fun_prop)
  obtain ⟨M,hM⟩ := plane a b c
  obtain ⟨x,hx,he⟩ := h M
  rw [hM] at he
  by_cases h₃ : u x 3 = 0
  · rw [h₃,mul_zero,add_zero] at he
    by_cases h₂ : u x 2 = 0
    · rw [h₂,mul_zero,add_zero] at he
      by_cases h₁ : u x 1 = 0
      · rw [h₁,mul_zero,add_zero] at he
        apply hu.1 x
        ext i
        fin_cases i <;> assumption
      apply ha x hx h₁
      change -(u x 0 / u x 1) = a
      field_simp
      linear_combination -he
    apply hb x hx h₂
    change -(u x 0 / u x 2 + a*(u x 1 / u x 2)) = b
    field_simp
    linear_combination -he
  apply hc x hx h₃
  change -(u x 0 / u x 3 + a*(u x 1 / u x 3) + b*(u x 2 / u x 3)) = c
  field_simp
  linear_combination -he

open Metric in
theorem size (hu : Projective u) (D : Set B)
    (h : ∀ M : Space 4 ≃L[ℂ] Space 4, ∃ x ∈ D, M (u x) 0 = 0) :
    ∃ i, 2 ≤ dimH (patch u D i) := by
  obtain ⟨i,f,hf,he⟩ := full_projection hu D h
  refine ⟨i,le_of_not_gt fun hl => ?_⟩
  have hh := hf.contDiffOn.dimH_image_le (convex_univ : Convex ℝ (univ : Set (Space 3)))
    (subset_univ (patch u D i))
  have hd : Dense (f '' patch u D i)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    simpa only [Complex.finrank_real_complex,Nat.cast_ofNat] using hh.trans_lt hl
  obtain ⟨z,hz⟩ := hd.nonempty
  rw [he] at hz
  exact hz (mem_univ z)

open Metric in
theorem lower_bound [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hn : ∃ y, s y ≠ 0) (hz : ∃ x, s x = 0) :
    ∃ i, 2 ≤ dimH (patch u {x | s x = 0 ∧ ¬ Regular U s x} i) := by
  apply size hu
  intro M
  obtain ⟨x,hx,hz',h⟩ := every_plane hu hcU hU hs hn hz M
  exact ⟨x,⟨hz',h⟩,hx⟩

open Metric in
theorem by_dimension [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hn : ∃ y, s y ≠ 0)
    (hp : ∀ i, dimH (patch u {x | s x = 0 ∧ ¬ Regular U s x} i) < 2) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  apply by_line hu hv ht hA s hs hd
  intro x _ _ hx
  obtain ⟨i,hi⟩ := lower_bound hu (fun i => (ht.1 i).1) hA.2.1
    (local_of_bundle ht hs hd) hn ⟨x,hx⟩
  exact (hp i).not_ge hi

end ProjectiveResidual

/-!
# Homogeneous pairs have a zero on every plane for nonzero weight

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveResidual with its dependencies and original credits.

A continuous pair on punctured complex four-space of nonzero integral
weight must vanish over each projective plane. For negative weight form
two invariant sections by multiplying by powers of different coordinates.
If the pair never vanishes along the plane, the sum of the first section
and the quaternionic rotation of the second vanishes in the plane at
exactly one point, contrary to the mixed line test. For positive weight,
conjugate and normalize to reduce to negative weight. Consequently a
nowhere vanishing homogeneous representative of a holomorphic direction
necessarily descends to a continuous lift on the base.
-/

namespace ProjectiveWeight
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveShear ProjectivePair ProjectiveBaseLocus ProjectiveResidual Filter Topology
open scoped ComplexConjugate
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

def Weight (f : Space 4 → Space 2) (k : ℕ) : Prop :=
  ContinuousOn f {0}ᶜ ∧ ∀ (z : Space 4), z ≠ 0 → ∀ c : ℂ, c ≠ 0 →
    f (c • z) = (c ^ k)⁻¹ • f z

noncomputable def sectionOf (u : B → Space 4) (f : Space 4 → Space 2) (k : ℕ)
    (a : Fin 4) (x : B) : Space 2 := u x a ^ k • f (u x)

theorem scale {f : Space 4 → Space 2} {k : ℕ} (hf : Weight f k)
    {v : Space 4} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) (a : Fin 4) :
    ((c • v) a)^k • f (c • v) = v a ^ k • f v := by
  rw [Pi.smul_apply,smul_eq_mul,mul_pow,hf.2 v hv c hc,mul_comm,mul_smul,
    smul_inv_smul₀ (pow_ne_zero k hc)]

theorem continuous_section (hu : Projective u)
    {f : Space 4 → Space 2} {k : ℕ} (hf : Weight f k) (a : Fin 4) :
    Continuous (sectionOf u f k a) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U,hc,hU⟩ := choose_coordinates hu
  obtain ⟨i,hi⟩ := hU x
  let w := fun y => i.insertNth (α := fun _ => ℂ) 1 (U x y)
  have he (y) (hy : y ∈ (U x).source) : w y = (u y i)⁻¹ • u y := by
    unfold w
    rw [(hi y hy).2]
    exact normalize _ _ (hi y hy).1
  have hw : ContinuousAt w x :=
    (insert_analytic i (U x x)).continuousAt.comp (f := ⇑(U x)) ((U x).continuousAt (hc x))
  have hn : w x ∈ ({0} : Set (Space 4))ᶜ := by
    change w x ≠ 0
    rw [he _ (hc x)]
    exact smul_ne_zero (inv_ne_zero (hi x (hc x)).1) (hu.1 x)
  have hg := hf.1.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hn)
  have hh : ContinuousAt (fun y => w y a ^ k • f (w y)) x :=
    (((continuous_apply a).continuousAt.comp (f := w) hw).pow k).smul (hg.comp hw)
  apply hh.congr
  filter_upwards [(U x).open_source.mem_nhds (hc x)] with y hy
  rw [he y hy]
  exact scale hf (hu.1 y) (inv_ne_zero (hi y hy).1) a

theorem factors (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {f : Space 4 → Space 2} {k : ℕ} (hf : Weight f k)
    (x : B) (hx : f (u x) ≠ 0) :
    ∃ r : B → Space 2, r x ≠ 0 ∧ ∀ a, ∃ g : B → ℂ,
      ∀ᶠ y in 𝓝 x, FactorAt U (sectionOf u f k a) r g y := by
  obtain ⟨i,hi⟩ := hU x
  let L := fun z : Space 3 => i.insertNth (α := fun _ => ℂ) 1 z
  let w := fun y => L (U x y)
  let r := f ∘ w
  have he (y) (hy : y ∈ (U x).source) : w y = (u y i)⁻¹ • u y := by
    unfold w L
    rw [(hi y hy).2]
    exact normalize _ _ (hi y hy).1
  refine ⟨r,?_,?_⟩
  · unfold r
    rw [Function.comp_apply,he x (hcU x),hf.2 _ (hu.1 x) _ (inv_ne_zero (hi x (hcU x)).1)]
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero _ (inv_ne_zero (hi x (hcU x)).1))) hx
  intro a
  refine ⟨fun y => w y a ^ k,?_⟩
  filter_upwards [(U x).open_source.mem_nhds (hcU x)] with y hy
  refine ⟨?_,?_,?_⟩
  · have hw : ContinuousAt w y :=
      (insert_analytic i (U x y)).continuousAt.comp (f := ⇑(U x)) ((U x).continuousAt hy)
    have hn : w y ∈ ({0} : Set (Space 4))ᶜ := by
      change w y ≠ 0
      rw [he y hy]
      exact smul_ne_zero (inv_ne_zero (hi y hy).1) (hu.1 y)
    exact (hf.1.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hn)).comp hw
  · filter_upwards [(U x).open_source.mem_nhds hy] with b hb
    unfold r
    rw [Function.comp_apply,he b hb]
    exact (scale hf (hu.1 b) (inv_ne_zero (hi b hb).1) a).symm
  obtain ⟨j,hj⟩ := hU y
  have ha := analytic_change hj hi y (hcU y) hy
  have hb : AnalyticAt ℂ (fun z => w ((U y).symm z)) (U y y) :=
    (insert_analytic i _).comp ha
  exact ((coordinate a _).comp (f := fun z => w ((U y).symm z)) hb).pow _

theorem zero_on_plane [T2Space B] [CompactSpace B] (hu : Projective u)
    {f : Space 4 → Space 2} {k : ℕ} (hk : k ≠ 0) (hf : Weight f k) :
    ∃ x, u x 0 = 0 ∧ f (u x) = 0 := by
  by_contra! hn
  obtain ⟨U,hcU,hU⟩ := choose_coordinates hu
  let s := sectionOf u f k 2
  let t := sectionOf u f k 3
  let a := fun x => s x + turn (t x)
  have ha : Continuous a :=
    (continuous_section hu hf 2).add (turn_cont.comp (continuous_section hu hf 3))
  have he (x : B) (hx : u x 0 = 0) : a x = 0 ↔ u x 2 = 0 ∧ u x 3 = 0 := by
    have hh := pair_eq _ _ (pair_det _ (hn x hx)) (u x 2 ^ k) (u x 3 ^ k)
    simpa only [smul_eq_zero,or_iff_left (hn x hx),pow_eq_zero_iff hk] using! hh
  have hh (x : B) : ∃ (G : B → Frame) (W : Set B), W ∈ 𝓝 x ∧ ContinuousOn G W ∧
      (∀ y ∈ W, (G y).det ≠ 0) ∧
      (u x 0 = 0 → AnalyticAt ℂ (fun z => let y := (U x).symm z
        ProjectiveMixed.flip ((G y).mulVec (a y))) (U x x)) := by
    by_cases hx : u x 0 = 0
    · obtain ⟨r,hr,hh⟩ := factors hu hcU hU hf x (hn x hx)
      obtain ⟨v,hv⟩ := hh 2
      obtain ⟨w,hw⟩ := hh 3
      obtain ⟨G,W,hW,hG,hI,hA⟩ := local_pair (s := s) (t := t) (r := r) (q := r)
        (f := v) (g := w) (hcU x) hv hw (pair_det _ hr)
      exact ⟨G,W,hW,hG,hI,fun _ => hA⟩
    exact ⟨fun _ => 1,univ,univ_mem,continuousOn_const,by simp,fun e => (hx e).elim⟩
  choose G W hw hg hn' hd using hh
  obtain ⟨p,c,_,hp⟩ := represent hu ![0,1,0,0]
    (fun h => one_ne_zero (congrFun h 1 : (1 : ℂ) = 0))
  have hp₀ : u p 0 = 0 := by simp [hp]
  have hp' : a p = 0 := (he p hp₀).mpr (by simp [hp])
  refine plane_test hu hcU (T := G) (fun i _ => ⟨W i,hw i,hg i,hn' i⟩) hU a ha
    (fun i hi _ => hd i hi) ?_ p hp₀ hp'
  intro x h₀ h₁ hx
  obtain ⟨h₂,h₃⟩ := (he x h₀).mp hx
  apply hu.1 x
  ext i
  fin_cases i <;> assumption

theorem on_translates [T2Space B] [CompactSpace B] (hu : Projective u)
    {f : Space 4 → Space 2} {k : ℕ} (hk : k ≠ 0) (hf : Weight f k)
    (M : Space 4 ≃L[ℂ] Space 4) :
    ∃ x, M (u x) 0 = 0 ∧ f (u x) = 0 := by
  have hw : Weight (f ∘ M.symm) k := by
    refine ⟨hf.1.comp M.symm.continuous.continuousOn (fun x hx =>
      M.symm.map_ne_zero_iff.mpr hx),?_⟩
    intro z hz c hc
    rw [Function.comp_apply,map_smul]
    exact hf.2 _ (M.symm.map_ne_zero_iff.mpr hz) _ hc
  obtain ⟨x,hx,hz⟩ := zero_on_plane hu hk hw
  have hn : M.symm (u x) ≠ 0 := M.symm.map_ne_zero_iff.mpr (hu.1 x)
  obtain ⟨y,c,hc,hy⟩ := represent hu _ hn
  refine ⟨y,?_,?_⟩
  · rw [hy,map_smul,M.apply_symm_apply,Pi.smul_apply,hx,smul_zero]
  change f (M.symm (u x)) = 0 at hz
  rw [hy,hf.2 _ hn _ hc,hz,smul_zero]

open Metric in
theorem dimension [T2Space B] [CompactSpace B] (hu : Projective u)
    {f : Space 4 → Space 2} {k : ℕ} (hk : k ≠ 0) (hf : Weight f k) :
    ∃ i, 2 ≤ dimH (patch u {x | f (u x) = 0} i) := by
  apply size hu
  intro M
  obtain ⟨x,hx,h⟩ := on_translates hu hk hf M
  exact ⟨x,h,hx⟩

def Homogeneous (f : Space 4 → Space 2) (k : ℤ) : Prop :=
  ContinuousOn f {0}ᶜ ∧ ∀ (z : Space 4), z ≠ 0 → ∀ c : ℂ, c ≠ 0 →
    f (c • z) = c ^ k • f z

theorem turn_scale (c : ℂ) (w : Space 2) : turn (c • w) = conj c • turn w := by
  ext i
  fin_cases i <;> simp [turn]

theorem turn_eq (w : Space 2) : turn w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa [turn] using congrFun h 1
    · simpa [turn] using congrFun h 0
  intro h
  rw [h]
  ext i
  fin_cases i <;> simp [turn]

theorem negative {f : Space 4 → Space 2} {k : ℕ} (hf : Homogeneous f (k : ℤ)) :
    ∃ g : Space 4 → Space 2, Weight g k ∧ ∀ z, z ≠ 0 → (g z = 0 ↔ f z = 0) := by
  let r := fun z : Space 4 => ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k
  have hr : Continuous r := by unfold r;fun_prop
  have hn (z : Space 4) (hz : z ≠ 0) : r z ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))
  let g := fun z => (r z)⁻¹ • turn (f z)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · exact (hr.continuousOn.inv₀ (fun z hz => hn z hz)).smul (turn_cont.comp_continuousOn hf.1)
  · intro z hz c hc
    have he : r (c • z) = (conj c ^ k) * (c ^ k) * r z := by
      unfold r
      rw [norm_smul,mul_pow,Complex.ofReal_mul,Complex.sq_norm,
        Complex.normSq_eq_conj_mul_self,mul_pow,mul_pow]
    unfold g
    rw [he,hf.2 z hz c hc,zpow_natCast,turn_scale,map_pow,smul_smul,smul_smul]
    congr 1
    have hc' : conj c ≠ 0 := by simpa
    field_simp
  intro z hz
  simp only [g,smul_eq_zero,inv_eq_zero,or_iff_right (hn z hz),turn_eq]

theorem reduce {f : Space 4 → Space 2} {k : ℤ} (hk : k ≠ 0) (hf : Homogeneous f k) :
    ∃ (n : ℕ) (g : Space 4 → Space 2), n ≠ 0 ∧ Weight g n ∧
      ∀ z, z ≠ 0 → (g z = 0 ↔ f z = 0) := by
  cases k with
  | ofNat n =>
    obtain ⟨g,hg,he⟩ := negative (k := n) hf
    exact ⟨n,g,fun h => hk (by rw [h];rfl),hg,he⟩
  | negSucc n =>
    refine ⟨n+1,f,Nat.succ_ne_zero n,⟨hf.1,?_⟩,fun _ _ => Iff.rfl⟩
    intro z hz c hc
    rw [hf.2 z hz c hc,Int.negSucc_eq,← Nat.cast_add_one,zpow_neg,zpow_natCast]

theorem must_vanish [T2Space B] [CompactSpace B] (hu : Projective u)
    {f : Space 4 → Space 2} {k : ℤ} (hk : k ≠ 0) (hf : Homogeneous f k)
    (M : Space 4 ≃L[ℂ] Space 4) :
    ∃ x, M (u x) 0 = 0 ∧ f (u x) = 0 := by
  obtain ⟨_,_,hn,hg,he⟩ := reduce hk hf
  obtain ⟨x,hx,h⟩ := on_translates hu hn hg M
  exact ⟨x,hx,(he _ (hu.1 x)).mp h⟩

theorem weight_zero [T2Space B] [CompactSpace B] (hu : Projective u)
    {f : Space 4 → Space 2} {k : ℤ} (hf : Homogeneous f k)
    (M : Space 4 ≃L[ℂ] Space 4) (hn : ∀ x, M (u x) 0 = 0 → f (u x) ≠ 0) :
    k = 0 := by
  by_contra hk
  obtain ⟨x,hx,h⟩ := must_vanish hu hk hf M
  exact hn x hx h

theorem invariant (hu : Projective u) {f : Space 4 → Space 2} (hf : Homogeneous f 0) :
    Continuous (fun x => f (u x)) := by
  have hw : Weight f 0 := by
    refine ⟨hf.1,fun z hz c hc => ?_⟩
    simp [hf.2 z hz c hc]
  have he : sectionOf u f 0 0 = fun x => f (u x) := by ext x i;simp [sectionOf]
  exact he ▸ continuous_section hu hw 0

theorem by_weight [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    {f : Space 4 → Space 2} {k : ℤ} (hf : Homogeneous f k)
    (hn : ∀ x, f (u x) ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2, (T i x).mulVec (f (u x)) b ≠ 0 →
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y).mulVec (f (u y)) a / (T i y).mulVec (f (u y)) b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  have he := weight_zero hu hf (ContinuousLinearEquiv.refl ℂ _) (fun x _ => hn x)
  subst k
  exact direction hv ht hA _ (invariant hu hf) hn hd

end ProjectiveWeight

/-!
# Homogenizing a continuous lift on the punctured cone

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveWeight and the original credits from its dependencies.

Suppose that a continuous nonzero vector on punctured four-space determines
the same direction along each complex ray. Lift the scalar ratios under
circle rotation to continuous logarithms using covering homotopy. Their
increments over a period are constant by connectedness. Subtract the linear
term, then average over a period to correct the representatives by a
continuous scalar. Radial normalization gives homogeneous vectors. The
weight must be zero by the plane obstruction. This gives a continuous
nonvanishing lift over projective three-space. For a direction holomorphic
in the local bundle frames this implies the desired deformation.
-/

namespace ProjectiveCircle
open OMA.S_mo_179573 Set Filter Topology Complex
variable {X : Type} [TopologicalSpace X]

noncomputable def rot (t : ℝ) := exp ((t : ℂ) * (2 * Real.pi * I))

theorem rot_zero : rot 0 = 1 := by simp [rot]
theorem rot_one : rot 1 = 1 := by simp [rot,exp_two_pi_mul_I]
theorem rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by
  simp [rot,add_mul,exp_add]
theorem rot_ne (t : ℝ) : rot t ≠ 0 := exp_ne_zero _
theorem rot_norm (t : ℝ) : ‖rot t‖ = 1 := by
  unfold rot
  rw [← mul_assoc,← ofReal_ofNat,← ofReal_mul,← ofReal_mul,norm_exp_ofReal_mul_I]
theorem rot_cont : Continuous rot := by unfold rot;fun_prop

theorem log_family (r : X → ℝ → ℂ) (hr : Continuous (Function.uncurry r))
    (hn : ∀ x t, r x t ≠ 0) (he : ∀ x, r x 0 = 1) :
    ∃ L : X → ℝ → ℂ, Continuous (Function.uncurry L) ∧
      (∀ x t, exp (L x t) = r x t) ∧ ∀ x, L x 0 = 0 := by
  let F : C(unitInterval × (X × ℝ), {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨r p.2.1 (p.1.val * p.2.2),hn _ _⟩,
      (hr.comp (f := fun p : unitInterval × (X × ℝ) => (p.2.1,p.1.val * p.2.2))
        (by fun_prop)).subtype_mk _⟩
  let f : C(X × ℝ, ℂ) := 0
  have h₀ (p : X × ℝ) : F (0,p) = (⟨exp (f p),exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change r p.1 (0 * p.2) = exp 0
    simp [he]
  let g := isCoveringMap_exp.liftHomotopy F f h₀
  have hg (s : unitInterval) (x : X) (t : ℝ) : exp (g (s,x,t)) = r x (s.val * t) :=
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts F f h₀) (s,x,t))
  refine ⟨fun x t => g (1,x,t),
    g.continuous.comp (f := fun p : X × ℝ => ((1 : unitInterval),p)) (by fun_prop),?_,?_⟩
  · intro x t
    simpa using hg 1 x t
  intro x
  have hc : Continuous (fun s : unitInterval => g (s,x,0)) := by fun_prop
  have hh : (fun s : unitInterval => g (s,x,0)) = fun _ => (0 : ℂ) := by
    apply isCoveringMap_exp.eq_of_comp_eq hc continuous_const _ 0
    · exact isCoveringMap_exp.liftHomotopy_zero F f h₀ (x,0)
    funext s
    apply Subtype.ext
    change exp (g (s,x,0)) = exp 0
    rw [hg,mul_zero,he,exp_zero]
  exact congrFun hh 1

theorem log_rule (R : X → ℝ → X) (r : X → ℝ → ℂ)
    (h : ∀ x s t, r x (s+t) = r (R x s) t * r x s)
    (L : X → ℝ → ℂ) (hc : Continuous (Function.uncurry L))
    (he : ∀ x t, exp (L x t) = r x t) (h₀ : ∀ x, L x 0 = 0)
    (x : X) (s t : ℝ) :
    L x (s+t) = L (R x s) t + L x s := by
  have hc' (x : X) : Continuous (L x) :=
    hc.comp (f := fun t => (x,t)) (continuous_const.prodMk continuous_id)
  have hf : Continuous (fun t => L x (s+t)) := (hc' x).comp (continuous_const.add continuous_id)
  have hg := (hc' (R x s)).add (continuous_const (y := L x s))
  have hh : (fun t => L x (s+t)) = fun t => L (R x s) t + L x s := by
    apply isCoveringMap_exp.eq_of_comp_eq hf hg _ 0
    · simp [h₀]
    funext t
    apply Subtype.ext
    change exp (L x (s+t)) = exp (L (R x s) t + L x s)
    rw [exp_add,he,he,he,h]
  exact congrFun hh t

theorem degree [ConnectedSpace X] (r : X → ℝ → ℂ)
    (h : ∀ x, r x 1 = 1)
    (L : X → ℝ → ℂ) (hc : Continuous (Function.uncurry L))
    (he : ∀ x t, exp (L x t) = r x t) :
    ∃ k : ℤ, ∀ x, L x 1 = k * (2 * Real.pi * I) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have h' (x) : exp (L x 1) = 1 := (he x 1).trans (h x)
  obtain ⟨k,hk⟩ := exp_eq_one_iff.mp (h' a)
  have hf : Continuous (fun x => L x 1) :=
    hc.comp (f := fun x => (x,(1 : ℝ))) (continuous_id.prodMk continuous_const)
  have hh : (fun x => L x 1) = fun _ => L a 1 := by
    apply isCoveringMap_exp.eq_of_comp_eq hf continuous_const _ a rfl
    exact funext fun x => Subtype.ext ((h' x).trans (h' a).symm)
  exact ⟨k,fun x => (congrFun hh x).trans hk⟩

theorem average (R : X → ℝ → X) (D : X → ℝ → ℂ) (hc : Continuous (Function.uncurry D))
    (h : ∀ x s t, D x (s+t) = D (R x s) t + D x s) (h₁ : ∀ x, D x 1 = 0) :
    ∃ A : X → ℂ, Continuous A ∧ ∀ x s, A (R x s) + D x s = A x := by
  let A := fun x => ∫ t in (0:ℝ)..1, D x t
  have hd (x : X) : Continuous (D x) :=
    hc.comp (f := fun t => (x,t)) (continuous_const.prodMk continuous_id)
  refine ⟨A,intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1,?_⟩
  intro x s
  have hp : Function.Periodic (D x) 1 := fun t => by rw [h,h₁,zero_add]
  have he : (fun t => D x (t+s)) = fun t => D (R x s) t + D x s :=
    funext fun t => by rw [add_comm,h]
  have hh := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (D x) s
  rw [he,zero_add,add_comm (1 : ℝ) s,hp.intervalIntegral_add_eq s 0,zero_add,
    intervalIntegral.integral_add ((hd _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,one_smul] at hh
  exact hh

theorem correct [ConnectedSpace X] (R : X → ℝ → X)
    (r : X → ℝ → ℂ) (hr : Continuous (Function.uncurry r))
    (hn : ∀ x t, r x t ≠ 0) (h₀ : ∀ x, r x 0 = 1) (h₁ : ∀ x, r x 1 = 1)
    (h : ∀ x s t, r x (s+t) = r (R x s) t * r x s) :
    ∃ (k : ℤ) (b : X → ℂ), Continuous b ∧ (∀ x, b x ≠ 0) ∧
      ∀ x t, b (R x t) * r x t = rot t ^ k * b x := by
  obtain ⟨L,hc,he,hl⟩ := log_family r hr hn h₀
  obtain ⟨k,hk⟩ := degree r h₁ L hc he
  let D := fun x (t : ℝ) => L x t - k * ((t : ℂ) * (2 * Real.pi * I))
  have hd : Continuous (Function.uncurry D) := by
    change Continuous (fun p : X × ℝ =>
      Function.uncurry L p - k * ((p.2 : ℂ) * (2 * Real.pi * I)))
    fun_prop
  have hD (x) (s t : ℝ) : D x (s+t) = D (R x s) t + D x s := by
    unfold D
    rw [log_rule R r h L hc he hl,ofReal_add]
    ring
  obtain ⟨A,hA,ha⟩ := average R D hd hD (fun x => by simp [D,hk])
  refine ⟨k,fun x => exp (A x),continuous_exp.comp hA,fun _ => exp_ne_zero _,?_⟩
  intro x t
  have hg : A (R x t) + L x t = k * ((t : ℂ) * (2 * Real.pi * I)) + A x := by
    have hh := ha x t
    unfold D at hh
    linear_combination hh
  rw [← he,← exp_add,hg,exp_add,exp_int_mul]
  rfl

theorem scalar {Y : Type} [TopologicalSpace Y] (f g : Y → Space 2)
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, f x ≠ 0)
    (he : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ g x = c • f x) :
    ∃ r : Y → ℂ, Continuous r ∧ (∀ x, r x ≠ 0) ∧ ∀ x, g x = r x • f x := by
  choose r hr h using he
  refine ⟨r,?_,hr,h⟩
  rw [continuous_iff_continuousAt]
  intro y
  have hh : ∃ i, f y i ≠ 0 := by
    by_contra! h'
    exact hn y (funext h')
  obtain ⟨i,hi⟩ := hh
  have hc := ((continuous_apply i).comp hf).continuousAt (x := y)
  have hd := ((continuous_apply i).comp hg).continuousAt (x := y)
  apply (hd.div hc hi).congr
  filter_upwards [hc.eventually_ne hi] with z hz
  exact (div_eq_iff (show f z i ≠ 0 from hz)).mpr (congrFun (h z) i)

theorem equivariant [ConnectedSpace X] (R : X → ℝ → X)
    (hc : Continuous (Function.uncurry R))
    (h₀ : ∀ x, R x 0 = x) (h₁ : ∀ x, R x 1 = x) (hadd : ∀ x s t, R x (s+t) = R (R x s) t)
    (f : X → Space 2) (hf : Continuous f) (hn : ∀ x, f x ≠ 0)
    (he : ∀ x t, ∃ c : ℂ, c ≠ 0 ∧ f (R x t) = c • f x) :
    ∃ (k : ℤ) (g : X → Space 2), Continuous g ∧
      (∀ x, ∃ c : ℂ, c ≠ 0 ∧ g x = c • f x) ∧
      ∀ x t, g (R x t) = rot t ^ k • g x := by
  obtain ⟨a,ha,ha',h⟩ := scalar (fun p : X × ℝ => f p.1) (fun p => f (R p.1 p.2))
    (hf.comp continuous_fst) (hf.comp hc) (fun p => hn _) (fun p => he _ _)
  let r := Function.curry a
  have hh (x t) : f (R x t) = r x t • f x := h (x,t)
  have hr (x t) (ht : R x t = x) : r x t = 1 := by
    apply smul_left_injective ℂ (hn x)
    dsimp only
    rw [← hh,ht,one_smul]
  have hd (x s t) : r x (s+t) = r (R x s) t * r x s := by
    apply smul_left_injective ℂ (hn x)
    dsimp only
    rw [← hh,mul_smul,← hh,← hh,hadd]
  obtain ⟨k,b,hb,hb',he'⟩ := correct R r ha (fun x t => ha' (x,t))
    (fun x => hr _ _ (h₀ x)) (fun x => hr _ _ (h₁ x)) hd
  refine ⟨k,fun x => b x • f x,hb.smul hf,fun x => ⟨_,hb' x,rfl⟩,?_⟩
  intro x t
  dsimp only
  rw [hh,smul_smul,he',mul_smul]

abbrev Cone := ↥(({0} : Set (Space 4))ᶜ)

theorem connected : ConnectedSpace Cone := by
  have hr : 1 < Module.rank ℝ (Space 4) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Space,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  exact isConnected_iff_connectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank hr 0).isConnected

noncomputable def act (x : Cone) (t : ℝ) : Cone :=
  ⟨rot t • x.val,smul_ne_zero (rot_ne t) (show x.val ≠ 0 from x.property)⟩

theorem act_cont : Continuous (Function.uncurry act) :=
  ((rot_cont.comp (continuous_snd (X := Cone))).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

noncomputable def radius (x : Cone) : ℂ := ‖x.val‖

theorem radius_cont : Continuous radius := by unfold radius;fun_prop
theorem radius_ne (x : Cone) : radius x ≠ 0 :=
  ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.property)

noncomputable def unitVec (x : Cone) : Cone :=
  ⟨(radius x)⁻¹ • x.val,smul_ne_zero (inv_ne_zero (radius_ne x)) (show x.val ≠ 0 from x.property)⟩

theorem unit_cont : Continuous unitVec :=
  ((radius_cont.inv₀ radius_ne).smul continuous_subtype_val).subtype_mk _

theorem polar (c : ℂ) : ∃ t, (‖c‖ : ℂ) * rot t = c := by
  refine ⟨arg c / (2 * Real.pi),?_⟩
  have hh : rot (arg c / (2 * Real.pi)) = exp (arg c * I) := by
    unfold rot
    congr 1
    push_cast
    have hn : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [hh,norm_mul_exp_arg_mul_I]

theorem extend (k : ℤ) (g : Cone → Space 2) (hg : Continuous g)
    (h : ∀ x t, g (act x t) = rot t ^ k • g x) :
    ∃ a : Cone → Space 2, Continuous a ∧
      (∀ x, a x = radius x ^ k • g (unitVec x)) ∧
      ∀ x y : Cone, ∀ c : ℂ, c ≠ 0 → y.val = c • x.val → a y = c ^ k • a x := by
  let a := fun x => radius x ^ k • g (unitVec x)
  refine ⟨a,(radius_cont.zpow₀ k (fun x => Or.inl (radius_ne x))).smul (hg.comp unit_cont),
    fun _ => rfl,?_⟩
  intro x y c hc he
  obtain ⟨t,ht⟩ := polar c
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  have hr : radius y = ‖c‖ * radius x := by
    unfold radius
    rw [he,norm_smul,ofReal_mul]
  have hu : unitVec y = act (unitVec x) t := by
    apply Subtype.ext
    change (radius y)⁻¹ • y.val = rot t • (radius x)⁻¹ • x.val
    rw [he,hr,smul_smul,smul_smul]
    congr 1
    calc
      _ = ((‖c‖ : ℂ) * radius x)⁻¹ * ((‖c‖ : ℂ) * rot t) := by rw [ht]
      _ = _ := by field_simp [radius_ne x]
  unfold a
  rw [hu,h,hr,mul_zpow,smul_smul,smul_smul]
  congr 1
  rw [mul_right_comm,← mul_zpow,ht]

open ProjectiveWeight

theorem homogenize (f : Space 4 → Space 2) (hf : ContinuousOn f {0}ᶜ)
    (hn : ∀ x, x ≠ 0 → f x ≠ 0)
    (he : ∀ x, x ≠ 0 → ∀ c : ℂ, c ≠ 0 → ∃ b : ℂ, b ≠ 0 ∧ f (c • x) = b • f x) :
    ∃ (k : ℤ) (g : Space 4 → Space 2), Homogeneous g k ∧
      ∀ x, x ≠ 0 → ∃ b : ℂ, b ≠ 0 ∧ g x = b • f x := by
  let _ := connected
  have h₀ (x : Cone) : act x 0 = x := Subtype.ext (by simp [act,rot_zero])
  have h₁ (x : Cone) : act x 1 = x := Subtype.ext (by simp [act,rot_one])
  have hadd (x : Cone) (s t : ℝ) : act x (s+t) = act (act x s) t := by
    apply Subtype.ext
    change rot (s+t) • x.val = rot t • rot s • x.val
    rw [rot_add,mul_comm,mul_smul]
  let F := fun x : Cone => f x.val
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hf
  obtain ⟨k,g,hg,hg',hrot⟩ := equivariant act act_cont h₀ h₁ hadd F hF
    (fun x => hn _ x.property) (fun x t => he _ x.property _ (rot_ne t))
  obtain ⟨a,ha,ha',hw⟩ := extend k g hg hrot
  let G := fun z : Space 4 => if h : z ≠ 0 then a ⟨z,h⟩ else 0
  have hG (z : Cone) : G z.val = a z := dif_pos (show z.val ≠ 0 from z.property)
  refine ⟨k,G,⟨?_,?_⟩,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show (({0} : Set (Space 4))ᶜ).domRestrict G = a from funext hG).symm ▸ ha
  · intro z hz c hc
    have h := hw ⟨z,hz⟩ ⟨c • z,smul_ne_zero hc hz⟩ c hc rfl
    rw [← hG,← hG] at h
    exact h
  intro z hz
  let x : Cone := ⟨z,hz⟩
  obtain ⟨d,hd,hd'⟩ := hg' (unitVec x)
  obtain ⟨b,hb,hb'⟩ := he z hz _ (inv_ne_zero (radius_ne x))
  refine ⟨radius x ^ k * (d * b),mul_ne_zero (zpow_ne_zero _ (radius_ne x)) (mul_ne_zero hd hb),?_⟩
  change G x.val = _
  have hh : F (unitVec x) = b • f z := hb'
  rw [hG,ha',hd',hh,mul_smul,mul_smul]

theorem descend {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {u : B → Space 4} (hu : Projective u)
    (f : Space 4 → Space 2) (hf : ContinuousOn f {0}ᶜ)
    (hn : ∀ x, x ≠ 0 → f x ≠ 0)
    (he : ∀ x, x ≠ 0 → ∀ c : ℂ, c ≠ 0 → ∃ b : ℂ, b ≠ 0 ∧ f (c • x) = b • f x) :
    ∃ s : B → Space 2, Continuous s ∧ (∀ x, s x ≠ 0) ∧
      ∀ x, ∃ c : ℂ, c ≠ 0 ∧ s x = c • f (u x) := by
  obtain ⟨k,g,hg,hh⟩ := homogenize f hf hn he
  have h (x : B) : g (u x) ≠ 0 := by
    obtain ⟨c,hc,e⟩ := hh _ (hu.1 x)
    rw [e]
    exact smul_ne_zero hc (hn _ (hu.1 x))
  have hk := weight_zero hu hg (ContinuousLinearEquiv.refl ℂ _) (fun x _ => h x)
  subst k
  exact ⟨_,invariant hu hg,h,fun x => hh _ (hu.1 x)⟩

open ProjectiveDirection

theorem by_cone {B F : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [TopologicalSpace F] {u : B → Space 4} {v : F → Space 2}
    {U : B → OpenPartialHomeomorph B (Space 3)} {T : B → B → Frame}
    {A : Atlas (B × F)} (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (f : Space 4 → Space 2) (hf : ContinuousOn f {0}ᶜ)
    (hn : ∀ x, x ≠ 0 → f x ≠ 0)
    (he : ∀ x, x ≠ 0 → ∀ c : ℂ, c ≠ 0 → ∃ b : ℂ, b ≠ 0 ∧ f (c • x) = b • f x)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2, (T i x).mulVec (f (u x)) b ≠ 0 →
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y).mulVec (f (u y)) a / (T i y).mulVec (f (u y)) b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  obtain ⟨s,hs,hns,h⟩ := descend hu f hf hn he
  refine direction hv ht hA s hs hns ?_
  intro i x hx a b hb
  have hb' : (T i x).mulVec (f (u x)) b ≠ 0 := by
    obtain ⟨c,_,hc⟩ := h x
    intro h'
    apply hb
    rw [hc,Matrix.mulVec_smul,Pi.smul_apply,h',smul_zero]
  apply (hd i x hx a b hb').congr_of_eventuallyEq
  filter_upwards with z
  obtain ⟨c,hc,he⟩ := h ((U i).symm z)
  dsimp only
  rw [he,Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ hc]

end ProjectiveCircle

/-!
# Extracting a local analytic graph from a projected set

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.

Let a closed subset of complex three-space project onto complex two-space.
Suppose each point has a local scalar analytic equation vanishing on the set
and nontrivial on the vertical fiber as a germ. Baire and compactness give
a minimal compact subset still covering an open patch. Every relative
neighborhood there projects onto a set with interior. If every local
equation had vanishing vertical derivative on this compact subset, repeated
differentiation would force infinite order on the fiber. At a regular point
the analytic implicit function theorem then produces a graph in the set.
-/

namespace ProjectiveGraph
open OMA.S_mo_179573 Set Filter Topology
open scoped ContDiff

abbrev Base := Space 2
abbrev Total := Base × ℂ

theorem compact_patch (Y : Set Total) (hc : IsClosed Y)
    (hp : ∀ z : Base, ∃ t : ℂ, (z,t) ∈ Y) :
    ∃ K ⊆ Y, IsCompact K ∧ (interior (Prod.fst '' K)).Nonempty := by
  let S := fun n : ℕ => Metric.closedBall (0 : Total) n ∩ Y
  have hS (n : ℕ) : IsCompact (S n) := (isCompact_closedBall _ _).inter_right hc
  by_contra h
  have hm (n : ℕ) : IsMeagre (Prod.fst '' S n) := by
    apply IsNowhereDense.isMeagre
    apply ((hS n).image continuous_fst).isClosed.isNowhereDense_iff.mpr
    exact not_nonempty_iff_eq_empty.mp fun hn => h ⟨S n,inter_subset_right,hS n,hn⟩
  apply not_isMeagre_of_isOpen (isOpen_univ (X := Base)) univ_nonempty
  refine IsMeagre.mono ?_ (isMeagre_iUnion hm)
  intro z _
  obtain ⟨t,ht⟩ := hp z
  obtain ⟨n,hn⟩ := exists_nat_gt (dist (z,t) (0 : Total))
  exact mem_iUnion.mpr ⟨n,(z,t),⟨Metric.mem_closedBall.mpr hn.le,ht⟩,rfl⟩

theorem minimal_patch (W : Set Base) (K : Set Total) (hc : IsCompact K)
    (hp : W ⊆ Prod.fst '' K) :
    ∃ L ⊆ K, Minimal (fun L : Set Total => IsCompact L ∧ W ⊆ Prod.fst '' L) L := by
  let P := {L : Set Total | IsCompact L ∧ W ⊆ Prod.fst '' L}
  refine zorn_superset_nonempty P ?_ K ⟨hc,hp⟩
  intro c hcp ht hn
  obtain ⟨k,hk⟩ := hn
  have hc' (s : Set Total) (hs : s ∈ c) : IsCompact s := (hcp hs).1
  have hf (s : Set Total) (hs : s ∈ c) : IsClosed s := (hc' s hs).isClosed
  refine ⟨⋂₀ c,⟨(hc' k hk).of_isClosed_subset (isClosed_sInter hf) (sInter_subset_of_mem hk),?_⟩,
    fun s hs => sInter_subset_of_mem hs⟩
  intro z hz
  let F := fun s : c => s.val ∩ (Prod.fst ⁻¹' {z} : Set Total)
  have hcc (s : c) : IsCompact (F s) :=
    (hc' _ s.property).inter_right (isClosed_singleton.preimage continuous_fst)
  have hd : Directed (· ⊇ ·) F := by
    intro s t
    obtain ⟨a,ha,h₁,h₂⟩ := (show IsChain (· ⊇ ·) c from ht.symm).directedOn
      s.val s.property t.val t.property
    exact ⟨⟨a,ha⟩,inter_subset_inter_left _ h₁,inter_subset_inter_left _ h₂⟩
  have he (s : c) : (F s).Nonempty := by
    obtain ⟨y,hy,hy'⟩ := (hcp s.property).2 hz
    exact ⟨y,hy,hy'⟩
  let _ : Nonempty c := ⟨⟨k,hk⟩⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd he hcc (fun s => (hcc s).isClosed)
  exact ⟨y,mem_sInter.mpr fun s hs => (mem_iInter.mp hy ⟨s,hs⟩).1,(mem_iInter.mp hy ⟨k,hk⟩).2⟩

theorem patch_image {W : Set Base} {K : Set Total}
    (ho : IsOpen W) (hm : Minimal (fun L : Set Total => IsCompact L ∧ W ⊆ Prod.fst '' L) K)
    {y : Total} (hy : y ∈ K) {N : Set Total} (hn : N ∈ 𝓝 y) :
    ∃ z : Base, ∀ᶠ w in 𝓝 z, ∃ t : ℂ, (w,t) ∈ K ∩ N := by
  obtain ⟨U,hu,huo,hyu⟩ := mem_nhds_iff.mp hn
  have hc := hm.1.1.diff huo
  have he : ¬ W ⊆ Prod.fst '' (K \ U) := by
    intro h
    have ha : K ⊆ K \ U := hm.2 ⟨hc,h⟩ sdiff_subset
    exact (ha hy).2 hyu
  obtain ⟨z,hz,hz'⟩ := not_subset.mp he
  refine ⟨z,?_⟩
  filter_upwards [ho.mem_nhds hz, (hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hz']
    with w hw hw'
  obtain ⟨⟨a,t⟩,h₁,h₂⟩ := hm.1.2 hw
  change a = w at h₂
  subst w
  refine ⟨t,h₁,hu ?_⟩
  by_contra h₃
  exact hw' ⟨(a,t),⟨h₁,h₃⟩,rfl⟩

noncomputable def vertical (f : Total → ℂ) (y : Total) : ℂ := fderiv ℂ f y (0,1)

theorem vertical_analytic {f : Total → ℂ} {y : Total} (ha : AnalyticAt ℂ f y) :
    AnalyticAt ℂ (vertical f) y :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : Total)).analyticAt _).comp ha.fderiv

theorem vertical_order {K : Set Total}
    (hd : ∀ y ∈ K, ∀ f : Total → ℂ, AnalyticAt ℂ f y →
      (∀ᶠ u in 𝓝 y, u ∈ K → f u = 0) → vertical f y = 0)
    {y : Total} (hy : y ∈ K) (n : ℕ)
    (f : Total → ℂ) (ha : AnalyticAt ℂ f y) (hz : ∀ᶠ u in 𝓝 y, u ∈ K → f u = 0) :
    n ≤ analyticOrderAt (fun t => f (y.1,t)) y.2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hh : AnalyticAt ℂ (fun t => f (y.1,t)) y.2 :=
      ha.comp (f := fun t => (y.1,t)) (analyticAt_const.prod analyticAt_id)
    rw [Nat.cast_add_one, ← analyticOrderAt_deriv_ge_iff hh (hz.self_of_nhds hy)]
    have he : deriv (fun t => f (y.1,t)) =ᶠ[𝓝 y.2] fun t => vertical f (y.1,t) := by
      have hl : Continuous (fun t : ℂ => (y.1,t)) := continuous_const.prodMk continuous_id
      filter_upwards [hl.continuousAt.eventually ha.eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (y.1,t)) t
        ((hasDerivAt_const t y.1).prodMk (hasDerivAt_id' t))).deriv
    rw [analyticOrderAt_congr he]
    apply ih _ (vertical_analytic ha)
    filter_upwards [ha.eventually_analyticAt,eventually_eventually_nhds.mpr hz] with u hu hu' hK
    exact hd u hK f hu hu'

theorem regular_point {K : Set Total} {y : Total} (hy : y ∈ K)
    (f : Total → ℂ) (ha : AnalyticAt ℂ f y) (hz : ∀ᶠ u in 𝓝 y, u ∈ K → f u = 0)
    (hn : ¬ ∀ᶠ t in 𝓝 y.2, f (y.1,t) = 0) :
    ∃ p ∈ K, ∃ g : Total → ℂ, AnalyticAt ℂ g p ∧
      (∀ᶠ u in 𝓝 p, u ∈ K → g u = 0) ∧ vertical g p ≠ 0 := by
  by_contra! h
  exact hn (analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr
    fun n => vertical_order h hy n f ha hz))

theorem implicit_graph {p : Total} {f : Total → ℂ} (ha : AnalyticAt ℂ f p)
    (hn : vertical f p ≠ 0) :
    ∃ g : Base → ℂ, ∀ᶠ u in 𝓝 p, AnalyticAt ℂ g u.1 ∧ (f u = f p → g u.1 = u.2) := by
  let L := fderiv ℂ f p ∘L ContinuousLinearMap.inr ℂ Base ℂ
  have hl : L 1 ≠ 0 := hn
  have he (t : ℂ) : L t = t * L 1 := by
    simpa using L.map_smul t (1 : ℂ)
  have hi : Function.Injective (L : ℂ →ₗ[ℂ] ℂ) := by
    intro a b hab
    change L a = L b at hab
    rw [he,he b] at hab
    exact mul_right_cancel₀ hl hab
  have hj : L.IsInvertible := by
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, ?_⟩
    ext
    rfl
  have hc := ha.contDiffAt (n := ω)
  refine ⟨hc.implicitFunction (by simp) hj,?_⟩
  have hg := (hc.contDiffAt_implicitFunction (by simp) hj).analyticAt
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction (by simp) hj,
    continuous_fst.continuousAt.eventually hg.eventually_analyticAt] with u hu hu'
  exact ⟨hu',hu.mp⟩

theorem graph (Y : Set Total) (hc : IsClosed Y)
    (hp : ∀ z : Base, ∃ t : ℂ, (z,t) ∈ Y)
    (hf : ∀ y ∈ Y, ∃ f : Total → ℂ, AnalyticAt ℂ f y ∧
      (∀ᶠ u in 𝓝 y, u ∈ Y → f u = 0) ∧ ¬ ∀ᶠ t in 𝓝 y.2, f (y.1,t) = 0) :
    ∃ (z : Base) (g : Base → ℂ), AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, (w,g w) ∈ Y := by
  obtain ⟨K,hk,hkc,z₀,hz₀⟩ := compact_patch Y hc hp
  obtain ⟨L,hl,hm⟩ := minimal_patch (interior (Prod.fst '' K)) K hkc interior_subset
  obtain ⟨y,hy,_⟩ := hm.1.2 hz₀
  obtain ⟨f,ha,hz,hn⟩ := hf y (hk (hl hy))
  obtain ⟨p,hp',F,hF,hZ,hN⟩ := regular_point hy f ha
    (hz.mono fun _ h hy' => h (hk (hl hy'))) hn
  obtain ⟨g,hg⟩ := implicit_graph hF hN
  obtain ⟨z,h⟩ := patch_image isOpen_interior hm hp' (hg.and hZ)
  have hh : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w ∧ (w,g w) ∈ Y := by
    filter_upwards [h] with w hw
    obtain ⟨t,ht,⟨hg',he⟩,hh'⟩ := hw
    have he' : g w = t := he ((hh' ht).trans (hZ.self_of_nhds hp').symm)
    exact ⟨hg',he'.symm ▸ hk (hl ht)⟩
  exact ⟨z,g,hh.self_of_nhds.1,hh.mono fun _ h => h.2⟩

end ProjectiveGraph

/-!
# When the section has zeros, it vanishes along a surface

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveShear and ProjectiveGraph with their dependencies.

Choose a point off the zero set and project away from it. In an affine
chart the image covers the whole plane by the projective line test.
No fiber can lie in the zero set, by compactness in the chart.
The identity theorem applied to local holomorphic equations excludes a
vertical germ of zeros. The graph theorem now gives an actual analytic
surface of zeros in some projective coordinates. In particular a section
without any such surface gives a deformation to the product.
-/

namespace ProjectiveSurface
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveGraph ProjectiveShear Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

def LocalEquations (Y : Set Total) :=
  ∀ y ∈ Y, ∃ f : Total → Space 2, AnalyticAt ℂ f y ∧ ∀ᶠ u in 𝓝 y, u ∈ Y ↔ f u = 0

theorem no_vertical_interior {Y : Set Total} (hc : IsClosed Y) (ha : LocalEquations Y)
    (w : Base) (hn : ∃ t : ℂ, (w,t) ∉ Y) (a : ℂ) : ¬ ∀ᶠ t in 𝓝 a, (w,t) ∈ Y := by
  let S := {z : ℂ | ∀ᶠ t in 𝓝 z, (w,t) ∈ Y}
  have ho : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hl : Continuous (fun t : ℂ => (w,t)) := continuous_const.prodMk continuous_id
  have hsub : S ⊆ (fun t : ℂ => (w,t)) ⁻¹' Y :=
    fun z h => (show ∀ᶠ t in 𝓝 z, (w,t) ∈ Y from h).self_of_nhds
  have hcl : IsClosed S := by
    rw [isClosed_iff_frequently]
    intro z hz
    have hy : (w,z) ∈ Y := isClosed_iff_frequently.mp (hc.preimage hl) z
      (hz.mono (fun _ h => hsub h))
    obtain ⟨f,hf,he⟩ := ha _ hy
    have he' := (hl.continuousAt (x := z)).eventually he
    have hh : AnalyticAt ℂ (fun t => f (w,t)) z :=
      hf.comp (f := fun t => (w,t)) (analyticAt_const.prod analyticAt_id)
    rcases hh.eventually_eq_zero_or_eventually_ne_zero with h | h
    · show ∀ᶠ t in 𝓝 z, (w,t) ∈ Y
      filter_upwards [he',h] with t ht ht' using ht.mpr ht'
    by_contra hnz
    apply hz
    filter_upwards [he',eventually_nhdsWithin_iff.mp h] with t ht ht'
    intro hts
    by_cases htz : t = z
    · exact hnz (htz ▸ hts)
    exact ht' htz (ht.mp (hsub hts))
  intro h
  have he := IsClopen.eq_univ (s := S) ⟨hcl,ho⟩ ⟨a,h⟩
  obtain ⟨z,hz⟩ := hn
  exact hz (hsub (show z ∈ S by rw [he];trivial))

theorem surface {Y : Set Total} (hc : IsClosed Y) (ha : LocalEquations Y)
    (hp : ∀ w : Base, ∃ t : ℂ, (w,t) ∈ Y) (hn : ∀ w : Base, ∃ t : ℂ, (w,t) ∉ Y) :
    ∃ (z : Base) (g : Base → ℂ), AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, (w,g w) ∈ Y := by
  apply ProjectiveGraph.graph Y hc hp
  intro y hy
  obtain ⟨f,hf,he⟩ := ha y hy
  have h : ∃ i : Fin 2, ¬ ∀ᶠ t in 𝓝 y.2, f (y.1,t) i = 0 := by
    by_contra hh
    push Not at hh
    have hl : Continuous (fun t : ℂ => (y.1,t)) := continuous_const.prodMk continuous_id
    apply no_vertical_interior hc ha _ (hn y.1) y.2
    filter_upwards [hl.continuousAt.eventually he,eventually_all.mpr hh] with t ht ht'
    exact ht.mpr (funext ht')
  obtain ⟨i,hi⟩ := h
  refine ⟨fun u => f u i,(coordinate i _).comp hf,?_,hi⟩
  filter_upwards [he] with u hu hu' using congrFun (hu.mp hu') i

noncomputable def pack (y : Total) : Space 3 := ![y.1 0,y.1 1,y.2]

theorem pack_analytic (y : Total) : AnalyticAt ℂ pack y := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i
  · exact (coordinate 0 y.1).comp analyticAt_fst
  · exact (coordinate 1 y.1).comp analyticAt_fst
  · exact analyticAt_snd

theorem pack_continuous : Continuous pack :=
  continuous_iff_continuousAt.mpr fun y => (pack_analytic y).continuousAt

theorem vertex (hu : Projective u) :
    ∃ p, ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → x = p := by
  let a : Space 4 := ![0,0,0,1]
  have hn : a ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 3)
  obtain ⟨p,c,hc,hp⟩ := represent hu a hn
  refine ⟨p,?_⟩
  intro x h₀ h₁ h₂
  have he : u x = u x 3 • a := by
    ext i
    fin_cases i <;> simp [a,h₀,h₁,h₂]
  have h₃ : u x 3 ≠ 0 := by
    intro h
    apply hu.1 x
    exact he.trans (by rw [h,zero_smul])
  apply uniqueness hu _ _ (mul_ne_zero h₃ (inv_ne_zero hc))
  rw [hp,mul_smul,inv_smul_smul₀ hc]
  exact he

theorem covers [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ x, s x = 0)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0)
    {e : OpenPartialHomeomorph B (Space 3)} (he : e.source = {x | u x 2 ≠ 0})
    (heq : ∀ x ∈ e.source, e x = ratios (u x) 2) (w : Base) :
    ∃ t, s (e.symm (pack (w,t))) = 0 := by
  obtain ⟨x,h₀,h₁,hx⟩ := incidence hu hcU hU hs hz w
  have h₂ : u x 2 ≠ 0 := fun h => hn x (h₀.trans (by rw [h,mul_zero]))
    (h₁.trans (by rw [h,mul_zero])) h hx
  have hh : x ∈ e.source := by rwa [he]
  have hv : pack (w,e x 2) = e x := by
    ext i
    fin_cases i
    · rw [heq _ hh]
      exact ((div_eq_iff h₂).mpr h₀).symm
    · rw [heq _ hh]
      exact ((div_eq_iff h₂).mpr h₁).symm
    · rfl
  exact ⟨e x 2,by rw [hv,e.left_inv hh,hx]⟩

theorem proper_fiber [CompactSpace B] (hu : Projective u)
    {s : B → Space 2} (hs : Continuous s)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0)
    {e : OpenPartialHomeomorph B (Space 3)} (he : e.source = {x | u x 2 ≠ 0})
    (ht : e.target = univ)
    (heq : ∀ x ∈ e.source, e x = ratios (u x) 2) (w : Base) :
    ∃ t, s (e.symm (pack (w,t))) ≠ 0 := by
  let K := {x | u x 0 = w 0 * u x 2} ∩ {x | u x 1 = w 1 * u x 2} ∩ {x | s x = 0}
  have hc : IsClosed K := ((closed_eq hu _ _ _).inter (closed_eq hu _ _ _)).inter
    (isClosed_eq hs continuous_const)
  have hsub : K ⊆ e.source := by
    rintro x ⟨⟨h₀,h₁⟩,hx⟩
    rw [he]
    intro h
    apply hn x _ _ h hx
    · exact (show u x 0 = _ from h₀).trans (by rw [show u x 2 = 0 from h,mul_zero])
    · exact (show u x 1 = _ from h₁).trans (by rw [show u x 2 = 0 from h,mul_zero])
  have him := hc.isCompact.image_of_continuousOn
    ((continuous_apply (2 : Fin 3)).comp_continuousOn (e.continuousOn.mono hsub))
  obtain ⟨t,ht'⟩ := Filter.nonempty_of_mem him.compl_mem_cocompact
  refine ⟨t,?_⟩
  intro hz
  have hv : pack (w,t) ∈ e.target := by rw [ht];trivial
  have hx := e.map_target hv
  have hx' : u (e.symm (pack (w,t))) 2 ≠ 0 := by rwa [he] at hx
  have h := (heq _ hx).symm.trans (e.right_inv hv)
  apply ht'
  refine ⟨e.symm (pack (w,t)),⟨⟨(div_eq_iff hx').mp (congrFun h 0),
    (div_eq_iff hx').mp (congrFun h 1)⟩,hz⟩,?_⟩
  exact congrFun (e.right_inv hv) 2

theorem equations (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s)
    {e : OpenPartialHomeomorph B (Space 3)} (he : e.source = {x | u x 2 ≠ 0})
    (ht : e.target = univ)
    (heq : ∀ x ∈ e.source, e x = ratios (u x) 2) :
    LocalEquations {y | s (e.symm (pack y)) = 0} := by
  let l := e.symm ∘ pack
  have hl : Continuous l := (continuousOn_univ.mp (ht ▸ e.symm.continuousOn)).comp pack_continuous
  intro y hy
  let i := l y
  obtain ⟨G,W,hw,_,hn,ha⟩ := hs.2 i hy
  refine ⟨fun z => (G (l z)).mulVec (s (l z)),?_,?_⟩
  · have he' : pack y ∈ e.target := ht.symm ▸ mem_univ _
    obtain ⟨j,hj⟩ := hU i
    have h := analytic_change (v := u) (i := 2) (e := e)
      (fun x hx => ⟨by rwa [he] at hx,heq x hx⟩) hj _ (e.map_target he') (hcU i)
    rw [e.right_inv he'] at h
    have h' : AnalyticAt ℂ (fun z => U i (l z)) y := h.comp (pack_analytic y)
    apply (ha.comp (f := fun z => U i (l z)) (x := y) h').congr
    filter_upwards [hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds (hcU i))]
      with z hz
    simp only [Function.comp_apply,(U i).left_inv (show l z ∈ (U i).source from hz)]
  filter_upwards [hl.continuousAt.preimage_mem_nhds hw] with z hz
  have hg := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hn _ hz)))
  change s (l z) = 0 ↔ (G (l z)).mulVec (s (l z)) = 0
  rw [← hg.eq_iff,Matrix.mulVec_zero]

theorem centered [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ x, s x = 0)
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → u x 2 = 0 → s x ≠ 0)
    {e : OpenPartialHomeomorph B (Space 3)} (he : e.source = {x | u x 2 ≠ 0})
    (ht : e.target = univ)
    (heq : ∀ x ∈ e.source, e x = ratios (u x) 2) :
    ∃ (z : Base) (g : Base → ℂ), AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, s (e.symm (pack (w,g w))) = 0 := by
  have hl : Continuous (e.symm ∘ pack) :=
    (continuousOn_univ.mp (ht ▸ e.symm.continuousOn)).comp pack_continuous
  exact surface (isClosed_eq (hs.1.comp hl) continuous_const) (equations hcU hU hs he ht heq)
    (covers hu hcU hU hs hz hn he heq) (proper_fiber hu hs.1 hn he ht heq)

/-- In some projective coordinates a germ of an analytic graph lies in the zero set. -/
def HasPatch (u : B → Space 4) (s : B → Space 2) : Prop :=
  ∃ (M : Space 4 ≃L[ℂ] Space 4) (z : Base) (g : Base → ℂ), AnalyticAt ℂ g z ∧
    ∀ᶠ w in 𝓝 z, ∃ (x : B) (c : ℂ), s x = 0 ∧ c ≠ 0 ∧
      u x = c • M ![w 0,w 1,1,g w]

theorem zeros [T2Space B] [CompactSpace B] (hu : Projective u)
    (hcU : ∀ i, i ∈ (U i).source)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    {s : B → Space 2} (hs : LocalSection U s) (hz : ∃ x, s x = 0) :
    HasPatch u s := by
  by_cases h : ∃ y, s y ≠ 0
  · obtain ⟨y,hy⟩ := h
    obtain ⟨p,hp⟩ := vertex hu
    obtain ⟨M,φ,he,hsur,hc,hφ⟩ := move_point hu p y
    have h' := pullback hcU hU hs M φ hc hφ
    have hn (x : B) (h₀ : u x 0 = 0) (h₁ : u x 1 = 0) (h₂ : u x 2 = 0) :
        (s ∘ φ) x ≠ 0 := by rw [hp x h₀ h₁ h₂,Function.comp_apply,he];exact hy
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,rfl⟩ := hsur a
    obtain ⟨e,h₁,h₂,h₃⟩ := hu.2 2
    obtain ⟨z,g,hg,hw⟩ := centered hu hcU hU h' ⟨b,ha⟩ hn h₁ h₂ h₃
    refine ⟨M,z,g,hg,?_⟩
    filter_upwards [hw] with w hw'
    let v := (![w 0,w 1,1,g w] : Space 4)
    have hv : v ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 2)
    obtain ⟨x,c,hc',hx⟩ := represent hu v hv
    have hx' : x ∈ e.source := by
      rw [h₁]
      change u x 2 ≠ 0
      rw [hx,Pi.smul_apply,smul_eq_mul]
      exact mul_ne_zero hc' one_ne_zero
    have hh : e x = pack (w,g w) := by
      rw [h₃ _ hx',hx,scale_ratios _ _ hc']
      ext i
      fin_cases i <;> change _ / (1 : ℂ) = _ <;> rw [div_one] <;> rfl
    obtain ⟨t,ht,he'⟩ := hφ x
    refine ⟨φ x,t*c,?_,mul_ne_zero ht hc',?_⟩
    · rw [← hh,e.left_inv hx'] at hw'
      exact hw'
    · rw [he',hx,map_smul,mul_smul]
  push Not at h
  refine ⟨ContinuousLinearEquiv.refl ℂ _,0,fun _ => 0,analyticAt_const,Eventually.of_forall ?_⟩
  intro w
  let v := (![w 0,w 1,1,0] : Space 4)
  have hv : v ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 2)
  obtain ⟨x,c,hc,hx⟩ := represent hu v hv
  exact ⟨x,c,h x,hc,hx⟩

theorem by_no_patch [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hn : ¬ HasPatch u s) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  apply by_line hu hv ht hA s hs hd
  exact fun x _ _ hx => hn (zeros hu (fun i => (ht.1 i).1) hA.2.1
    (local_of_bundle ht hs hd) ⟨x,hx⟩)

end ProjectiveSurface

/-!
# A common zero on every plane in a potential counterexample

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Uses WikiProjectiveCircle and WikiProjectiveSurface with all original credits.

If the desired deformation fails, any two global holomorphic sections
are everywhere dependent by the determinant argument. Wherever some
section is nonzero, every section is a holomorphic scalar multiple of it
in a neighborhood. Thus the nonprincipal zeros of any section are common
zeros of all sections. The common zero set meets every plane and has
Hausdorff dimension at least two in some chart. This persists for every
projective bundle in the deformation class with the specified charts.

Consequently, to prove deformation equivalence it suffices to cover one
plane by nonvanishing loci of global sections, which may vary with the point.
The unrestricted existence of such a representative remains open.
-/

namespace ProjectiveCommon
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDirection ProjectivePlane ProjectiveLine ProjectiveShear ProjectivePair ProjectiveBaseLocus ProjectiveResidual Filter Topology
open scoped ComplexConjugate
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

def Holomorphic (U : B → OpenPartialHomeomorph B (Space 3)) (T : B → B → Frame)
    (s : B → Space 2) : Prop :=
  Continuous s ∧ ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
    (fun z => let y := (U i).symm z
      (T i y).mulVec (s y)) (U i x)

def Locus (U : B → OpenPartialHomeomorph B (Space 3)) (T : B → B → Frame) : Set B :=
  {x | ∀ s, Holomorphic U T s → s x = 0}

def Solved (u : B → Space 4) (v : F → Space 2) (U : B → OpenPartialHomeomorph B (Space 3))
    (A : Atlas (B × F)) : Prop :=
  ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧ Relation.EqvGen Direct A A₀

noncomputable def columns (s t : Space 2) : Frame := !![s 0,t 0;s 1,t 1]

theorem collinear (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A) (h : ¬ Solved u v U A)
    {s t : B → Space 2} (hs : Holomorphic U T s) (ht' : Holomorphic U T t)
    (x : B) : (columns (s x) (t x)).det = 0 := by
  let M := fun y => columns (s y) (t y)
  have hc : Continuous M := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact (continuous_apply (0 : Fin 2)).comp (f := s) hs.1
    · exact (continuous_apply (0 : Fin 2)).comp (f := t) ht'.1
    · exact (continuous_apply (1 : Fin 2)).comp (f := s) hs.1
    · exact (continuous_apply (1 : Fin 2)).comp (f := t) ht'.1
  have hd (i y : B) (hy : y ∈ (U i).source) (a b : Fin 2) :
      DifferentiableAt ℂ (fun z =>
        let w := (U i).symm z
        (T i w * M w) a b) (U i y) := by
    have h₁ := ((coordinate a _).comp (hs.2 i y hy)).differentiableAt
    have h₂ := ((coordinate a _).comp (ht'.2 i y hy)).differentiableAt
    fin_cases b
    · fin_cases a <;> simpa [M,columns,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Function.comp_def] using h₁
    · fin_cases a <;> simpa [M,columns,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Function.comp_def] using h₂
  by_contra hn
  obtain ⟨A₀,h₀,h₁⟩ := ProjectiveZeros.by_point hu hv ht hA M hc x hn hd
  exact h ⟨A₀,h₀,.rel _ _ h₁⟩

theorem multiple {s t : Space 2} (hs : (columns s t).det = 0) (ht : t ≠ 0) :
    ∃ c : ℂ, s = c • t := by
  have he : s 0 * t 1 = t 0 * s 1 := by
    simpa [columns,Matrix.det_fin_two,sub_eq_zero] using hs
  by_cases hn : t 0 = 0
  · have hn' : t 1 ≠ 0 := by
      intro h
      apply ht
      ext i
      fin_cases i <;> assumption
    refine ⟨s 1 / t 1,?_⟩
    ext i
    fin_cases i
    · change s 0 = s 1 / t 1 * t 0
      rw [hn,mul_zero]
      rw [hn,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_right hn'
    · exact (div_mul_cancel₀ _ hn').symm
  refine ⟨s 0 / t 0,?_⟩
  ext i
  fin_cases i
  · exact (div_mul_cancel₀ _ hn).symm
  · change s 1 = s 0 / t 0 * t 1
    field_simp
    linear_combination -he

theorem divides (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A) (h : ¬ Solved u v U A)
    {s t : B → Space 2} (hs : Holomorphic U T s) (ht' : Holomorphic U T t)
    (x : B) (hx : t x ≠ 0) : Regular U s x := by
  have hm (y) : ∃ c : ℂ, t y ≠ 0 → s y = c • t y := by
    by_cases hy : t y = 0
    · exact ⟨0,fun e => (e hy).elim⟩
    obtain ⟨c,hc⟩ := multiple (collinear hu hv ht hA h hs ht' y) hy
    exact ⟨c,fun _ => hc⟩
  choose f hf using hm
  refine ⟨t,f,hx,?_⟩
  filter_upwards [ht'.1.continuousAt.eventually_ne hx] with y hy
  refine ⟨ht'.1.continuousAt,(ht'.1.continuousAt.eventually_ne hy).mono
    (fun z hz => hf z hz),?_⟩
  have hi := (ht.1 y).1
  have hg : ∃ a, (T y y).mulVec (t y) a ≠ 0 := by
    by_contra! hh
    apply hy
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr ((ht.1 y).2.2 y hi)))
    rw [Matrix.mulVec_zero]
    exact funext hh
  obtain ⟨a,ha⟩ := hg
  let g := fun (b : B → Space 2) (z : Space 3) =>
    let p := (U y).symm z
    (T y p).mulVec (b p) a
  have hg₁ : AnalyticAt ℂ (g s) (U y y) := (coordinate a _).comp (hs.2 y y hi)
  have hg₂ : AnalyticAt ℂ (g t) (U y y) := (coordinate a _).comp (ht'.2 y y hi)
  have hn : g t (U y y) ≠ 0 := by unfold g;rwa [(U y).left_inv hi]
  have hl : Tendsto (U y).symm (𝓝 (U y y)) (𝓝 y) := by
    simpa only [(U y).left_inv hi] using ((U y).continuousAt_symm ((U y).map_source hi)).tendsto
  apply (hg₁.div hg₂ hn).congr
  filter_upwards [hg₂.continuousAt.eventually_ne hn,hl.eventually
    (ht'.1.continuousAt.eventually_ne hy)] with z hz hz'
  apply (div_eq_iff hz).mpr
  unfold g
  dsimp only
  rw [hf _ hz',Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

theorem common [CompactSpace B] [T2Space B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A) (h : ¬ Solved u v U A)
    (M : Space 4 ≃L[ℂ] Space 4) : ∃ x ∈ Locus U T, M (u x) 0 = 0 := by
  by_cases hn : ∃ s, Holomorphic U T s ∧ ∃ y, s y ≠ 0
  · obtain ⟨s,hs,hn'⟩ := hn
    have hz : ∃ a, s a = 0 := by
      by_contra! hz'
      exact h (by_line hu hv ht hA s hs.1 hs.2 (fun x _ _ => hz' x))
    obtain ⟨x,hx,_,he⟩ := every_plane hu (fun i => (ht.1 i).1) hA.2.1
      (local_of_bundle ht hs.1 hs.2) hn' hz M
    exact ⟨x,fun t ht' => by_contra fun hy => he (divides hu hv ht hA h hs ht' x hy),hx⟩
  obtain ⟨x,c,_,he⟩ := represent hu (M.symm ![0,1,0,0])
    (M.symm.map_ne_zero_iff.mpr (fun h => one_ne_zero (congrFun h 1 : (1 : ℂ) = 0)))
  refine ⟨x,fun t ht' => by_contra fun hy => hn ⟨t,ht',x,hy⟩,?_⟩
  rw [he,map_smul,M.apply_symm_apply,Pi.smul_apply]
  exact smul_zero _

theorem closed : IsClosed (Locus U T) := by
  rw [isClosed_iff_frequently]
  intro x hx s hs
  exact isClosed_iff_frequently.mp (isClosed_eq hs.1 continuous_const) x
    (hx.mono fun y hy => hy s hs)

theorem by_cover [CompactSpace B] [T2Space B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A) (M : Space 4 ≃L[ℂ] Space 4)
    (h : ∀ x, M (u x) 0 = 0 → ∃ s, Holomorphic U T s ∧ s x ≠ 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  by_contra hn
  obtain ⟨x,hx,he⟩ := common hu hv ht hA hn M
  obtain ⟨s,hs,hn'⟩ := h x he
  exact hn' (hx s hs)

open Metric in
theorem obstruction [CompactSpace B] [T2Space B] (hu : Projective u) (hv : Projective v)
    (h : ¬ Solved u v U A)
    (ht : BundleFrames U S) (hA : Projectivizes u v S U A')
    (hd : Relation.EqvGen Direct A A') :
    IsCompact (Locus U S) ∧
    (∀ M : Space 4 ≃L[ℂ] Space 4, ∃ x ∈ Locus U S, M (u x) 0 = 0) ∧
    (∃ i, 2 ≤ dimH (patch u (Locus U S) i)) ∧
    (∀ s, Holomorphic U S s → ProjectiveSurface.HasPatch u s ∧
      ∀ M : Space 4 ≃L[ℂ] Space 4, ∃ x, M (u x) 0 = 0 ∧ M (u x) 1 = 0 ∧ s x = 0) := by
  have hn : ¬ Solved u v U A' := by
    rintro ⟨A₀,h₀,he⟩
    exact h ⟨A₀,h₀,.trans _ _ _ hd he⟩
  have hh := common hu hv ht hA hn
  refine ⟨closed.isCompact,hh,size hu _ hh,?_⟩
  intro s hs
  obtain ⟨x,hx,_⟩ := hh (ContinuousLinearEquiv.refl ℂ _)
  have hl := local_of_bundle ht hs.1 hs.2
  have hc := fun i => (ht.1 i).1
  exact ⟨ProjectiveSurface.zeros hu hc hA.2.1 hl ⟨x,hx s hs⟩,
    ProjectiveShear.meets hu hc hA.2.1 hl ⟨x,hx s hs⟩⟩

open Metric in
theorem by_small_locus [CompactSpace B] [T2Space B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U S) (hA : Projectivizes u v S U A')
    (hd : Relation.EqvGen Direct A A') (hb : ∀ i, dimH (patch u (Locus U S) i) < 2) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  by_contra hn
  obtain ⟨i,hi⟩ := (obstruction hu hv hn ht hA hd).2.2.1
  exact (hb i).not_ge hi

end ProjectiveCommon
