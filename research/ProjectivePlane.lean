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
