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
