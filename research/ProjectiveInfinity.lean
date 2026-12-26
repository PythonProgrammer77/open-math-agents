import OMAStatements.S_mo_179573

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
