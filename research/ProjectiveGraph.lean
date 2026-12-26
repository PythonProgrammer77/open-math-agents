import OMAStatements.S_mo_179573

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
