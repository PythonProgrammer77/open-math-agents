import OMAStatements.S_mse_3578846

/-!
Problem source: https://math.stackexchange.com/questions/3578846/is-there-a-well-defined-uniform-distribution-on-c0-1
The translation-invariance interpretation follows Nate Eldredge's discussion
on Math Stack Exchange. The affine example follows the formal problem statement.
Solver: @grp06
-/

open MeasureTheory Set

open OMA.S_mse_3578846

theorem OMA.solution : type_of% @OMA.S_mse_3578846.main := by
  constructor
  · rintro ⟨μ, hprob, hinv⟩
    let x : Interval := ⟨0, by simp⟩
    let e := ContinuousMap.evalCLM ℝ x (M := ℝ)
    have surj : Function.Surjective e := fun y => ⟨ContinuousMap.const Interval y, rfl⟩
    let ν := μ.map e
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
    have : ν.IsAddLeftInvariant := isAddLeftInvariant_map e.toLinearMap.toAddMonoidHom.toAddHom
      e.continuous.measurable surj
    have : Measure.Regular ν := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
    have h := measure_univ_of_isAddLeftInvariant ν
    simp at h
  · have : IsProbabilityMeasure uniform01 := ⟨by simp [uniform01, Real.volume_Icc]⟩
    apply Measure.isProbabilityMeasure_map
    apply Continuous.aemeasurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (ℝ × ℝ) × Interval => p.1.1 + p.1.2 * (p.2 : ℝ))
    fun_prop
