/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, GXHI PTY LTD
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic.Linarith

/-!
# A Lipschitz bound for inverse charts

**Source.** Adapted from Sébastien Gouëzel,
[Mathlib, Riemannian.Basic, lines 324–392](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L324-L392).
For [Löh, Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143)
we need the bound between arbitrary points in a single neighbourhood.

Modifications to the chart estimates. Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
-/

public section

open Set Bundle MeasureTheory Manifold Filter Metric
open scoped NNReal ENNReal Topology ContDiff

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
theorem inverseChart_lipschitz (x : M) :
    ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ LipschitzOnWith C (extChartAt I x).symm
      (ball (extChartAt I x x) r ∩ range I) := by
  obtain ⟨C, _, hC⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r, hr₀, hr⟩ : ∃ r > 0,
      ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < C} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hC)
  refine ⟨r, C, hr₀, ?_⟩
  intro a ha b hb
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  set γ := (extChartAt I x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ((extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < C}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact (((convex_ball _ _).inter I.convex_range).segment_subset ha hb).trans hr
  simp only [preimage_inter, subset_inter_iff] at hη
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  rw [IsRiemannianManifold.out (I := I)]
  refine (riemannianEDist_le_pathELength (γ := γ) ?_ ?_ ?_ zero_le_one).trans ?_
  · exact (contMDiffOn_extChartAt_symm x).comp η_smooth hη.1
  · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] (extChartAt I x).symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($this 1)
  rw [this]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl
