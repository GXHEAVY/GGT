/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, GXHI PTY LTD
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# A Lipschitz bound for forward charts

**Source.** Adapted from Sébastien Gouëzel,
[Mathlib, Riemannian.Basic, lines 412–524](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L412-L524).
For [Löh, Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143),
we bound chart distances using curves shorter than twice the distance.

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
theorem forwardChart_lipschitz (x : M) :
    ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ LipschitzOnWith K (extChartAt I x) (ball x r) := by
  obtain ⟨C, _, hC⟩ := eventually_eNorm_mfderiv_extChartAt_lt I x
  obtain ⟨r, hr₀, hr⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (chart_source_mem_nhds H x) hC)
  refine ⟨r / 5, C * 2, by positivity, ?_⟩
  intro a ha b hb
  by_cases hab : a = b
  · simp [hab]
  have hd : 0 < dist a b := dist_pos.mpr hab
  have he : riemannianEDist I a b < ENNReal.ofReal (2 * dist a b) := by
    rw [← IsRiemannianManifold.out, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le]
    linarith
  obtain ⟨γ, hγa, hγb, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt he
  have hball : MapsTo γ (Icc 0 1) (ball x r) := by
    intro t ht
    have ht' := hγ.mono (Icc_subset_Icc le_rfl ht.2)
    have hlt := (riemannianEDist_le_pathELength ht' hγa rfl ht.1).trans_lt
      ((pathELength_mono le_rfl ht.2).trans_lt hl)
    rw [← IsRiemannianManifold.out, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      dist_nonneg] at hlt
    rw [mem_ball] at ha hb ⊢
    linarith only [ha, hb, hlt, dist_triangle a x b, dist_comm x b, dist_triangle x a (γ t),
      dist_comm a x, dist_comm x (γ t)]
  let η := extChartAt I x ∘ γ
  have hη : CMDiff[Icc 0 1] 1 η :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H x).source)
      hγ (fun _ ht ↦ (hr (hball ht)).1)
  have hbound : ‖η 1 - η 0‖ₑ ≤ C * pathELength I γ 0 1 := by
    calc
        ‖η 1 - η 0‖ₑ
        _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin η (Icc 0 1) t‖ₑ := by
          apply eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
          rwa [← contMDiffOn_iff_contDiffOn]
        _ = ∫⁻ t in Icc 0 1, ‖mfderiv[Icc 0 1] η t 1‖ₑ := by
          simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
          rfl
        _ ≤ ∫⁻ t in Icc 0 1, C * ‖mfderiv[Icc 0 1] γ t 1‖ₑ := by
          apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
          have hm : mfderiv[Icc 0 1] η t =
              (mfderiv% (extChartAt I x) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
            apply mfderiv_comp_mfderivWithin
            · exact mdifferentiableAt_extChartAt (hr (hball ht)).1
            · exact hγ.mdifferentiableOn one_ne_zero _ ht
            · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
              exact uniqueDiffOn_Icc zero_lt_one _ ht
          have hmt : mfderiv[Icc 0 1] η t 1 =
              (mfderiv% (extChartAt I x) (γ t)) (mfderiv[Icc 0 1] γ t 1) := congr($hm 1)
          rw [hmt]
          exact (ContinuousLinearMap.le_opENorm _ _).trans
            (mul_le_mul_left ((hr (hball ht)).2.le) _)
        _ = C * pathELength I γ 0 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            pathELength_eq_lintegral_mfderivWithin_Icc]
  rw [← eDist_eq_eNorm_sub, edist_comm] at hbound
  simp only [η, Function.comp_apply, hγa, hγb] at hbound
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc, edist_dist a b]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hl
  exact hbound.trans (by gcongr)
