/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Metric.Distortion
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distortion of the square root on the nonnegative ray

**Source.** Druţu and Kapovich,
[Definition 8.94 and Example 8.95, p. 285](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305).
We test the two-point formula on the usual domain of the real square root.
Fixing zero gives a quadratic answer, while the two-point supremum is
infinite at each positive radius.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Metric

private theorem ray_dist_zero (x : ℝ≥0) : dist (0 : ℝ≥0) x = (x : ℝ) := by
  simp [NNReal.dist_eq]

/-- The square root is coarse Lipschitz on the ray. -/
theorem sqrt_coarse (x y : ℝ≥0) :
    dist (NNReal.sqrt x) (NNReal.sqrt y) ≤ dist x y + 1 := by
  rw [NNReal.dist_eq, NNReal.dist_eq, Real.coe_sqrt, Real.coe_sqrt]
  have hx := Real.sq_sqrt x.coe_nonneg
  have hy := Real.sq_sqrt y.coe_nonneg
  have hab : (√(x : ℝ) - √(y : ℝ)) ^ 2 ≤ |(x : ℝ) - y| := by
    rcases le_total (x : ℝ) (y : ℝ) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (√(x : ℝ) - √(y : ℝ) - 1),
    sq_nonneg (√(x : ℝ) - √(y : ℝ) + 1), abs_nonneg ((x : ℝ) - y)]

theorem distortionAt_sqrt_zero (r : ℝ≥0) :
    distortionAt NNReal.sqrt 0 r = ENNReal.ofReal ((r : ℝ) ^ 2) := by
  apply le_antisymm
  · apply (distortionAt_le_iff (sq_nonneg _)).mpr
    intro y hy
    rw [NNReal.sqrt_zero, ray_dist_zero, Real.coe_sqrt] at hy
    rw [ray_dist_zero]
    exact (Real.sqrt_le_left r.coe_nonneg).mp hy
  · have h : dist (NNReal.sqrt 0) (NNReal.sqrt (r ^ 2)) ≤ (r : ℝ) := by
      rw [NNReal.sqrt_zero, NNReal.sqrt_sq, ray_dist_zero]
    simpa only [edist_dist, ray_dist_zero, NNReal.coe_pow] using edist_le_distortionAt h

theorem distortion_sqrt_zero : distortion NNReal.sqrt 0 = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← ENNReal.ofReal_zero, distortion_le_iff le_rfl]
  intro x y h
  have he := dist_eq_zero.mp (le_antisymm h dist_nonneg)
  rw [NNReal.sqrt.injective he, dist_self]

/-- For each positive output radius there are arbitrarily distant input pairs. -/
theorem distortion_sqrt {r : ℝ≥0} (hr : 0 < r) : distortion NNReal.sqrt r = ∞ := by
  by_contra hn
  obtain ⟨R, hR, h⟩ := distortion_ne_top_iff.mp hn
  have hr' : 0 < (r : ℝ) := hr
  let u : ℝ≥0 := ⟨R / r, by positivity⟩
  have hu : (u : ℝ) * r = R := div_mul_cancel₀ R hr'.ne'
  have he : dist (NNReal.sqrt ((u + r) ^ 2)) (NNReal.sqrt (u ^ 2)) ≤ (r : ℝ) := by
    rw [NNReal.sqrt_sq, NNReal.sqrt_sq, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left,
      abs_of_pos hr']
  have hk := h _ _ he
  rw [NNReal.dist_eq, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_add] at hk
  nlinarith [(abs_le.mp hk).2, sq_pos_of_pos hr']

end Metric
