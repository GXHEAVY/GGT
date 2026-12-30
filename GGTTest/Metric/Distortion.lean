/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.Examples.SqrtDistortion

/-!
# Testing the distinction between two points and one origin

**Source.** Druţu and Kapovich,
[Definition 8.94 and Example 8.95](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305).
-/

open Metric
open scoped NNReal ENNReal

example : distortionAt NNReal.sqrt 0 1 = 1 ∧ distortion NNReal.sqrt 1 = ∞ := by
  constructor
  · simpa using distortionAt_sqrt_zero 1
  · simpa using distortion_sqrt (r := 1) zero_lt_one

example : distortion NNReal.sqrt 0 = 0 := distortion_sqrt_zero

example : ¬ QuasiIsometricEmbedding NNReal.sqrt := by
  intro h
  obtain ⟨_, _, _, _, _, hle⟩ := quasiIsometricEmbedding_iff_distortion.mp h
  exact (lt_of_le_of_lt (hle _ (show 0 ≤ ((1 : ℝ≥0) : ℝ) by simp))
    ENNReal.ofReal_lt_top).ne (distortion_sqrt zero_lt_one)

example {X : Type*} [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    distortion (@id X) r ≤ ENNReal.ofReal r :=
  (distortion_le_iff hr).mpr fun _ _ h ↦ h

example {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (h : QuasiIsometricEmbedding f) (r : ℝ) (hr : 0 ≤ r) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, dist (f x) (f y) ≤ r → dist x y ≤ R := by
  obtain ⟨_, _, _, _, _, hle⟩ := quasiIsometricEmbedding_iff_distortion.mp h
  exact distortion_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle r hr))
