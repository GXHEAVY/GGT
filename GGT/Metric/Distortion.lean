/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Metric.QuasiIsometry

/-!
# Distortion of a map

**Source.** Druţu and Kapovich,
[Definition 8.94, p. 285](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305).
We allow any map of pseudometric spaces, separating the coarse Lipschitz
assumption from the reverse inequality. We also retain a fixed first input.
-/

@[expose] public section

open scoped ENNReal

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {f : X → Y} {x y : X} {r R : ℝ}

/-- The largest input separation in the sense of a supremum, fixing the first point. -/
noncomputable def distortionAt (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ y, ⨆ (_ : dist (f x) (f y) ≤ r), edist x y

/-- Supremum over all pairs. A negative radius gives the empty supremum, zero. -/
noncomputable def distortion (f : X → Y) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x, distortionAt f x r

theorem edist_le_distortionAt (h : dist (f x) (f y) ≤ r) :
    edist x y ≤ distortionAt f x r :=
  le_iSup₂_of_le y h le_rfl

theorem distortionAt_le_distortion (f : X → Y) (x : X) (r : ℝ) :
    distortionAt f x r ≤ distortion f r :=
  le_iSup (fun z ↦ distortionAt f z r) x

theorem edist_le_distortion (h : dist (f x) (f y) ≤ r) : edist x y ≤ distortion f r :=
  (edist_le_distortionAt h).trans (distortionAt_le_distortion f x r)

theorem distortion_mono (f : X → Y) : Monotone (distortion f) := by
  intro r s hrs
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun h ↦ edist_le_distortion (h.trans hrs)

theorem distortionAt_le_iff (hR : 0 ≤ R) :
    distortionAt f x r ≤ ENNReal.ofReal R ↔ ∀ y, dist (f x) (f y) ≤ r → dist x y ≤ R := by
  simp only [distortionAt, iSup_le_iff, edist_le_ofReal hR]

theorem distortion_le_iff (hR : 0 ≤ R) :
    distortion f r ≤ ENNReal.ofReal R ↔ ∀ x y, dist (f x) (f y) ≤ r → dist x y ≤ R := by
  simp only [distortion, iSup_le_iff, distortionAt_le_iff hR]

theorem distortion_ne_top_iff :
    distortion f r ≠ ∞ ↔ ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, dist (f x) (f y) ≤ r → dist x y ≤ R := by
  constructor
  · intro h
    exact ⟨_, ENNReal.toReal_nonneg, (distortion_le_iff ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal h).ge⟩
  · rintro ⟨R, hR, h⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((distortion_le_iff hR).mpr h)

/-- Once the forward inequality holds, the reverse one is an affine distortion bound.
Use the same constants for the two estimates. -/
theorem quasiIsometricEmbedding_iff_distortion :
    QuasiIsometricEmbedding f ↔ ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      (∀ x y, dist (f x) (f y) ≤ A * dist x y + B) ∧
      ∀ r : ℝ, 0 ≤ r → distortion f r ≤ ENNReal.ofReal (A * r + B) := by
  constructor
  · rintro ⟨A, B, ha, hb, h⟩
    refine ⟨A, B, ha, hb, fun x y ↦ (h x y).1, fun r hr ↦ ?_⟩
    have hA := zero_le_one.trans ha
    exact (distortion_le_iff (by positivity)).mpr fun x y hxy ↦
      (h x y).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hxy hA) _)
  · rintro ⟨A, B, ha, hb, h, k⟩
    refine ⟨A, B, ha, hb, fun x y ↦ ⟨h x y, ?_⟩⟩
    have hA := zero_le_one.trans ha
    exact (distortion_le_iff (by positivity)).mp (k _ dist_nonneg) x y le_rfl

end Metric
