/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.LengthMetric
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian distance is a length metric

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
uses the induced distances. We apply the path-length characterisation in
[Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean)
to every subinterval of a near-minimising curve.
-/

public section

open Manifold Set Bundle
open scoped ENNReal

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [IsRiemannianManifold J M]

include J in
theorem IsRiemannianManifold.hasLengthMetric : Metric.HasLengthMetric M := by
  intro x y ε hε
  have he : riemannianEDist J x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨γ, hx, hy, hc, hl⟩ := exists_lt_of_riemannianEDist_lt he
  have hf (s t : unitInterval) : pathELength J γ s t ≠ ∞ :=
    ((pathELength_mono s.property.1 t.property.2).trans_lt
      (hl.trans_le le_top)).ne
  let L (t : unitInterval) := (pathELength J γ 0 t).toReal
  refine ⟨fun t ↦ γ t, L, hc.continuousOn.domRestrict, hx, hy, ?_, fun s t hst ↦ ?_⟩
  · refine (sub_le_self _ ENNReal.toReal_nonneg).trans ?_
    simpa [L, ENNReal.toReal_ofReal (show 0 ≤ dist x y + ε by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hl.le
  have hsub := hc.mono (Icc_subset_Icc s.property.1 t.property.2)
  have hd : edist (γ s) (γ t) ≤ pathELength J γ s t := by
    rw [IsRiemannianManifold.out (I := J)]
    exact riemannianEDist_le_pathELength hsub rfl rfl hst
  have hadd := congrArg ENNReal.toReal (pathELength_add (I := J) (γ := γ) s.property.1
    (show s.val ≤ t.val from hst))
  rw [ENNReal.toReal_add (show pathELength J γ 0 s ≠ ∞ from hf 0 s) (hf s t)] at hadd
  have hb := ENNReal.toReal_mono (hf s t) hd
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hb
  unfold L
  exact le_sub_iff_add_le'.mpr ((add_le_add_right hb _).trans_eq hadd)
