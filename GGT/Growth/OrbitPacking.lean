/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.OrbitCover
public import GGT.Manifold.CoverAction
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Packing disjoint balls at orbit points

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143).
For an invariant measure positive on open sets, pack the translates of one
small ball and use the covering estimate for the other direction.
-/

public section

open Set Group Metric MeasureTheory GrowthFunction
open scoped NNReal ENNReal Pointwise

namespace IsQuotientCoveringMap

variable {E M G ι : Type*} [MetricSpace E] [TopologicalSpace M] [Group G] [MulAction G E]
  {p : E → M} (hp : IsQuotientCoveringMap p G) (x : E)

include hp

theorem disjoint_balls :
    ∃ δ : ℝ, 0 < δ ∧ Pairwise (fun g h : G ↦ Disjoint (g • ball x δ) (h • ball x δ)) := by
  obtain ⟨U, hu, hd⟩ := hp.disjoint x
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ, hδ, fun g h hne ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  change h • b = g • a at he
  have hi : (g⁻¹ * h) • b = a := by rw [mul_smul, he, inv_smul_smul]
  exact hne (inv_mul_eq_one.mp (hd _ ⟨a, ⟨b, hs hb, hi⟩, hs ha⟩))

variable [IsIsometricSMul G E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
  [SMulInvariantMeasure G E μ] (P : Generators G ι) [Finite ι]

theorem word_le_volume : step P.wordGrowth_mono ≤ volumeGrowth μ x := by
  obtain ⟨δ, hd, hdis⟩ := hp.disjoint_balls x
  obtain ⟨L, hl⟩ := orbit_upper P x
  have hf : μ (ball x δ) ≠ ∞ :=
    (measure_mono ball_subset_closedBall |>.trans_lt (isCompact_closedBall x δ).measure_lt_top).ne
  have hb : 0 < μ.real (ball x δ) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos μ (nonempty_ball.mpr hd)).ne' hf
  let A := max L 0
  have ha : 0 ≤ A := le_max_right _ _
  refine GrowthFunction.of_affine_bound A δ (μ.real (ball x δ))⁻¹ fun r s hs ↦ ?_
  rw [volumeGrowth_apply, ← card_wordFinset, le_inv_mul_iff₀ hb]
  let F := wordFinset P r
  have hsub : (⋃ g ∈ F, g • ball x δ) ⊆ closedBall x s := by
    intro z hz
    obtain ⟨g, hg, y, hy, rfl⟩ := mem_iUnion₂.mp hz
    have hlg := (hl g).trans (mul_le_mul (le_max_left L 0) ((mem_wordFinset P r g).mp hg)
      (Nat.cast_nonneg _) ha)
    rw [mem_closedBall, dist_comm]
    refine (dist_triangle _ (g • x) _).trans ?_
    rw [dist_smul, dist_comm x y]
    exact (add_le_add hlg (mem_ball.mp hy).le).trans hs
  refine le_trans ?_ (measureReal_mono hsub (isCompact_closedBall x s).measure_lt_top.ne)
  have hpair : Set.PairwiseDisjoint (↑F) (fun g ↦ g • ball x δ) :=
    fun _ _ _ _ h ↦ hdis h
  rw [measureReal_biUnion_finset hpair (fun g _ ↦ (isOpen_ball.smul g).measurableSet)
    (fun g _ ↦ by rwa [measure_smul])]
  simp only [measureReal_def, measure_smul, Finset.sum_const, nsmul_eq_mul, F, mul_comm, le_refl]

theorem volumeGrowth_type [CompactSpace M] (h : P.QuasiIsometryTo (fun g : G ↦ g • x)) :
    (volumeGrowth μ x).type = (step P.wordGrowth_mono).type := by
  have := hp.compact_orbits
  exact type_eq_iff.mpr ⟨volume_le_word P x μ h, hp.word_le_volume x μ P⟩

end IsQuotientCoveringMap
