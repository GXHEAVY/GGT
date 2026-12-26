/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.LowDimension
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith

/-!
# The circle with its quotient distance

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.11](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
and [Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145).
In dimension one the circle fits both model geometries. We construct its
metric covering and use the identity for any supplied orientation.
-/

@[expose] public section

noncomputable section

open Metric Bundle AlexanderSpanier

namespace CircleCover

abbrev Circle := AddCircle (1 : ℝ)

theorem local_distances : PreservesLocalDistances ((↑) : ℝ → Circle) := by
  intro x
  refine ⟨ball x (1 / 4), isOpen_ball, mem_ball_self (by norm_num), fun a ha b hb ↦ ?_⟩
  have ht : dist a b ≤ 1 / 2 := by
    linarith [mem_ball.mp ha, mem_ball.mp hb, dist_triangle_right a b x]
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
  apply (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
  simpa only [abs_one, Real.dist_eq] using ht

def cover : RiemannianCover.{0, 0} 1 Circle where
  space := EuclideanSpace ℝ (Fin 1)
  continuousBundle := by
    let g := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).toContinuousRiemannianMetric
    exact ⟨⟨g.inner, g.continuous, fun _ _ _ ↦ rfl⟩⟩
  proj := ((↑) : ℝ → Circle) ∘ euclideanLine.symm
  cover := by
    refine ⟨(AddCircle.isCoveringMap_coe (1 : ℝ)).comp_homeomorph
      euclideanLine.symm.toHomeomorph, ?_, inferInstance, ?_⟩
    · exact Function.Surjective.comp (show Function.Surjective ((↑) : ℝ → Circle) from
        QuotientAddGroup.mk_surjective) euclideanLine.symm.surjective
    · intro x
      obtain ⟨U, hu, hx, hh⟩ := local_distances (euclideanLine.symm x)
      refine ⟨euclideanLine.symm ⁻¹' U, hu.preimage euclideanLine.symm.continuous, hx,
        fun a ha b hb ↦ ?_⟩
      exact (hh _ ha _ hb).trans (euclideanLine.symm.dist_eq a b)

theorem hyperbolic : cover.IsHyperbolic := ⟨hyperbolicLine.symm⟩

theorem identity (A : Orientation Circle 1) (x : cover.space) :
    (cover.ballVolumes x).type = (GrowthFunction.monomial 1).type ∧ A.degree A (.id Circle) = 1 :=
  by simpa using A.low_dimension cover le_rfl hyperbolic x

end CircleCover
