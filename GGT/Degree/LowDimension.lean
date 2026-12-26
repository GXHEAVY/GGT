/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.Point
public import GGT.Manifold.LowDimension

/-!
# The low-dimensional exceptions to the degree obstruction

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145)
omits a dimension restriction. If the hyperbolic models include the line
or point, the identity has degree one and the cover has polynomial growth.
-/

public section

namespace AlexanderSpanier.Orientation

open Metric

theorem low_dimension {M : Type*} [MetricSpace M] [CompactSpace M] {n : ℕ}
    (A : Orientation M n) (C : RiemannianCover n M) (hn : n ≤ 1)
    (h : C.IsHyperbolic) (x : C.space) :
    (C.ballVolumes x).type = (GrowthFunction.monomial n).type ∧ A.degree A (.id M) = 1 :=
  ⟨C.flat_growth (C.flat_of_hyperbolic_low hn h) x, A.degree_id⟩

/-- A counterexample with all orientation and covering data specified. -/
theorem point_counterexample :
    ∃ (C : RiemannianCover.{0, 0} 0 (EuclideanSpace ℝ (Fin 0))) (x : C.space)
      (A : Orientation (EuclideanSpace ℝ (Fin 0)) 0), C.IsHyperbolic ∧
        (C.ballVolumes x).type.IsPolynomial ∧ A.degree A (.id _) ≠ 0 := by
  let A := point (EuclideanSpace ℝ (Fin 0))
  have h := RiemannianCover.point_hyperbolic
  have ht := A.low_dimension RiemannianCover.point (by decide) h (0 : EuclideanSpace ℝ (Fin 0))
  exact ⟨_, _, A, h, ⟨_, ht.1.le⟩, by rw [ht.2]; decide⟩

end AlexanderSpanier.Orientation
