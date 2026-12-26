/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.Threshold
public import GGT.Degree.LowDimension
public import GGT.Examples.CircleCover

/-!
# Testing the dimension threshold for the degree obstruction

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145).
-/

open AlexanderSpanier Metric

variable {M N : Type*} [MetricSpace M] [MetricSpace N] [CompactSpace M] [CompactSpace N]
  [LocallyPathConnectedSpace M] [PathConnectedSpace M]

example {n : ℕ} (hn : 2 ≤ n) (A : Orientation M n) (B : Orientation N n)
    (U : RiemannianCover n M) (V : RiemannianCover n N) (hv : V.IsHyperbolic)
    (x : U.space)
    (hx : (U.ballVolumes x).type.IsPolynomial ∨ (U.ballVolumes x).type.IsIntermediate) :
    ¬ ∃ f : C(M, N), A.degree B f ≠ 0 := A.no_nonzero_degree B U V hn hv x hx

example (A : Orientation M 1) (U : RiemannianCover 1 M) (h : U.IsHyperbolic) (x : U.space) :
    (U.ballVolumes x).type.IsPolynomial ∧ ∃ f : C(M, M), A.degree A f ≠ 0 := by
  obtain ⟨ht, hd⟩ := A.low_dimension U le_rfl h x
  exact ⟨⟨_, ht.le⟩, .id M, by rw [hd]; decide⟩

example : ∃ (U : RiemannianCover.{0, 0} 0 (EuclideanSpace ℝ (Fin 0))) (x : U.space)
    (A : Orientation (EuclideanSpace ℝ (Fin 0)) 0), U.IsHyperbolic ∧
      (U.ballVolumes x).type.IsPolynomial ∧ A.degree A (.id _) ≠ 0 :=
  Orientation.point_counterexample

example (A : Orientation CircleCover.Circle 1) (x : CircleCover.cover.space) :
    CircleCover.cover.IsHyperbolic ∧ (CircleCover.cover.ballVolumes x).type.IsPolynomial ∧
      A.degree A (.id _) = 1 := by
  obtain ⟨ht, hd⟩ := CircleCover.identity A x
  exact ⟨CircleCover.hyperbolic, ⟨1, ht.le⟩, hd⟩

universe u v

example {Y : Type u} [MetricSpace Y] [CompactSpace Y] [LocallyPathConnectedSpace Y]
    [PathConnectedSpace Y] (A : Orientation Y 1) (U : RiemannianCover.{u, v} 1 Y)
    (h : U.IsHyperbolic) :
    ¬ ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
        [PathConnectedSpace X] (B : Orientation X 1) (V : RiemannianCover.{u, v} 1 X)
        (x : V.space), (V.ballVolumes x).type.IsPolynomial ∨ (V.ballVolumes x).type.IsIntermediate →
          ¬ ∃ f : C(X, Y), B.degree A f ≠ 0 :=
  fun hall ↦ (by decide : ¬ 2 ≤ 1) ((A.obstruction_iff U h).mp hall)
