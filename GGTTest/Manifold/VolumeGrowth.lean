/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.VolumeGrowth

/-!
# Comparing volume growth functions

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143).
Compare any two centres via the fundamental group and read off both inequalities.
-/

open Metric MeasureTheory GrowthFunction Group
open scoped NNReal

variable {M : Type*} [MetricSpace M] [CompactSpace M] {n : ℕ}
  (C : RiemannianCover n M) (x y : C.space)

example (r : ℝ≥0) : (C.ballVolumes x r : ℝ) =
    (riemannianVolume n C.space).real (closedBall x r) := rfl

example (b : M) {ι : Type*} [Finite ι] (P : Generators (FundamentalGroup M b) ι) :
    C.ballVolumes x ≤ step P.wordGrowth_mono ∧ step P.wordGrowth_mono ≤ C.ballVolumes x :=
  type_eq_iff.mp (C.ballVolumes_type x b P)

example : (C.ballVolumes x).type = (C.ballVolumes y).type :=
  (C.ballVolumes_growthType x (C.proj x)).trans (C.ballVolumes_growthType y (C.proj x)).symm

example (n : ℕ) : riemannianVolume n (EuclideanSpace ℝ (Fin n)) = volume :=
  riemannianVolume_euclidean n
