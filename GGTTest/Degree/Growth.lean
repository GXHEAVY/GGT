/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.Growth

/-!
# Applying the degree comparison

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144).
-/

open AlexanderSpanier Group Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace Y]
  {n : ℕ} (A : Orientation X n) (B : Orientation Y n) (f : C(X, Y))

example (b : X) : (FundamentalGroup.map (ContinuousMap.id X) b).range.FiniteIndex :=
  A.finiteIndex A _ b (by rw [A.degree_id]; decide)

example (h : A.degree B f ≠ 0) {x : X} {y : Y}
    {ι κ : Type*} [Finite ι] [Finite κ] (P : Generators (FundamentalGroup X x) ι)
    (Q : Generators (FundamentalGroup Y y) κ) : GrowthLE Q.wordGrowth P.wordGrowth :=
  A.wordGrowthLE B f h P Q

example (h : A.degree B f ≠ 0) (U : RiemannianCover n X) (V : RiemannianCover n Y)
    (x : U.space) (y : V.space) : V.ballVolumes y ≤ U.ballVolumes x :=
  A.ballVolumesLE B f h U V x y
