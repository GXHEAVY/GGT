/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.Hyperbolic
public import GGT.Degree.LowDimension

/-!
# Exact dimension threshold for a hyperbolic target

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145).
For each target, quantify over all sources of the same dimension. In
dimensions zero and one, use the target itself as source.
-/

public section

open Metric

namespace AlexanderSpanier.Orientation

universe u v

/-- The obstruction holds for every source exactly in dimensions at least two.
The reverse implication uses the identity, so the source universe here includes
the target. The forward implication also works across universes. -/
theorem obstruction_iff {n : ℕ} {N : Type u} [MetricSpace N] [CompactSpace N]
    [LocallyPathConnectedSpace N] [PathConnectedSpace N]
    (B : Orientation N n) (V : RiemannianCover.{u, v} n N) (hv : V.IsHyperbolic) :
    (∀ (M : Type u) [MetricSpace M] [CompactSpace M] [LocallyPathConnectedSpace M]
      [PathConnectedSpace M] (A : Orientation M n) (U : RiemannianCover.{u, v} n M)
      (x : U.space), (U.ballVolumes x).type.IsPolynomial ∨ (U.ballVolumes x).type.IsIntermediate →
        ¬ ∃ f : C(M, N), A.degree B f ≠ 0) ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨b⟩ := (inferInstance : Nonempty N)
    obtain ⟨x, _⟩ := V.cover.onto b
    obtain ⟨ht, hd⟩ := B.low_dimension V (by omega) hv x
    exact h N B V x (.inl ⟨_, ht.le⟩) ⟨.id N, by rw [hd]; decide⟩
  · intro hn M _ _ _ _ A U x
    exact A.no_nonzero_degree B U V hn hv x

end AlexanderSpanier.Orientation
