/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.CliqueSpeed
import GGT.Examples.Sublinear
import GGT.Ends.Visible
meta import GGT.Examples.CliqueSpeed
meta import GGT.Examples.SlowChain

/-!
# Two tests for quasi-isometric embeddings of the natural numbers

**Source.** Compare Krön and Möller,
[Definition 3.8 and Example 3.12](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=9).
-/

open SimpleGraph SimpleGraph.WallDual

open scoped symmDiff

set_option linter.hashCommand false

namespace CliqueChain

example : (let := (Simplex.connected base).vertexMetric
           Metric.QuasiIsometricEmbedding level) ∧
    (∀ n m : ℕ, n ≤ m → level m ∈ (direction.part n).supp) ∧ ¬ direction.Visible := by
  refine ⟨embedding, fun _ _ h ↦ reaches h, fun hv ↦ ?_⟩
  obtain ⟨b, _⟩ := (Boundary.exists_iff_visible (Simplex.walls base)
    (Simplex.median base) direction).mpr hv
  exact empty_boundary.false b

#guard ((level 2).val ∆ (level 3).val).card == 3

end CliqueChain

namespace SlowChain

example : graph.IsMedianGraph ∧ Nonempty (graph.BallEnd root) ∧
    ∀ r : ℕ → Vertex,
      let := (Simplex.connected base).vertexMetric
      ¬ Metric.QuasiIsometricEmbedding r :=
  ⟨Simplex.median base, ⟨direction⟩, no_embedding⟩

example (r : ℕ → Vertex) (h : ∀ n, graph.Adj (r n) (r (n + 1)))
    (he : ∀ m, ∃ N, ∀ n ≥ N, r n ∈ (direction.part m).supp) :
    ∃ A, ∀ n, 10 * graph.dist (r n) root ≤ n + A := by
  refine sublinear (B := 1) (fun n ↦ by rw [Simplex.distance, h n]) (fun m ↦ ?_) 10
  obtain ⟨N, hN⟩ := he m
  exact ⟨N, fun n hn ↦ direction.far m (hN n hn)⟩

#guard (level 2).val.card == 7
#guard ((level 2).val ∩ (level 3).val).card == 4
#guard ((level 2).val ∆ (level 3).val).card == 8

end SlowChain
