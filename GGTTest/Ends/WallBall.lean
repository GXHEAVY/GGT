/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.BallGate
import GGT.Examples.CliqueChain
import GGT.Ends.Visible
import GGT.Examples.GridGateEnd
import GGT.Examples.StarBall

/-!
# Testing which directions arise from wall choices

**Sources.** Compare Genevois, [Proposition A.2](https://arxiv.org/pdf/1610.07791#page=54),
and Bandelt and van de Vel,
[Proposition 2.2](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6).
-/

open SimpleGraph Set SimpleGraph.WallDual

example : ¬ CliqueChain.direction.Visible := by
  intro he
  obtain ⟨b, _⟩ := (Boundary.exists_iff_visible (Simplex.walls CliqueChain.base)
    (Simplex.median CliqueChain.base) CliqueChain.direction).mpr he
  exact CliqueChain.empty_boundary.false b

example : ∃ v, DominatesEnd v CliqueChain.direction.toEnd := by
  by_contra! hu
  obtain ⟨b, _⟩ := Boundary.exists_toBallEnd (Simplex.walls CliqueChain.base)
    (Simplex.median CliqueChain.base) CliqueChain.direction hu
  exact CliqueChain.empty_boundary.false b

example : Nonempty (Boundary (Simplex.row (⊤ : SimpleGraph ℕ))) := by
  refine ⟨⟨univ, (Simplex.boundary_iff _).mpr ⟨?_, infinite_univ⟩⟩⟩
  exact fun _ _ _ _ h ↦ h

open AxialGrid

example (o : ℤ × ℤ) : northEast.toBallEnd gridWalls_exact isMedianGraph o =
    eastChoice.toBallEnd gridWalls_exact isMedianGraph o :=
  Boundary.toBallEnd_gateRow gridWalls_exact isMedianGraph o (range_nonempty _)
    horizontal_convex project_northEast

open PeriodicLine in
example (a : (line □ starGraph (0 : ℕ)).BallEnd (0, 0)) (m : ℕ) :
    ∃ n, ∀ x ∈ (a.part n).supp, m < (line □ starGraph (0 : ℕ)).dist (sliceGate 0 x) (0, 0) :=
  (IsGate.mapsBallEnd_iff (connected.boxProd (connected_starGraph 0))
    (connected.isGate_slice (connected_starGraph 0) 0) a).mp (StarProduct.star_slice _ _ a) m
