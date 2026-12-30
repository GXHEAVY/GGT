/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.GateClass
import GGT.Examples.GridGateEnd
import GGT.Examples.StarBall
import GGT.Metric.Hyperbolicity
import GGT.Tree.Hyperbolicity

/-!
# An oscillating projection and a surviving rail

**Source.** Compare Fioravanti, [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29),
for the projection to the closure.
-/

open Set SimpleGraph SimpleGraph.WallDual PeriodicLine

set_option linter.privateModule false

namespace AxialGrid

private def alternating (n : ℕ) : ℤ × ℤ := (if n % 2 = 0 then 0 else n, n)

private def project (x : ℤ × ℤ) := horizontal x.1

example :
    (∀ x, graph.IsGate (range horizontal) x (project x)) ∧
    graph.IsGromovSequence (0, 0) alternating ∧
    (∀ k : ℕ, ∃ i, k < graph.dist (0, 0) (project (alternating i))) ∧
    ¬ graph.IsGromovSequence (0, 0) (project ∘ alternating) := by
  refine ⟨horizontal_gate, ?_, ?_, ?_⟩
  · refine fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩
    simp only [dist_eq, alternating]
    omega
  · intro k
    refine ⟨2 * k + 1, ?_⟩
    simp only [dist_eq, project, alternating, horizontal]
    split <;> omega
  · intro h
    obtain ⟨N, hN⟩ := h 0
    have hx := hN (2 * N) (by omega) (2 * N) (by omega)
    simp [project, alternating, horizontal] at hx

example :
    north.toGromov gridWalls_exact isMedianGraph (0, 0) =
      eastChoice.toGromov gridWalls_exact isMedianGraph (0, 0) ∧
    gateRow gridWalls (range horizontal) north.val ∈ range gridWalls ∧
    gateRow gridWalls (range horizontal) eastChoice.val ∉ range gridWalls := by
  refine ⟨?_, ⟨(0, 0), project_north.symm⟩, project_east.symm ▸ eastChoice.property.2⟩
  have he := Boundary.toGromov_gateRow (b := northEast) (d := eastChoice)
    gridWalls_exact isMedianGraph (range_nonempty horizontal) project_northEast (0, 0)
  refine Eq.trans ?_ he
  apply Boundary.toGromov_eq_of_infinite
  refine ((forward_infinite 0).image (Sum.inr_injective (α := ℤ)).injOn).mono ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨hi, hi⟩

end AxialGrid

namespace StarRail

abbrev graph := line □ starGraph (0 : ℕ)

example (r : graph.GromovSeq (0, 0)) : graph.IsGromovSequence (0, 0) (sliceGate 0 ∘ r.val) := by
  have d := connected_starGraph (0 : ℕ)
  have c := connected.boxProd d
  have g := isTree.isMedianGraph.boxProd (isTree_starGraph (0 : ℕ)).isMedianGraph
  have h := isWallMap_thresholds.boxProd ((isTree_starGraph 0).isWallMap_edgeWalls 0) connected d
  have ht := connected.hasThinTriangles_of_bound isTree.hasGromovProductBound
  obtain ⟨C, hc⟩ := c.thin_of_embedding connected ht (f := Prod.fst)
    (StarProduct.quasiIsometry_fst connected (0 : ℕ)).1
  have hp := connected.isGate_slice d 0
  apply (IsGate.projected_iff c hp hc).mpr
  obtain ⟨b, hb⟩ := Boundary.toGromov_surjective h g _ (GromovBoundary.mk r)
  rw [← hb]
  exact (Boundary.gateRow_notMem_iff_represented h g
    ⟨_, (hp (0, 0)).1⟩ (c.convex_of_gates fun x ↦ ⟨_, hp x⟩) hc _).mp
    (StarProduct.project_boundary thresholds 0 b)

end StarRail
