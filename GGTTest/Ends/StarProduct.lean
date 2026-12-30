/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.StarProduct

/-!
# The rail of centres and a ladder

**Source.** Compare Krön's chain of cliques in
[Example 5](https://arxiv.org/pdf/math/0010033#page=12).
We test a projection with displacement at most one on two products of trees.
-/

open SimpleGraph Set SimpleGraph.WallDual PeriodicLine StarProduct

public section

namespace StarProductTest

abbrev starLine := line □ starGraph (0 : ℕ)
abbrev starWalls := productWalls thresholds ((starGraph (0 : ℕ)).edgeWalls 0)

example : (Nat.card starLine.end = 1 ∧ Nat.card line.end = 2) := ends_differ 0

example (e : starLine.end) (d : line.end) : ¬ MapsEnd Prod.fst e d :=
  connected.not_mapsEnd_fst (connected_starGraph 0) e id d

example (e : starLine.end) : ¬ MapsEnd (sliceGate 0) e e :=
  connected.not_mapsEnd_fst (connected_starGraph 0) e (fun n ↦ (n, 0)) e

example (e : starLine.end) : DominatesEnd (0, 0) e := dominates_center connected 0 e 0

example (x : ℤ × ℕ) : starLine.dist x (sliceGate 0 x) ≤ 1 := displacement connected 0 x

example : Nonempty (Boundary starWalls) := by
  have hc : Consistent ((starGraph (0 : ℕ)).edgeWalls 0) ((starGraph 0).edgeWalls 0 0) :=
    fun _ _ ↦ ⟨0, Iff.rfl, Iff.rfl⟩
  exact ⟨⟨sumRow _ _, forward_consistent.boxProd hc,
    fun h ↦ forward_missing (sumRow_mem_range.mp h).1⟩⟩

example (b : Boundary starWalls) : gateRow starWalls (univ ×ˢ {(0 : ℕ)}) b.val ∉ range starWalls :=
  project_boundary thresholds 0 b

example (e : starLine.end) (h : ∀ v, ¬ DominatesEnd v e) : False := by
  have d := connected_starGraph (0 : ℕ)
  have g := isTree.isMedianGraph.boxProd (isTree_starGraph (0 : ℕ)).isMedianGraph
  have w := isWallMap_thresholds.boxProd ((isTree_starGraph 0).isWallMap_edgeWalls 0) connected d
  have hm := (Boundary.mapsEnd_iff_nonprincipal w g
    (connected.isGate_slice d 0) h).mpr fun b _ ↦ project_boundary thresholds 0 b
  exact connected.not_mapsEnd_fst d e (fun n ↦ (n, 0)) e hm

example : ∀ e : (line □ starGraph false).end, MapsEnd (sliceGate false) e e :=
  (connected.sliceGate_mapsEnd_iff (connected_starGraph false) false).mpr inferInstance

end StarProductTest
