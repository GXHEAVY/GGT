/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallProduct
public import GGT.Examples.GridProjection
public import GGT.Examples.LineOrientation

/-!
# Projecting directions in the square grid

**Sources.** Fioravanti, [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29),
treats the gate to the closure of a convex set. We calculate three projections
using Ovchinnikov's [product coordinates](https://arxiv.org/pdf/0704.0010#page=17).
See Bowditch's [Example 11.4](https://bhbowditch.com/papers/median-algebras.pdf#page=113).
-/

@[expose] public section

open Set SimpleGraph SimpleGraph.WallDual PeriodicLine

namespace AxialGrid

abbrev gridWalls := productWalls thresholds thresholds

theorem gridWalls_exact : graph.IsWallMap gridWalls :=
  isWallMap_thresholds.boxProd isWallMap_thresholds connected connected

theorem zero_consistent : Consistent thresholds (thresholds 0) :=
  fun _ _ ↦ ⟨0, Iff.rfl, Iff.rfl⟩

def north : Boundary gridWalls :=
  ⟨sumRow (thresholds 0) univ, zero_consistent.boxProd forward_consistent,
    fun h ↦ forward_missing (sumRow_mem_range.mp h).2⟩

def eastChoice : Boundary gridWalls :=
  ⟨sumRow univ (thresholds 0), forward_consistent.boxProd zero_consistent,
    fun h ↦ forward_missing (sumRow_mem_range.mp h).1⟩

def northEast : Boundary gridWalls :=
  ⟨sumRow univ univ, forward_consistent.boxProd forward_consistent,
    fun h ↦ forward_missing (sumRow_mem_range.mp h).1⟩

private theorem gate_horizontal {r : Set ℤ} (hr : Consistent thresholds r) (t : Set ℤ) :
    gateRow gridWalls (range horizontal) (sumRow r t) = sumRow r (thresholds 0) := by
  have he : range horizontal = (univ : Set ℤ) ×ˢ ({0} : Set ℤ) := by
    ext ⟨x, y⟩
    simp [horizontal, eq_comm]
  have h₁ : gateRow thresholds univ r = r := by
    ext i
    obtain ⟨x, hx, _⟩ := hr i i
    exact (agree_gateRow _ _ _ i).mpr ⟨x, mem_univ _, hx⟩
  have h₂ : gateRow thresholds {0} t = thresholds 0 := by
    ext j
    simp only [gateRow, mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, side]
    tauto
  rw [he, gateRow_product univ_nonempty (singleton_nonempty _), h₁, h₂]

theorem project_north :
    gateRow gridWalls (range horizontal) north.val = gridWalls (0, 0) :=
  gate_horizontal zero_consistent univ

theorem project_east :
    gateRow gridWalls (range horizontal) eastChoice.val = eastChoice.val :=
  gate_horizontal forward_consistent (thresholds 0)

theorem project_northEast :
    gateRow gridWalls (range horizontal) northEast.val = eastChoice.val :=
  gate_horizontal forward_consistent univ

theorem northEast_ne_east : northEast ≠ eastChoice := by
  intro he
  have h : Sum.inr 0 ∈ northEast.val := mem_univ (0 : ℤ)
  rw [he] at h
  exact lt_irrefl (0 : ℤ) h

theorem same_end :
    northEast.toEnd gridWalls_exact isMedianGraph =
      eastChoice.toEnd gridWalls_exact isMedianGraph :=
  Boundary.toEnd_gateRow gridWalls_exact isMedianGraph (range_nonempty _)
    horizontal_convex project_northEast

theorem north_missed : ¬ north.Adherent (range horizontal) := by
  rw [← Boundary.gateRow_fixed_iff gridWalls_exact isMedianGraph
    (range_nonempty _) horizontal_convex, project_north]
  exact fun he ↦ north.property.2 ⟨_, he⟩

end AxialGrid
