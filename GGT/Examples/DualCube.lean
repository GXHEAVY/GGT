/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.MedianCycle
public import GGT.Metric.DualDistance

/-!
# Completing the six-cycle to a cube

**Source.** [Bandelt, Chepoi and Eppstein, p. 6](https://arxiv.org/pdf/1005.1721#page=6)
identify the two missing corners as medians of the alternating triples.
We realise all eight corners by consistent choices in the dual.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace MedianCycle

private theorem pairs : ∀ (i j : Fin 3) (a b : Bool), (i = j → a = b) →
    ∃ v, (i ∈ code v ↔ a = true) ∧ (j ∈ code v ↔ b = true) := by
  decide +kernel

theorem consistent (s : Set (Fin 3)) : WallDual.Consistent walls s := by
  classical
  intro i j
  obtain ⟨v, h, k⟩ := pairs i j (decide (i ∈ s)) (decide (j ∈ s)) (by rintro rfl; rfl)
  refine ⟨v, ?_, ?_⟩
  · simpa [WallDual.side, walls] using h
  · simpa [WallDual.side, walls] using k

/-- One vertex for every subset of the three labels. -/
def cube : Set (Fin 3) ≃ WallDual.Vertex walls 0 where
  toFun s := ⟨s, consistent s, Set.toFinite _⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem cube_adj (s t : Set (Fin 3)) :
    (WallDual.graph walls 0).Adj (cube s) (cube t) ↔ ∃ i, s ∆ t = {i} := Iff.rfl

theorem cube_dist (s t : Set (Fin 3)) :
    (WallDual.graph walls 0).dist (cube s) (cube t) = (s ∆ t).ncard :=
  WallDual.dist_eq isWallMap connected _ _

theorem odd_majority : wallMajority (walls 1) (walls 3) (walls 5) = {0, 2} := by
  ext i
  fin_cases i <;> simp [wallMajority, walls, code]

theorem odd_missing : ({0, 2} : Set (Fin 3)) ∉ Set.range walls := by
  rintro ⟨i, hi⟩
  have h : code i = {0, 2} := by
    apply Finset.coe_injective
    simpa only [walls, Finset.coe_insert, Finset.coe_singleton] using hi
  exact (by decide : ∀ j, code j ≠ {0, 2}) i h

theorem cube_median (i j k : Fin 6) :
    (WallDual.graph walls 0).IsMedianVertex (cube (walls i)) (cube (walls j))
      (cube (walls k)) (cube (wallMajority (walls i) (walls j) (walls k))) := by
  have c := WallDual.connected isWallMap connected 0
  have hw : (WallDual.graph walls 0).IsWallMap (fun v ↦ v.val) :=
    c.isWallMap_iff.mpr (WallDual.dist_eq isWallMap connected)
  exact (hw.isMedianVertex_iff c).mpr rfl

end MedianCycle
