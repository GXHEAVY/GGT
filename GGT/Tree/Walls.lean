/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Walls
public import GGT.Tree.EdgeSide

/-!
# The wall coordinates of a tree

**Source.** Cashen, *Notes on Coxeter Groups*,
[Corollary 1.3.39, p. 191](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
gives the wall metric for median graphs. We realise it for trees directly:
orient each edge away from a chosen root and record its far side.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o x y : V}

/-- An edge oriented by strictly increasing distance from the root. -/
abbrev RootedEdge (D : SimpleGraph V) (o : V) :=
  {e : V × V // D.Adj e.1 e.2 ∧ D.dist o e.1 < D.dist o e.2}

/-- The edges whose far side contains x. In a tree, these are the edges
on the path from the root to x. -/
def edgeWalls (D : SimpleGraph V) (o x : V) : Set (D.RootedEdge o) :=
  {e | x ∈ D.edgeSide e.val.1 e.val.2}

@[simp]
theorem edgeWalls_root (D : SimpleGraph V) (o : V) : D.edgeWalls o o = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun e ↦ not_lt.mpr e.property.2.le

theorem IsTree.edgeWalls_adj (t : D.IsTree) (a : D.Adj x y) (h : D.dist o x < D.dist o y) :
    D.edgeWalls o x ∆ D.edgeWalls o y = {⟨(x, y), a, h⟩} := by
  ext ⟨⟨u, v⟩, huv, hd⟩
  change D.dist o u < D.dist o v at hd
  rw [mem_singleton_iff, mem_symmDiff, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · obtain ⟨rfl, rfl⟩ := t.crossing_edgeSide huv a.symm hy hx
      omega
    · obtain ⟨rfl, rfl⟩ := t.crossing_edgeSide huv a hx hy
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    right
    change D.dist v v < D.dist v u ∧ ¬ D.dist u v < D.dist u u
    simp [dist_eq_one_iff_adj.mpr a.symm]

/-- In a tree each edge toggles its own coordinate and none other. -/
theorem IsTree.isWallMap_edgeWalls (t : D.IsTree) (o : V) : D.IsWallMap (D.edgeWalls o) := by
  intro x y a
  rcases (t.dist_ne_of_adj o a).lt_or_gt with h | h
  · refine ⟨_, t.edgeWalls_adj a h, fun z hz ↦ ?_⟩
    rw [mem_symmDiff]
    right
    change D.dist z y < D.dist z x ∧ ¬ D.dist x y < D.dist x x
    rw [dist_comm (u := z), dist_comm (u := z), dist_self]
    exact ⟨hz, Nat.not_lt_zero _⟩
  · refine ⟨_, (symmDiff_comm _ _).trans (t.edgeWalls_adj a.symm h), fun z hz ↦ ?_⟩
    rw [mem_symmDiff]
    left
    change D.dist x x < D.dist x y ∧ ¬ D.dist z x < D.dist z y
    rw [dist_comm (u := z), dist_comm (u := z), dist_self, dist_eq_one_iff_adj.mpr a]
    exact ⟨Nat.one_pos, not_lt_of_ge hz.le⟩

theorem IsTree.dist_eq_ncard_edgeWalls (t : D.IsTree) (o x y : V) :
    D.dist x y = (D.edgeWalls o x ∆ D.edgeWalls o y).ncard :=
  (t.isWallMap_edgeWalls o).dist_eq t.connected x y

theorem IsTree.finite_edgeWalls (t : D.IsTree) (o x : V) : (D.edgeWalls o x).Finite := by
  simpa [Set.symmDiff_def] using ((t.isWallMap_edgeWalls o).count (t.connected o x)).1

end SimpleGraph
