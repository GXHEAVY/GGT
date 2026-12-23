/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.GraphOrbit
public import GGT.Tree.Hyperbolicity
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# The two sides of a tree edge

**Source.** Calegari, *Combinatorial Foundations*,
[Thm. 2.1](https://math.uchicago.edu/~dannyc/courses/3manifolds_2014/3_manifolds_notes.pdf#page=7).
For the direction from splittings to ends we locate crossings of an edge cut
using the four-point inequality.
-/

@[expose] public section

open Set MulAction
open scoped Pointwise

namespace SimpleGraph

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V} {x y z : V}

/-- The side of the edge from x to y containing y. -/
def edgeSide (D : SimpleGraph V) (x y : V) : Set V := {v | D.dist v y < D.dist v x}

theorem IsTree.compl_edgeSide (h : D.IsTree) (ha : D.Adj x y) :
    (D.edgeSide x y)ᶜ = D.edgeSide y x := by
  ext v
  change ¬ D.dist v y < D.dist v x ↔ D.dist v x < D.dist v y
  have := h.dist_ne_of_adj v ha
  omega

theorem IsTree.disjoint_edgeSide (h : D.IsTree) (hy : D.Adj x y) (hz : D.Adj x z)
    (hne : y ≠ z) : Disjoint (D.edgeSide x y) (D.edgeSide x z) :=
  Set.disjoint_left.mpr fun v hv hw ↦ hne (h.parent_unique v hy hz hv hw)

theorem InvariantUnder.smul_edgeSide (ha : D.InvariantUnder G) (g : G) (x y : V) :
    g • D.edgeSide x y = D.edgeSide (g • x) (g • y) := by
  ext v
  rw [mem_smul_set_iff_inv_smul_mem]
  change D.dist (g⁻¹ • v) y < D.dist (g⁻¹ • v) x ↔ _
  rw [← ha.dist_smul g, ← ha.dist_smul g (g⁻¹ • v) x, smul_inv_smul]
  rfl

/-- The only edge crossing this cut is the original edge. -/
theorem IsTree.crossing_edgeSide (t : D.IsTree) (h : D.Adj x y)
    {u v : V} (a : D.Adj u v) (hu : u ∉ D.edgeSide x y) (hv : v ∈ D.edgeSide x y) :
    u = x ∧ v = y := by
  have hu' : D.dist u x < D.dist u y := by
    change u ∈ (D.edgeSide x y)ᶜ at hu
    rw [t.compl_edgeSide h] at hu
    exact hu
  change D.dist v y < D.dist v x at hv
  have e := t.four_point u v y x
  rw [dist_eq_one_iff_adj.mpr a, dist_eq_one_iff_adj.mpr h.symm] at e
  rw [← t.connected.dist_eq_zero_iff, ← t.connected.dist_eq_zero_iff]
  omega

end SimpleGraph
