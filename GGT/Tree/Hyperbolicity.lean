/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Graph
public import GGT.Tree.Projection
public import GGT.Metric.ThinTriangles
import Mathlib.Tactic.Linarith

/-!
# The four-point inequality for trees

**Source.** Löh, *Geometric Group Theory*,
[Prop. 6.2.17](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173).
The source treats the geometric realisation. Here we prove the zero-constant
four-point and Gromov product inequalities on vertices directly.
-/

public section

open Metric

namespace SimpleGraph.IsTree

variable {V : Type*} {D : SimpleGraph V} (t : D.IsTree)
include t

/-- A fourth vertex splits the opposite side at or to one side of the median. -/
theorem four_point (o x y z : V) :
    D.dist o y + D.dist x z ≤ max (D.dist o x + D.dist y z) (D.dist o z + D.dist x y) := by
  obtain ⟨m, ⟨h, hx, hz⟩, _⟩ := t.existsUnique_median x z o
  have h₁ := t.connected.dist_triangle (u := o) (v := m) (w := y)
  have h₂ := t.vertexInterval_subset x y z h
  rw [t.connected.mem_vertexInterval] at h hx hz
  rw [dist_comm (u := m) (v := x)] at hx
  rw [le_max_iff]
  rcases h₂ with h₂ | h₂
  · rw [t.connected.mem_vertexInterval] at h₂
    right
    omega
  · rw [t.connected.mem_vertexInterval, dist_comm (u := y) (v := m)] at h₂
    left
    omega

/-- The Gromov product measures the distance to the median. -/
theorem gromovProduct_eq_dist_median {o x z m : V}
    (h : m ∈ D.vertexInterval x z) (hx : m ∈ D.vertexInterval o x)
    (hz : m ∈ D.vertexInterval o z) :
    let := t.connected.vertexMetric
    gromovProduct o x z = D.dist o m := by
  let := t.connected.vertexMetric
  dsimp only
  rw [gromovProduct_eq]
  change ((D.dist o x : ℝ) + D.dist o z - D.dist x z) / 2 = _
  rw [t.connected.mem_vertexInterval] at h hx hz
  rw [← hx, ← hz, ← h, dist_comm (u := m) (v := x)]
  push_cast
  linarith

/-- Zero-hyperbolicity in Gromov product form for the vertex metric. -/
theorem min_gromovProduct_le (o x y z : V) :
    let := t.connected.vertexMetric
    min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x z := by
  let := t.connected.vertexMetric
  suffices min (gromovProduct o x y) (gromovProduct o y z) - 0 ≤ gromovProduct o x z by
    simpa using this
  rw [gromovProduct_min_iff_four_point, mul_zero, add_zero]
  change (D.dist o y : ℝ) + D.dist x z ≤
    max ((D.dist o x : ℝ) + D.dist y z) ((D.dist o z : ℝ) + D.dist x y)
  exact_mod_cast t.four_point o x y z

theorem hasGromovProductBound :
    let := t.connected.vertexMetric
    HasGromovProductBound V 0 := by
  dsimp only
  intro o x y z
  rw [sub_zero]
  exact t.min_gromovProduct_le o x y z

end SimpleGraph.IsTree
