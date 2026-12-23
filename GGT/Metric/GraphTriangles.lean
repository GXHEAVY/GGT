/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.ThinTriangles
public import GGT.Metric.Graph
public import GGT.Tree.Interval
import Mathlib.Tactic.Linarith

/-!
# Thin triangles of shortest walks

**Source.** Sébastien Gouëzel,
[thin-triangles](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=59).
We choose vertices at integer positions on the specified shortest walks.
-/

public section

namespace SimpleGraph.Connected

open Metric

variable {V : Type*} {D : SimpleGraph V} (c : D.Connected) {δ : ℝ}
  {o x y z : V}

include c

/-- Each vertex on a shortest walk lies between the endpoints. -/
theorem mem_vertexInterval_of_shortest {w : D.Walk x y} (hw : w.length = D.dist x y)
    (hz : z ∈ w.support) : z ∈ D.vertexInterval x y := by
  obtain ⟨p, q, _, _, rfl⟩ := (w.isPath_of_length_eq_dist hw).mem_support_iff_exists_append.mp hz
  rw [c.mem_vertexInterval]
  rw [Walk.length_append] at hw
  exact le_antisymm ((Nat.add_le_add (dist_le p) (dist_le q)).trans_eq hw) c.dist_triangle

/-- The vertex at index n on a shortest walk is exactly n steps from the start. -/
theorem dist_getVert_of_shortest {w : D.Walk x y} (hw : w.length = D.dist x y)
    {n : ℕ} (hn : n ≤ D.dist x y) : D.dist x (w.getVert n) = n := by
  have ha := dist_le (w.take n)
  have hb := dist_le (w.drop n)
  rw [Walk.take_length, hw, inf_eq_left.mpr hn] at ha
  rw [Walk.drop_length, hw] at hb
  have := c.dist_triangle (u := x) (v := w.getVert n) (w := y)
  omega

theorem dist_add_of_mem_interval (hz : z ∈ D.vertexInterval x y) :
    let := c.vertexMetric
    Dist.dist x z + Dist.dist z y = Dist.dist x y := by
  change (D.dist x z : ℝ) + D.dist z y = D.dist x y
  exact_mod_cast c.mem_vertexInterval.mp hz

/-- The vertex on the other side can be chosen at the very same distance
from the common origin, up to the Gromov product of the endpoints. -/
theorem close_on_shortest
    (h : let := c.vertexMetric; HasGromovProductBound V δ)
    (hp : z ∈ D.vertexInterval o x) {w : D.Walk o y} (hw : w.length = D.dist o y)
    (ht : let := c.vertexMetric; (D.dist o z : ℝ) ≤ gromovProduct o x y) :
    (D.dist z (w.getVert (D.dist o z)) : ℝ) ≤ 4 * δ := by
  let := c.vertexMetric
  have hn : D.dist o z ≤ D.dist o y :=
    Nat.cast_le.mp (ht.trans (gromovProduct_le_dist_right o x y))
  have he := c.dist_getVert_of_shortest hw hn
  have hq := c.mem_vertexInterval_of_shortest hw (w.getVert_mem_support (D.dist o z))
  apply HasGromovProductBound.initial_segments h
    (c.dist_add_of_mem_interval hp) (c.dist_add_of_mem_interval hq) _ ht
  change (D.dist o z : ℝ) = D.dist o (w.getVert (D.dist o z))
  rw [he]

/-- A point on any shortest walk from x to y is within four times the error
of one of the two chosen other sides. -/
theorem thin_triangles (h : let := c.vertexMetric; HasGromovProductBound V δ)
    (hz : z ∈ D.vertexInterval x y) {p : D.Walk x o} {q : D.Walk y o}
    (hp : p.length = D.dist x o) (hq : q.length = D.dist y o) :
    ∃ w, (w ∈ p.support ∨ w ∈ q.support) ∧ (D.dist z w : ℝ) ≤ 4 * δ := by
  let := c.vertexMetric
  have split : (D.dist x z : ℝ) ≤ gromovProduct x y o ∨
      (D.dist y z : ℝ) ≤ gromovProduct y x o := by
    have hh := gromovProduct_add_gromovProduct₁₂ x y o
    have he := c.dist_add_of_mem_interval hz
    change Dist.dist x z ≤ _ ∨ Dist.dist y z ≤ _
    by_contra! hn
    linarith only [he, hh, hn.1, hn.2, _root_.dist_comm y z]
  rcases split with ht | ht
  · exact ⟨_, Or.inl (p.getVert_mem_support _), c.close_on_shortest h hz hp ht⟩
  · rw [vertexInterval_comm] at hz
    exact ⟨_, Or.inr (q.getVert_mem_support _), c.close_on_shortest h hz hq ht⟩

end SimpleGraph.Connected
