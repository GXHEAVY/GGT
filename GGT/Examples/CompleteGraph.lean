/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.TriangleSide
import Mathlib.Tactic.Linarith

/-!
# Rounding in a triangle of the complete graph

**Source.** Gouëzel,
[dist-triangle-side-middle](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=60).
Test the discrete estimate on three distinct vertices.
-/

public section

namespace SimpleGraph

open Metric

variable {V : Type*} [Nonempty V]

/-- Every complete graph satisfies the zero-error inequality on vertices. -/
theorem completeGraph_hasGromovProductBound :
    let := (connected_top (V := V)).vertexMetric
    HasGromovProductBound V 0 := by
  classical
  let := (connected_top (V := V)).vertexMetric
  apply hasGromovProductBound_iff_four_point.mpr
  intro o x y z
  have hd (a b : V) : Dist.dist a b = if a = b then 0 else 1 := by
    change ((⊤ : SimpleGraph V).dist a b : ℝ) = _
    simp [dist_top]
  simp only [hd, mul_zero, add_zero, le_max_iff]
  grind

/-- The ideal distance to the opposite side is one half. Every available
vertex on that side is at distance one. -/
theorem completeGraph_dist_side {o x y : V} (hx : o ≠ x) (hy : o ≠ y) (hxy : x ≠ y)
    {p : V} (hp : p ∈ (⊤ : SimpleGraph V).vertexInterval x y) :
    let := (connected_top (V := V)).vertexMetric
    gromovProduct o x y = 1 / 2 ∧ Dist.dist o p = gromovProduct o x y + 1 / 2 := by
  let := (connected_top (V := V)).vertexMetric
  have hd {a b : V} (h : a ≠ b) : Dist.dist a b = 1 := by
    change ((⊤ : SimpleGraph V).dist a b : ℝ) = 1
    simp [dist_top_of_ne h]
  have he : gromovProduct o x y = 1 / 2 := by
    rw [gromovProduct_eq, hd hx, hd hy, hd hxy]
    norm_num
  have hn : o ≠ p := by
    have hl := gromovProduct_le_dist_of_between o (connected_top.dist_add_of_mem_interval hp)
    rintro rfl
    rw [_root_.dist_self, he] at hl
    norm_num at hl
  exact ⟨he, by rw [hd hn, he]; norm_num⟩

end SimpleGraph
