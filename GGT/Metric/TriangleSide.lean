/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphTriangles
import Mathlib.Tactic.Linarith

/-!
# Distance from a vertex to an opposite side

**Source.** Sébastien Gouëzel,
[dist-triangle-side-middle](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=60).
A point at the exact parameter need not exist on a graph. Rounding the
parameter down costs at most half a step.
-/

public section

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {o x y p : X} {δ : ℝ}

/-- Any point between the two endpoints gives an upper bound for their product. -/
theorem gromovProduct_le_dist_of_between (o : X) (hp : dist x p + dist p y = dist x y) :
    gromovProduct o x y ≤ dist o p := by
  rw [gromovProduct_eq]
  linarith only [hp, dist_triangle o p x, dist_triangle o p y, dist_comm p x]

/-- Moving off the ideal parameter along a side costs at most the parameter error. -/
theorem HasGromovProductBound.dist_side_le (h : HasGromovProductBound X δ)
    (o : X) (hp : dist x p + dist p y = dist x y) :
    dist o p ≤ gromovProduct o x y + |dist x p - gromovProduct x o y| + 2 * δ := by
  have hs := hasGromovProductBound_iff_four_point.mp h o x p y
  rw [← sub_le_iff_le_add, le_max_iff] at hs
  rw [gromovProduct_eq, gromovProduct_eq, dist_comm x o]
  rcases hs with hs | hs
  · linarith only [hs, hp, dist_comm y p,
      neg_le_abs (dist x p - (dist o x + dist x y - dist o y) / 2)]
  · linarith only [hs, le_abs_self (dist x p - (dist o x + dist x y - dist o y) / 2)]

end Metric

namespace SimpleGraph.Connected

open Metric

variable {V : Type*} {D : SimpleGraph V} (c : D.Connected) {δ : ℝ} {x y : V}

include c

/-- The integer part of a vertex Gromov product is at most half a step below it. -/
theorem exists_half_step (o x y : V) :
    let := c.vertexMetric
    ∃ n : ℕ, (n : ℝ) ≤ gromovProduct o x y ∧ gromovProduct o x y ≤ n + 1 / 2 := by
  let a := D.dist o x + D.dist o y - D.dist x y
  have he : a + D.dist x y = D.dist o x + D.dist o y := by
    apply Nat.sub_add_cancel
    rw [dist_comm (u := o) (v := x)]
    exact c.dist_triangle
  have he' : (a : ℝ) + D.dist x y = (D.dist o x : ℝ) + D.dist o y := by exact_mod_cast he
  let := c.vertexMetric
  refine ⟨a / 2, ?_⟩
  rw [gromovProduct_eq]
  change _ ≤ ((D.dist o x : ℝ) + D.dist o y - D.dist x y) / 2 ∧
    ((D.dist o x : ℝ) + D.dist o y - D.dist x y) / 2 ≤ _
  have hl : (2 : ℝ) * ↑(a / 2) ≤ a := by exact_mod_cast (show 2 * (a / 2) ≤ a by omega)
  have hu : (a : ℝ) ≤ 2 * ↑(a / 2) + 1 := by
    exact_mod_cast (show a ≤ 2 * (a / 2) + 1 by omega)
  constructor <;> linarith only [he', hl, hu]

/-- Each chosen shortest walk contains a vertex whose distance to o approximates
the product, with at most half a step of discretisation error. -/
theorem exists_dist_side_le (h : let := c.vertexMetric; HasGromovProductBound V δ)
    (o : V) {w : D.Walk x y} (hw : w.length = D.dist x y) :
    let := c.vertexMetric
    ∃ p ∈ w.support, gromovProduct o x y ≤ Dist.dist o p ∧
      Dist.dist o p ≤ gromovProduct o x y + 1 / 2 + 2 * δ := by
  let := c.vertexMetric
  obtain ⟨n, hn, hu⟩ := c.exists_half_step x o y
  have hn' : n ≤ D.dist x y := Nat.cast_le.mp (hn.trans (gromovProduct_le_dist_right x o y))
  have he : Dist.dist x (w.getVert n) = n :=
    congrArg Nat.cast (c.dist_getVert_of_shortest hw hn')
  have hp := w.getVert_mem_support n
  have hs := c.dist_add_of_mem_interval (c.mem_vertexInterval_of_shortest hw hp)
  refine ⟨_, hp, gromovProduct_le_dist_of_between o hs, (h.dist_side_le o hs).trans ?_⟩
  have ha : |Dist.dist x (w.getVert n) - gromovProduct x o y| ≤ 1 / 2 := by
    rw [he, abs_le]
    constructor <;> linarith
  exact add_le_add_left (add_le_add_right ha _) _

end SimpleGraph.Connected
