/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.MetricSpace.GromovProduct
import Mathlib.Tactic.Linarith

/-!
# Two conventions for the four-point inequality

**Source.** Gouëzel,
[*Gromov hyperbolic spaces in Isabelle*](https://isa-afp.org/entries/Gromov_Hyperbolicity.html),
on the metric and Gromov product formulations. We use Mathlib's basepoint-first convention.
-/

public section

open Metric

/-- Translation between the Gromov product and four-point conventions.
The additive error in the distance sum is twice the product error. -/
theorem Metric.gromovProduct_min_iff_four_point {X : Type*} [PseudoMetricSpace X]
    (o x y z : X) (δ : ℝ) :
    min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z ↔
      dist o y + dist x z ≤ max (dist o x + dist y z) (dist o z + dist x y) + 2 * δ := by
  rw [← sub_le_iff_le_add, le_max_iff, sub_le_iff_le_add, min_le_iff]
  simp only [gromovProduct_eq]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith
