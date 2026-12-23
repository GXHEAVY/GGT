/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FourPoint
import Mathlib.Tactic.Linarith

/-!
# Comparing initial portions of geodesics

**Source.** Sébastien Gouëzel, *Gromov hyperbolic spaces in Isabelle*,
[Thin triangles](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=59).
Use distance equalities for the selected points. This works equally well for
continuous geodesics and integer positions on shortest graph walks.
-/

@[expose] public section

namespace Metric

/-- The Gromov product inequality at all basepoints for the specified error.
We use a predicate so different bounds on the same space can be compared. -/
def HasGromovProductBound (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ o x y z : X, min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ : ℝ}

theorem hasGromovProductBound_iff_four_point :
    HasGromovProductBound X δ ↔ ∀ o x y z : X,
      dist o y + dist x z ≤ max (dist o x + dist y z) (dist o z + dist x y) + 2 * δ := by
  simp only [HasGromovProductBound, gromovProduct_min_iff_four_point]

namespace HasGromovProductBound

theorem nonneg (h : HasGromovProductBound X δ) (x : X) : 0 ≤ δ := by
  simpa using h x x x x

theorem mono (h : HasGromovProductBound X δ) {ε : ℝ} (he : δ ≤ ε) :
    HasGromovProductBound X ε :=
  fun o x y z ↦ (sub_le_sub_left he _).trans (h o x y z)

/-- Pass through two intermediate points, losing at most twice the error. -/
theorem chain (h : HasGromovProductBound X δ) {o a b c d : X} {t : ℝ}
    (hab : t ≤ gromovProduct o a b) (hbc : t ≤ gromovProduct o b c)
    (hcd : t ≤ gromovProduct o c d) : t - 2 * δ ≤ gromovProduct o a d := by
  have hac : t - δ ≤ gromovProduct o a c :=
    (sub_le_sub_right (le_min hab hbc) δ).trans (h o a b c)
  have hcd' : t - δ ≤ gromovProduct o c d := (sub_le_self t (h.nonneg o)).trans hcd
  have hl := le_min hac hcd'
  linarith only [hl, h o a c d]

/-- Two points on sides from o, at equal distance from o up to the branching
parameter, lie at distance at most four times the Gromov product error. -/
theorem initial_segments (h : HasGromovProductBound X δ) {o x y p q : X}
    (hp : dist o p + dist p x = dist o x) (hq : dist o q + dist q y = dist o y)
    (he : dist o p = dist o q) (ht : dist o p ≤ gromovProduct o x y) :
    dist p q ≤ 4 * δ := by
  have hpx : dist o p ≤ gromovProduct o p x := by rw [gromovProduct_eq]; linarith
  have hyq : dist o p ≤ gromovProduct o y q := by
    rw [gromovProduct_eq, dist_comm y q]
    linarith
  have hd := h.chain hpx ht hyq
  rw [gromovProduct_eq] at hd
  linarith

/-- Distances on the source may exceed the image distances by at most C.
This one-sided error adds at most C to the Gromov product bound. -/
theorem of_dist_le_add (h : HasGromovProductBound Y δ) {C : ℝ} (f : X → Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hc : ∀ x y, dist x y ≤ dist (f x) (f y) + C) :
    HasGromovProductBound X (δ + C) := by
  apply hasGromovProductBound_iff_four_point.mpr
  intro o x y z
  have hb := hasGromovProductBound_iff_four_point.mp h (f o) (f x) (f y) (f z)
  have hm := max_le_max (add_le_add (hf o x) (hf y z)) (add_le_add (hf o z) (hf x y))
  linarith only [hb, hm, hc o y, hc x z]

end HasGromovProductBound

end Metric
