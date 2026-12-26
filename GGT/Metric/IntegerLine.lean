/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometry
public import Mathlib.Topology.Instances.Int

/-!
# A bounded-step obstruction for the integer line

**Source.** Clara Löh and M. Uschold,
[sheet 6, exercise 3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=219)
asks about the integer cubes. We give a general test using partitions of the target.
-/

public section

namespace Metric

variable {Y : Type*} [PseudoMetricSpace Y] {f : ℤ → Y}

/-- In a space quasi-isometric to the integers, a predicate constant on all pairs
at distance at most a fixed scale must be constant everywhere. -/
theorem QuasiIsometry.integer_line_steps (h : QuasiIsometry f) :
    ∃ R : ℝ, ∀ p : Y → Prop, (∀ x y, dist x y ≤ R → (p x ↔ p y)) →
      ∀ x y, p x ↔ p y := by
  obtain ⟨⟨A, B, _, _, hd⟩, r, _, hs⟩ := h
  refine ⟨max (A + B) r, fun p hp ↦ ?_⟩
  have step (i : ℤ) : p (f i) ↔ p (f (i + 1)) := by
    apply hp
    refine (hd i (i + 1)).1.trans (le_trans ?_ (le_max_left _ _))
    simp [Int.dist_eq]
  have line (i : ℤ) : p (f 0) ↔ p (f i) := by
    induction i using Int.induction_on with
    | zero => exact Iff.rfl
    | succ i ih => exact ih.trans (step _)
    | pred i ih =>
      apply ih.trans
      simpa using (step (-(i : ℤ) - 1)).symm
  have all (y : Y) : p (f 0) ↔ p y := by
    obtain ⟨i, hi⟩ := hs y
    exact (line i).trans (hp _ _ (hi.trans (le_max_right _ _)))
  exact fun x y ↦ (all x).symm.trans (all y)

end Metric
