/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison of growth functions

**Source.** Clara Löh, *Geometric Group Theory*,
[Def. 5.2.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=137).
We compare natural-valued counts on integer radii and prove equivalence with
real affine bounds on their step extensions to nonnegative real radii.
-/

@[expose] public section

/-- The count `w` dominates `v` up to affine changes of radius and count. -/
def GrowthLE (v w : ℕ → ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ r, v r ≤ a * w (a * r + b) + b

/-- Mutual domination of growth functions. -/
def GrowthEquiv (v w : ℕ → ℕ) : Prop := GrowthLE v w ∧ GrowthLE w v

variable {u v w : ℕ → ℕ}

namespace GrowthLE

theorem refl (hv : Monotone v) : GrowthLE v v := by
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos, fun r ↦ ?_⟩
  simpa using (hv (Nat.le_succ r)).trans (Nat.le_succ _)

theorem of_bound (hw : Monotone w) {M A B : ℕ} (hA : 0 < A)
    (h : ∀ r, v r ≤ M * w (A * r + B)) : GrowthLE v w := by
  refine ⟨max M A, B + 1, hA.trans_le (le_max_right _ _), Nat.succ_pos _, fun r ↦ ?_⟩
  refine (h r).trans (le_trans ?_ (Nat.le_add_right _ _))
  exact Nat.mul_le_mul (le_max_left _ _) (hw
    (Nat.add_le_add (Nat.mul_le_mul_right r (le_max_right _ _)) (Nat.le_succ _)))

theorem trans (huv : GrowthLE u v) (hvw : GrowthLE v w) (hw : Monotone w) : GrowthLE u w := by
  obtain ⟨a, b, ha, hb, h⟩ := huv
  obtain ⟨c, d, hc, hd, k⟩ := hvw
  refine ⟨a * c, c * b + d + (a * d + b), by positivity, by positivity, fun r ↦ ?_⟩
  refine (h r).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left a (k _)) b).trans ?_)
  rw [Nat.mul_add a, ← Nat.mul_assoc, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hw (by nlinarith))) (Nat.le_add_left _ _)

/-- The continuous-radius version uses floor to extend the counting functions.
No continuity of those extensions is assumed. -/
theorem iff_real (hw : Monotone w) :
    GrowthLE v w ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ r : ℝ, 0 ≤ r →
      (v ⌊r⌋₊ : ℝ) ≤ a * (w ⌊a * r + b⌋₊ : ℝ) + b := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a, b, by positivity, by positivity, fun r hr ↦ ?_⟩
    have hm : a * ⌊r⌋₊ + b ≤ ⌊(a : ℝ) * r + b⌋₊ := by
      apply Nat.le_floor
      push_cast
      exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by positivity)) _
    exact_mod_cast (h ⌊r⌋₊).trans (Nat.add_le_add_right (Nat.mul_le_mul_left a (hw hm)) b)
  · rintro ⟨a, b, ha, hb, h⟩
    obtain ⟨A, hA⟩ := exists_nat_gt a
    obtain ⟨B, hB⟩ := exists_nat_gt b
    refine ⟨A, B, by exact_mod_cast ha.trans hA, by exact_mod_cast hb.trans hB, fun r ↦ ?_⟩
    have hm : ⌊a * r + b⌋₊ ≤ A * r + B := by
      apply Nat.floor_le_of_le
      push_cast
      gcongr
    have hr := h r (by positivity)
    rw [Nat.floor_natCast] at hr
    have ht : (v r : ℝ) ≤ (A : ℝ) * w (A * r + B) + B := by
      refine hr.trans ?_
      have := hw hm
      gcongr
    exact_mod_cast ht

/-- For positive monotone counts the additive errors can be absorbed, including at
radius zero. This form fits polynomial and subexponential growth estimates. -/
theorem exists_mul_bound (h : GrowthLE v w) (hw : Monotone w) (hp : ∀ n, 0 < w n) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ r, v r ≤ A * w (B * r) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨a + b + v 0, a + b, by positivity, by positivity, fun r ↦ ?_⟩
  by_cases hr : r = 0
  · subst r
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (hp _))
  · have hs : a * r + b ≤ (a + b) * r := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr)) _
    refine (h r).trans (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right (a + b) (v 0))))
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hw hs)) (Nat.le_mul_of_pos_right _ (hp _))

end GrowthLE

theorem GrowthEquiv.symm (h : GrowthEquiv v w) : GrowthEquiv w v := ⟨h.2, h.1⟩

theorem GrowthEquiv.trans (h : GrowthEquiv u v) (k : GrowthEquiv v w)
    (hu : Monotone u) (hw : Monotone w) : GrowthEquiv u w :=
  ⟨h.1.trans k.1 hw, k.2.trans h.2 hu⟩
