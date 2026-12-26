/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Manifold.HyperbolicSpace
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Exponential packings in hyperbolic space

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145)
uses exponential volume growth. In dimensions at least two we obtain
the lower bound from a row of points at height one.
-/

@[expose] public section

noncomputable section

open Real

namespace Metric.HalfSpace

variable (d : ℕ)

/-- The first horizontal coordinate at unit height. -/
def row (s : ℝ) : HalfSpace (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨PiLp.single 2 0 s, 1, one_pos⟩

theorem cosh_row (s t : ℝ) :
    cosh (dist (row d s) (row d t)) = ((s - t) ^ 2 + 2) / 2 := by
  rw [cosh_dist]
  simp [row, Real.dist_eq, sq_abs]
  ring

theorem row_far {R K : ℝ} (hr : 0 ≤ R) (h : 2 * cosh R < K ^ 2)
    {i j : ℕ} (hij : i < j) : R < dist (row d (i * K)) (row d (j * K)) := by
  apply (cosh_strictMonoOn.lt_iff_lt hr dist_nonneg).mp
  rw [cosh_row, ← sub_mul, mul_pow]
  have ht : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hs : (1 : ℝ) ≤ ((i : ℝ) - j) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg K)]

theorem row_near {r K s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s ≤ exp r * K) :
    dist (row d s) (row d 0) ≤ 2 * r + (K ^ 2 + 2) := by
  apply (cosh_strictMonoOn.le_iff_le dist_nonneg (by positivity :
    0 ≤ 2 * r + (K ^ 2 + 2))).mp
  rw [cosh_row, sub_zero, cosh_eq, exp_add, two_mul, exp_add]
  have hu := pow_le_pow_left₀ hs ht 2
  rw [mul_pow] at hu
  have he : 1 ≤ exp r := one_le_exp_iff.mpr hr
  have hb : K ^ 2 + 2 ≤ exp (K ^ 2 + 2) := by linarith [add_one_le_exp (K ^ 2 + 2)]
  nlinarith only [hu, mul_le_mul_of_nonneg_left hb (sq_nonneg (exp r)),
    one_le_pow₀ he (n := 2), exp_pos (-(r + r + (K ^ 2 + 2)))]

/-- One more than the integer part of exp r points at any prescribed separation. -/
theorem packing {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ o : HyperbolicSpace (d + 2), ∀ r : ℝ, 0 ≤ r →
      ∃ p : Fin (⌊exp r⌋₊ + 1) → HyperbolicSpace (d + 2),
        (∀ i, dist (p i) o ≤ 2 * r + C) ∧ ∀ i j, i < j → R < dist (p i) (p j) := by
  let K := 2 * cosh R + 1
  have hk : 0 ≤ K := by unfold K; linarith [cosh_pos R]
  have hs : 2 * cosh R < K ^ 2 := by unfold K; nlinarith [cosh_pos R]
  refine ⟨K ^ 2 + 2, by positivity, row d 0, fun r ht ↦
    ⟨fun i ↦ row d (i.val * K), fun i ↦ ?_, fun i j hij ↦ row_far d hr hs hij⟩⟩
  exact row_near d ht (by positivity)
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans
      (Nat.floor_le (exp_pos r).le)) hk)

end Metric.HalfSpace
