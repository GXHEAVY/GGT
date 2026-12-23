/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.IntegerAction
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The optimal step bound for visiting a ray

**Source.** Brandon Seward, [Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7).
Our example uses Mathlib's integer enumeration of the natural numbers.
Even vertices go in one direction and odd vertices in the other.
-/

public section

namespace RayEnumeration

open Equiv Metric

theorem step_le_two (n : ℤ) : dist (intEquivNat n) (intEquivNat (n + 1)) ≤ 2 := by
  rw [Nat.dist_eq, abs_le]
  cases n with
  | ofNat k =>
    change -(2 : ℝ) ≤ ↑(2 * k) - (↑(2 * (k + 1)) : ℝ) ∧
      (↑(2 * k) : ℝ) - (↑(2 * (k + 1)) : ℝ) ≤ 2
    push_cast
    constructor <;> linarith
  | negSucc k =>
    cases k with
    | zero =>
      change -(2 : ℝ) ≤ (↑(1 : ℕ) : ℝ) - ↑(0 : ℕ) ∧
        (↑(1 : ℕ) : ℝ) - ↑(0 : ℕ) ≤ 2
      norm_num
    | succ k =>
      change -(2 : ℝ) ≤ ↑(2 * (k + 1) + 1) - (↑(2 * k + 1) : ℝ) ∧
        (↑(2 * (k + 1) + 1) : ℝ) - (↑(2 * k + 1) : ℝ) ≤ 2
      push_cast
      constructor <;> linarith

theorem hasTransitiveIntAction : HasTransitiveIntAction ℕ := by
  apply hasTransitiveIntAction_iff.mpr
  exact ⟨intEquivNat, 2, by simpa using step_le_two⟩

/-- Both neighbours of zero would have to be one. -/
theorem no_unit_step (e : ℤ ≃ ℕ) : ¬ ∀ n, dist (e n) (e (n + 1)) ≤ 1 := by
  intro h
  obtain ⟨k, hk⟩ := e.surjective 0
  have hp := h (k - 1)
  have hn := h k
  rw [sub_add_cancel, hk, Nat.dist_eq] at hp
  rw [hk, dist_comm, Nat.dist_eq] at hn
  simp only [Nat.cast_zero, sub_zero, Nat.abs_cast] at hp hn
  have hp' : e (k - 1) ≤ 1 := by exact_mod_cast hp
  have hn' : e (k + 1) ≤ 1 := by exact_mod_cast hn
  have h₁ := e.injective.ne (show k - 1 ≠ k by omega)
  have h₂ := e.injective.ne (show k + 1 ≠ k by omega)
  have h₃ := e.injective.ne (show k - 1 ≠ k + 1 by omega)
  omega

end RayEnumeration
