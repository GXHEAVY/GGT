/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometry
public import Mathlib.Topology.Instances.Int
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Multiplication by two on the integers

**Source.** Kevin Whyte, [discussion after Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
This quasi-isometry is at unbounded distance from every bijection.
-/

public section

namespace Int

/-- The image consists of the even integers, and each odd integer is one unit away. -/
theorem quasiIsometry_two_mul : Metric.QuasiIsometry (fun n : ℤ ↦ 2 * n) := by
  refine ⟨⟨2, 0, by norm_num, le_rfl, fun x y ↦ ?_⟩, 1, zero_le_one, fun y ↦ ⟨y / 2, ?_⟩⟩
  · have h : dist (2 * x) (2 * y) = 2 * dist x y := by
      rw [Int.dist_eq, Int.dist_eq, Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
        ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h]
    constructor <;> linarith [dist_nonneg (x := x) (y := y)]
  · rw [Int.dist_eq']
    have h : |2 * (y / 2) - y| ≤ (1 : ℤ) := abs_le.mpr (by omega)
    exact_mod_cast h

/-- The preimages of a long interval would have to fit inside a shorter interval. -/
theorem not_bounded_dist_two_mul (e : ℤ ≃ ℤ) (r : ℝ) :
    ¬ ∀ n, dist (2 * n) (e n) ≤ r := by
  intro h
  obtain ⟨N, hn⟩ := exists_nat_gt (max r 0)
  have hp : (0 : ℝ) < N := (le_max_right _ _).trans_lt hn
  have hp' : (0 : ℤ) < N := by exact_mod_cast hp
  have hsub : (Finset.Icc (-4 * (N : ℤ)) (4 * N)).image e.symm ⊆
      Finset.Icc (-3 * (N : ℤ)) (3 * N) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hd := (h (e.symm y)).trans ((le_max_left _ _).trans hn.le)
    rw [e.apply_symm_apply, Int.dist_eq'] at hd
    have hw : |2 * e.symm y - y| ≤ (N : ℤ) := by exact_mod_cast hd
    rw [abs_le] at hw
    rw [Finset.mem_Icc] at hy ⊢
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ e.symm.injective, Int.card_Icc, Int.card_Icc] at hle
  omega

end Int
