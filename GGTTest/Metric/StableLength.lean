/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Metric.StableLength
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Stable translation lengths along cyclic orbits

**Source.** Michigan Math 636,
[§22, Exercise 36](https://public.websites.umich.edu/~alexmw/Math636Notes.pdf#page=71)
asks for independence of the basepoint. We check a translation of the integer line
and the obstruction of finite order to a quasi-isometrically embedded orbit.
-/

open Multiplicative MulAction

example (x : Multiplicative ℤ) :
    stableLength (ofAdd (3 : ℤ)) x = 3 ∧
    Metric.QuasiIsometricEmbedding (fun n : ℤ ↦ ofAdd (3 : ℤ) ^ n • x) ∧
    stableLength ((ofAdd (3 : ℤ)) ^ (-2 : ℤ)) x = 6 := by
  suffices h : stableLength (ofAdd (3 : ℤ)) x = 3 by
    rw [← stableLength_pos_iff, stableLength_zpow, h]
    norm_num
  rw [stableLength_eq _ x 1]
  apply stableLength_eq_of_dist_pow_smul
  intro n
  rw [smul_eq_mul, mul_one, ← ofAdd_nsmul, nsmul_eq_mul]
  change dist (0 : ℤ) (↑n * 3) = _
  simp [Int.dist_eq, abs_mul]

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

example (g h : G) (x y : X) (n : ℕ) :
    stableLength (h * (g⁻¹ ^ n) * h⁻¹) x = n * stableLength g y := by
  rw [stableLength_conj, stableLength_pow, stableLength_inv, stableLength_eq g x y]

example (g : G) (x : X) (hg : IsOfFinOrder g) :
    ¬ Metric.QuasiIsometricEmbedding (fun n : ℤ ↦ g ^ n • x) := by
  rw [← stableLength_pos_iff, stableLength_eq_zero_of_isOfFinOrder g x hg]
  exact lt_irrefl _
