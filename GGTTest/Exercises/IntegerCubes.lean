/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.IntegerLine
import Mathlib.Tactic.Linarith

/-!
# Integer cubes with the metric inherited from the real line

**Source.** Clara Löh and M. Uschold,
[sheet 6, exercise 3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=219).
For every step bound a gap separates the cubes into two nonempty parts.
-/

public section

namespace IntegerCubes

open Metric

/-- The subtype metric is the restriction of the real metric. -/
abbrev Cubes := Set.range (fun n : ℤ ↦ (n : ℝ) ^ 3)

theorem not_quasiIsometric : ¬ ∃ f : ℤ → Cubes, QuasiIsometry f := by
  rintro ⟨f, hf⟩
  obtain ⟨R, h⟩ := hf.integer_line_steps
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have gap : (n : ℝ) ^ 3 + R < (n + 1 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  let p (x : Cubes) := x.val ≤ (n : ℝ) ^ 3
  have step (x y : Cubes) (hd : dist x y ≤ R) (hx : p x) : p y := by
    obtain ⟨m, hm⟩ := y.property
    have hodd : Odd 3 := ⟨1, rfl⟩
    change (m : ℝ) ^ 3 = y.val at hm
    rcases le_or_gt m (n : ℤ) with hmn | hmn
    · exact hm.symm.trans_le (hodd.pow_le_pow.mpr (by exact_mod_cast hmn))
    have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hmn
    have hy := (hodd.pow_le_pow.mpr hle).trans_eq hm
    rw [Subtype.dist_eq, Real.dist_eq, abs_le] at hd
    unfold p at hx
    exfalso
    linarith
  have hall := h p fun x y hxy ↦ ⟨step x y hxy, step y x ((dist_comm _ _).trans_le hxy)⟩
  let cube (m : ℤ) : Cubes := ⟨_, Set.mem_range_self m⟩
  have hle := (hall (cube n) (cube (n + 1))).mp (by simp [p, cube])
  have hlt : (n : ℝ) ^ 3 < (n + 1 : ℝ) ^ 3 :=
    (show Odd 3 from ⟨1, rfl⟩).strictMono_pow (lt_add_one _)
  exact hlt.not_ge (by simpa [p, cube] using hle)

end IntegerCubes
