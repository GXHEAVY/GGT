/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Lattice
public import GGT.Metric.FourPoint
import Mathlib.Tactic.Linarith

/-!
# Large diamonds in the integer lattice

**Source.** Löh, *Geometric Group Theory*,
[§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=175).
We test the four-point condition directly for simultaneous unit steps in rank at least two.
-/

public section

namespace IntLattice

open Multiplicative Metric

variable {d : ℕ}

private def axis (i : Fin d) (a : ℤ) : Lattice d :=
  ofAdd fun j ↦ if j = i then a else 0

private theorem opposite (i : Fin d) (n : ℕ) :
    2 * n ≤ (cube d).wordLength ((axis i n)⁻¹ * axis i (-n)) := by
  have h := (cube_wordLength_le_iff ((axis i n)⁻¹ * axis i (-n)) _).mp le_rfl i
  change -(_ : ℤ) ≤ -(if i = i then (n : ℤ) else 0) + (if i = i then -(n : ℤ) else 0) ∧ _ at h
  simp only [ite_true] at h
  omega

private theorem across {i j : Fin d} (h : i ≠ j) (n : ℕ) {a b : ℤ}
    (ha : -(n : ℤ) ≤ a ∧ a ≤ n) (hb : -(n : ℤ) ≤ b ∧ b ≤ n) :
    (cube d).wordLength ((axis i a)⁻¹ * axis j b) ≤ n := by
  rw [cube_wordLength_le_iff]
  intro k
  change -(n : ℤ) ≤ -(if k = i then a else 0) + (if k = j then b else 0) ∧
    -(if k = i then a else 0) + (if k = j then b else 0) ≤ n
  split_ifs <;> omega

/-- There is no uniform Gromov product error for the cube metric in rank at least two. -/
theorem cube_not_hyperbolic (hd : 2 ≤ d) (δ : ℝ) :
    let : PseudoMetricSpace (Lattice d) := (cube d).normedGroup.toPseudoMetricSpace
    ∃ o x y z : Lattice d,
      gromovProduct o x z < min (gromovProduct o x y) (gromovProduct o y z) - δ := by
  let : PseudoMetricSpace (Lattice d) := (cube d).normedGroup.toPseudoMetricSpace
  let : Dist (Lattice d) := (cube d).normedGroup.toDist
  obtain ⟨n, hn⟩ := exists_nat_gt δ
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  refine ⟨axis i n, axis j n, axis i (-n), axis j (-n), ?_⟩
  rw [← not_le, gromovProduct_min_iff_four_point]
  have lo (k : Fin d) : 2 * (n : ℝ) ≤ dist (axis k n) (axis k (-n)) := by
    change 2 * (n : ℝ) ≤ ((cube d).wordLength ((axis k n)⁻¹ * axis k (-n)) : ℝ)
    exact_mod_cast opposite k n
  have hi (a b : ℤ) (ha : -(n : ℤ) ≤ a ∧ a ≤ n) (hb : -(n : ℤ) ≤ b ∧ b ≤ n) :
      dist (axis i a) (axis j b) ≤ (n : ℝ) := by
    change ((cube d).wordLength ((axis i a)⁻¹ * axis j b) : ℝ) ≤ n
    exact_mod_cast across hij n ha hb
  rw [dist_comm (axis j n) (axis i (-n))]
  have hp : -(n : ℤ) ≤ n ∧ (n : ℤ) ≤ n := by omega
  have hm : -(n : ℤ) ≤ -n ∧ -(n : ℤ) ≤ n := by omega
  have h := max_le (add_le_add (hi _ _ hp hp) (hi _ _ hm hm))
    (add_le_add (hi _ _ hp hm) (hi _ _ hm hp))
  linarith [lo i, lo j]

end IntLattice
