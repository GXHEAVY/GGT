/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.RootGraphs
import Mathlib.Tactic.FinCases

/-!
# Counting a hexagonal sphere

**Sources.** Baake and Grimm,
[Figure 1 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=4)
give the A₂ graph and initial counts. The
[hexagonal distance formula](https://www.redblobgames.com/grids/hexagons/#distances)
uses cube coordinates, here x, −y and y−x. We prove the formula by induction
on the radius and count the six half-open sides.
-/

@[expose] public section

namespace Group.Generators

/-- Predecessors in the word ball, separating positive and negative steps. -/
theorem wordLength_le_succ_iff {G ι : Type*} [Group G] (P : Generators G ι) (g : G) (r : ℕ) :
    P.wordLength g ≤ r + 1 ↔ P.wordLength g ≤ r ∨
      ∃ i, P.wordLength (P.val i * g) ≤ r ∨ P.wordLength ((P.val i)⁻¹ * g) ≤ r := by
  have h := P.mem_schreierBall_succ (x := (1 : G)) (y := g) (r := r)
  simp only [mem_schreierBall_mul_iff, inv_one, mul_one, Prod.exists, Bool.exists_bool,
    wordProd_singleton, Bool.cond_false, Bool.cond_true, smul_eq_mul] at h
  rw [h]
  apply or_congr_right
  constructor
  · rintro ⟨x, hx, i, he | he⟩
    · exact ⟨i, .inl (by rw [← he, mul_inv_cancel_left]; exact hx)⟩
    · exact ⟨i, .inr (by rw [← he, inv_mul_cancel_left]; exact hx)⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨_, hi, i, .inl (inv_mul_cancel_left _ _)⟩
    · exact ⟨_, hi, i, .inr (mul_inv_cancel_left _ _)⟩

end Group.Generators

namespace RootGraph

open Multiplicative

theorem point_inj (x y u v : ℤ) : point x y = point u v ↔ x = u ∧ y = v := by
  simp [point]

private theorem point_mul (x y u v : ℤ) :
    point x y * point u v = point (x + u) (y + v) := rfl

private theorem point_inv (x y : ℤ) : (point x y)⁻¹ = point (-x) (-y) := rfl

/-- A₂ balls are intersections of three strips. -/
theorem a2_le (x y : ℤ) (n : ℕ) :
    a2.wordLength (point x y) ≤ n ↔
      x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ (x - y).natAbs ≤ n := by
  induction n generalizing x y with
  | zero =>
    rw [Nat.le_zero, Group.Generators.wordLength_eq_zero_iff,
      show (1 : Plane) = point 0 0 from rfl, point_inj]
    omega
  | succ n ih =>
    rw [Group.Generators.wordLength_le_succ_iff, ih]
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
      show a2.val 0 = point 1 0 from rfl, show a2.val 1 = point 0 1 from rfl,
      show a2.val 2 = point 1 1 from rfl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      point_inv, point_mul, ih]
    constructor
    · rintro (h | ((h | h) | (h | h) | (h | h))) <;> omega
    · intro h
      rcases lt_trichotomy x 0 with hx | hx | hx
      · by_cases hy : y < 0
        · right; right; right; left; omega
        · right; left; left; omega
      · rcases lt_trichotomy y 0 with hy | hy | hy
        · right; right; left; left; omega
        · left; omega
        · right; right; left; right; omega
      · by_cases hy : y > 0
        · right; right; right; right; omega
        · right; left; right; omega

theorem a2_length (x y : ℤ) :
    a2.wordLength (point x y) = max x.natAbs (max y.natAbs (x - y).natAbs) := by
  apply le_antisymm
  · rw [a2_le]; omega
  · have := (a2_le x y _).mp (le_refl _)
    omega

end RootGraph
