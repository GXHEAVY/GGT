/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.PlaneFilling
public import GGT.Examples.Heisenberg
public import GGT.Presentation.Central
public import GGT.Presentation.DehnFunction
import Mathlib.Tactic.Linarith

/-!
# Rectangles and the quadratic lower bound for the plane

**Sources.** Riley,
[Proposition 2.11](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7)
and *The Dehn function of Baumslag's metabelian group*,
[§2](https://pi.math.cornell.edu/~riley/papers/Baumslag_Dehn_function/Baumslag_Dehn_function.pdf#page=3).
Use the Heisenberg group to measure the central exponent of the lifted word.
-/

@[expose] public section

namespace SquareLattice

open Group FreeGroup
open scoped commutatorElement

def toHeisenberg : FreeGroup Axis →* IntegralHeisenberg :=
  FreeGroup.lift (Sum.elim (fun _ ↦ IntegralHeisenberg.a) (fun _ ↦ IntegralHeisenberg.b))

theorem toHeisenberg_a : toHeisenberg a = IntegralHeisenberg.a := by
  simp [toHeisenberg, a]

theorem toHeisenberg_b : toHeisenberg b = IntegralHeisenberg.b := by
  simp [toHeisenberg, b]

/-- The exponent of a null word in the central extension bounds its filling area. -/
theorem area_ge {x : FreeGroup Axis} {n : ℕ} {k : ℤ} (h : HasAreaLE relations x n)
    (he : toHeisenberg x = IntegralHeisenberg.c ^ k) : k.natAbs ≤ n := by
  apply h.central_lower_bound toHeisenberg IntegralHeisenberg.c _ _ _ he
  · exact fun g ↦ (IntegralHeisenberg.central_commute 1 (toHeisenberg g)).symm
  · rintro r (hr : r = ⁅a, b⁆)
    refine ⟨1, le_rfl, ?_⟩
    rw [hr, map_commutatorElement, toHeisenberg_a, toHeisenberg_b,
      IntegralHeisenberg.commutator_ab, zpow_one]
  · intro i j hij
    simp only [IntegralHeisenberg.c_zpow] at hij
    exact Multiplicative.ofAdd.injective (IntegralHeisenberg.central_injective hij)

/-- Signed rectangles have area exactly the absolute product of their sides. -/
theorem rectangle_area_iff (i j : ℤ) (n : ℕ) :
    HasAreaLE relations ⁅a ^ i, b ^ j⁆ n ↔ i.natAbs * j.natAbs ≤ n := by
  constructor
  · intro h
    rw [← Int.natAbs_mul]
    apply area_ge h
    rw [map_commutatorElement, _root_.map_zpow, _root_.map_zpow, toHeisenberg_a,
      toHeisenberg_b, IntegralHeisenberg.rectangle, IntegralHeisenberg.c_zpow]
  · intro h
    have he : HasAreaLE relations ⁅a, b⁆ 1 := .relator rfl
    exact (he.rectangle i j).mono (by simpa)

def rectangle (i j : ℕ) : Word :=
  let u := List.replicate i (Sum.inl (), true)
  let v := List.replicate j (Sum.inr (), true)
  u ++ v ++ invRev u ++ invRev v

theorem rectangle_length (i j : ℕ) : (rectangle i j).length = 2 * (i + j) := by
  simp [rectangle, invRev_length]
  omega

private theorem mk_steps (k : ℕ) (x : Axis) :
    mk (List.replicate k (x, true)) = of x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, pow_succ', ← ih, ← mk_eq_of, mul_mk]
    rfl

theorem mk_rectangle (i j : ℕ) : mk (rectangle i j) = ⁅a ^ i, b ^ j⁆ := by
  simp only [rectangle, ← mul_mk, ← inv_mk, mk_steps, commutatorElement_def, a, b]

theorem rectangle_null (i j : ℕ) : axes.wordProd (rectangle i j) = 1 := by
  rw [Generators.wordProd, mk_rectangle, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem rectangle_word_area_iff (i j n : ℕ) :
    HasAreaLE relations (mk (rectangle i j)) n ↔ i * j ≤ n := by
  rw [mk_rectangle]
  simpa using rectangle_area_iff i j n

private theorem rounded_area {n l m : ℕ} (hl : l ≤ n) (he : Even l) (hm : 16 * m ≤ l ^ 2) :
    m ≤ n / 4 * ((n + 2) / 4) := by
  obtain ⟨t, ht⟩ := he
  by_cases hs : (n + 2) / 4 = n / 4
  · rw [hs]
    have hu : l ≤ 4 * (n / 4) := by omega
    nlinarith only [hm, Nat.mul_le_mul hu hu]
  · have hs' : (n + 2) / 4 = n / 4 + 1 := by omega
    rw [hs']
    have hu : l ≤ 4 * (n / 4) + 2 := by omega
    nlinarith only [hm, Nat.mul_le_mul hu hu]

/-- With an integer length budget n, a rectangle with sides as equal as
possible attains the maximum filling area. -/
theorem dehnFunction_eq (n : ℕ) :
    presentation.dehnFunction n = n / 4 * ((n + 2) / 4) := by
  apply le_antisymm
  · refine presentation.dehnFunction_le_iff.mpr fun w hw he ↦ ?_
    obtain ⟨m, hf, hm⟩ := area_le w he
    exact hf.mono (rounded_area hw (even_length_of_null w he) hm)
  · apply (rectangle_word_area_iff _ _ _).mp
    apply presentation.area_le_dehnFunction _ (rectangle_null _ _)
    rw [rectangle_length]
    omega

theorem not_linear (C : ℕ) : ¬presentation.HasLinearFilling C := by
  intro h
  have he := (rectangle_word_area_iff _ _ _).mp (h _ (rectangle_null (4 * C + 1) (4 * C + 1)))
  rw [rectangle_length] at he
  nlinarith

end SquareLattice
