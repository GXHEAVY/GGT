/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.ChangeGenerators
public import Mathlib.Algebra.Group.Action.TypeTags

/-!
# Growth on the integer line

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 4.2.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
compares word metrics. Our example compares the counts for generators `1` and `1, 2`.
The multiplicative type tag lets us use translation as a left action on the integers.
-/

@[expose] public section

open Multiplicative Set Filter

namespace Int

/-- The single generator `1` of the additive integers, written multiplicatively. -/
def unitStep : Group.Generators (Multiplicative ℤ) Unit where
  val _ := ofAdd 1
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨z, rfl⟩ := ofAdd.surjective g
    have h : ofAdd (1 : ℤ) ∈ Subgroup.closure (range (fun _ : Unit ↦ ofAdd (1 : ℤ))) :=
      Subgroup.subset_closure ⟨(), rfl⟩
    simpa [← ofAdd_zsmul, zsmul_eq_mul] using Subgroup.zpow_mem _ h z

/-- Allowing either direction of the unit step gives exactly the interval `[-r,r]`. -/
theorem unitStep_schreierBall (r : ℕ) :
    unitStep.schreierBall (0 : ℤ) r = Icc (-(r : ℤ)) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    ext z
    rw [Group.Generators.mem_schreierBall_succ, ih]
    simp only [mem_Icc, Prod.exists, Bool.exists_bool, Group.Generators.wordProd_singleton]
    change (-↑r ≤ z ∧ z ≤ ↑r) ∨
      (∃ y : ℤ, (-↑r ≤ y ∧ y ≤ ↑r) ∧ ∃ _ : Unit, -1 + y = z ∨ 1 + y = z) ↔ _
    constructor
    · rintro (hz | ⟨y, hy, _, h⟩) <;> omega
    · intro hz
      by_cases h : -↑r ≤ z ∧ z ≤ ↑r
      · exact .inl h
      · right
        by_cases hneg : z < 0
        · exact ⟨z + 1, by omega, (), .inl (by omega)⟩
        · exact ⟨z - 1, by omega, (), .inr (by omega)⟩

theorem ncard_unitStep_schreierBall (r : ℕ) :
    (unitStep.schreierBall (0 : ℤ) r).ncard = 2 * r + 1 := by
  rw [unitStep_schreierBall, ← Finset.coe_Icc, ncard_coe_finset, card_Icc]
  omega

/-- Linear growth supplies the input to the general subexponential growth theorem. -/
theorem unitStep_subexponential :
    HasSubexponentialGrowth (fun n ↦ (unitStep.schreierBall (0 : ℤ) n).ncard) := by
  apply HasSubexponentialGrowth.of_polynomial_bound 3 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ncard_unitStep_schreierBall, pow_one]
  omega

/-- Every finite generating family gives subexponential growth at zero. -/
theorem subexponential_schreierBall {ι : Type*} [Finite ι]
    (P : Group.Generators (Multiplicative ℤ) ι) :
    HasSubexponentialGrowth (fun n ↦ (P.schreierBall (0 : ℤ) n).ncard) :=
  (unitStep.subexponential_schreierBall_iff P (0 : ℤ)).mp unitStep_subexponential

/-- Allow a double step as well as a unit step. -/
def oneTwoSteps : Group.Generators (Multiplicative ℤ) Bool where
  val b := ofAdd (bif b then 2 else 1)
  closure_eq_top := by
    apply top_unique
    rw [← unitStep.closure_eq_top]
    apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨false, rfl⟩

/-- The extra generator doubles the radius of the interval. -/
theorem oneTwoSteps_schreierBall (r : ℕ) :
    oneTwoSteps.schreierBall (0 : ℤ) r = Icc (-(2 * (r : ℤ))) (2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    ext z
    rw [Group.Generators.mem_schreierBall_succ, ih]
    simp only [mem_Icc, Prod.exists, Bool.exists_bool, Group.Generators.wordProd_singleton]
    change (-(2 * ↑r) ≤ z ∧ z ≤ 2 * ↑r) ∨
      (∃ y : ℤ, (-(2 * ↑r) ≤ y ∧ y ≤ 2 * ↑r) ∧
        ((-1 + y = z ∨ 1 + y = z) ∨ (-2 + y = z ∨ 2 + y = z))) ↔ _
    constructor
    · rintro (hz | ⟨y, hy, h⟩) <;> omega
    · intro hz
      by_cases h : -(2 * ↑r) ≤ z ∧ z ≤ 2 * ↑r
      · exact .inl h
      · right
        by_cases hneg : z < 0
        · exact ⟨-(2 * (r : ℤ)), by omega, by omega⟩
        · exact ⟨2 * (r : ℤ), by omega, by omega⟩

theorem ncard_oneTwoSteps_schreierBall (r : ℕ) :
    (oneTwoSteps.schreierBall (0 : ℤ) r).ncard = 4 * r + 1 := by
  rw [oneTwoSteps_schreierBall, ← Finset.coe_Icc, ncard_coe_finset, card_Icc]
  omega

end Int
