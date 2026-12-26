/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.FreeGroup.Nonamenable
public import GGT.FreeGroup.PingPong
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Linarith

/-!
# A free pair of integral shears

**Source.** Löh, *Geometric Group Theory*,
[Example 3.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=84)
uses cones in the real plane for the upper and lower shears of step two.
We use integral vectors, allow any two distinct coordinates and apply the
free subgroup obstruction to amenability.
-/

@[expose] public section

open scoped Pointwise
open MulAction

namespace Matrix.SpecialLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}

/-- The coefficient of a shear scales linearly with its exponent. -/
theorem transvection_int_zpow (hij : i ≠ j) (b n : ℤ) :
    transvection hij b ^ n = transvection hij (n * b) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add, zpow_one, ih, add_mul, one_mul, transvection_add]
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih, transvection_inv, sub_mul, one_mul, sub_eq_add_neg,
      transvection_add]

private theorem shear_dominates {x y n : ℤ} (h : |x| < |y|) (hn : n ≠ 0) :
    |y| < |x + n * 2 * y| := by
  have h₁ : 1 ≤ |n| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg y)
  have h₃ := abs_add_le (x + n * 2 * y) (-x)
  rw [add_comm x, add_assoc, add_neg_cancel, add_zero, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by decide : (0 : ℤ) < 2)] at h₃
  rw [add_comm x]
  linarith

private theorem shear_maps (hij : i ≠ j) (n : ℤ) (hn : n ≠ 0) :
    transvection hij (2 : ℤ) ^ n • {v : ι → ℤ | |v i| < |v j|} ⊆
      {v : ι → ℤ | |v j| < |v i|} := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [Set.mem_ofPred_eq, transvection_int_zpow, SpecialLinearGroup.smul_def,
    smul_eq_mulVec, transvection_coe, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply,
    Function.update_self, Function.update_of_ne hij.symm, Pi.zero_apply, add_zero]
  exact shear_dominates hv hn

/-- The two opposite shears with coefficient two. -/
def shearPair (hij : i ≠ j) : Bool → SpecialLinearGroup ι ℤ
  | false => transvection hij 2
  | true => transvection hij.symm 2

/-- The two shears freely generate a subgroup of rank two. -/
theorem shearPair_injective (hij : i ≠ j) :
    Function.Injective (FreeGroup.lift (shearPair hij)) := by
  let D : Bool → Set (ι → ℤ)
    | false => {v | |v j| < |v i|}
    | true => {v | |v i| < |v j|}
  apply FreeGroup.injective_lift_of_ping_pong_zpow _ D
  · rintro (_ | _)
    · exact ⟨Pi.single i 1, by simp [D, hij.symm]⟩
    · exact ⟨Pi.single j 1, by simp [D, hij]⟩
  · rintro (_ | _) (_ | _) h <;> try exact (h rfl).elim
    all_goals
      apply Set.disjoint_left.mpr
      simp only [D, Set.mem_ofPred_eq]
      exact fun _ h₁ h₂ ↦ lt_asymm h₁ h₂
  · rintro (_ | _) (_ | _) h <;> try exact (h rfl).elim
    · exact shear_maps hij
    · exact shear_maps hij.symm

/-- The rank-two free subgroup rules out an invariant probability on SL₂(ℤ). -/
theorem sl2Int_not_hasInvariantProbability :
    ¬ HasInvariantProbability (SpecialLinearGroup (Fin 2) ℤ) (SpecialLinearGroup (Fin 2) ℤ) :=
  fun h ↦ FreeGroup.not_injective_of_amenable h _
    (shearPair_injective (by decide : (0 : Fin 2) ≠ 1))

end Matrix.SpecialLinearGroup
