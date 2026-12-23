/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Integers
public import GGT.Metric.DeadEnd

/-!
# Integer steps of sizes two and three

**Source.** Zoran Šunić, [*Frobenius problem and dead ends in integers*,
Theorem 2(ii)](https://arxiv.org/pdf/math/0612271#page=3), for a = 3 and b = 2.
We compute the entire word metric and the exact escape distance at each dead end.
-/

@[expose] public section

open Multiplicative Set Group.Generators

namespace Int

def twoThreeSteps : Group.Generators (Multiplicative ℤ) Bool where
  val b := ofAdd (bif b then 3 else 2)
  closure_eq_top := by
    apply top_unique
    rw [← unitStep.closure_eq_top, Subgroup.closure_le]
    rintro _ ⟨_, rfl⟩
    have he : unitStep.val () = ofAdd (3 : ℤ) * (ofAdd (2 : ℤ))⁻¹ := rfl
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨true, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨false, rfl⟩))

namespace twoThreeSteps

/-- Starting at radius two, every ball fills its whole interval. -/
theorem mem_ball (z : ℤ) (r : ℕ) :
    z ∈ twoThreeSteps.schreierBall (0 : ℤ) r ↔
      z.natAbs ≤ 3 * r ∧ (z.natAbs = 1 → 2 ≤ r) := by
  induction r generalizing z with
  | zero => simp; omega
  | succ r ih =>
    simp only [mem_schreierBall_succ, ih, Prod.exists, Bool.exists_bool, wordProd_singleton]
    change (_ ∧ _) ∨ (∃ y : ℤ, (_ ∧ _) ∧
      ((-2 + y = z ∨ 2 + y = z) ∨ (-3 + y = z ∨ 3 + y = z))) ↔ _
    constructor
    · rintro (hz | ⟨y, hy, h⟩) <;> omega
    · intro hz
      by_cases h : z.natAbs ≤ 3 * r ∧ (z.natAbs = 1 → 2 ≤ r)
      · exact .inl h
      right
      by_cases hp : 0 < z
      · by_cases he : z = 2 ∨ z = 4
        · exact ⟨z - 2, by omega, by omega⟩
        exact ⟨z - 3, by omega, by omega⟩
      by_cases he : z = -2 ∨ z = -4
      · exact ⟨z + 2, by omega, by omega⟩
      exact ⟨z + 3, by omega, by omega⟩

def cost (z : ℤ) : ℕ := if z.natAbs = 1 then 2 else (z.natAbs + 2) / 3

theorem wordLength_eq (z : ℤ) : twoThreeSteps.wordLength (ofAdd z) = cost z := by
  apply eq_of_forall_ge_iff
  intro r
  rw [← show z ∈ twoThreeSteps.schreierBall (0 : ℤ) r ↔
      twoThreeSteps.wordLength (ofAdd z) ≤ r by
    rw [mem_schreierBall_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩
      change twoThreeSteps.wordLength (ofAdd (g.toAdd + 0)) ≤ r
      simpa using hg
    · exact fun h ↦ ⟨_, h, by simp⟩, mem_ball]
  unfold cost
  split <;> omega

theorem isDeadEnd_iff (z : ℤ) :
    twoThreeSteps.IsDeadEnd (ofAdd z) ↔ z.natAbs = 1 := by
  constructor
  · intro h
    have hp := h (ofAdd (3 : ℤ)) (by rw [wordLength_eq]; decide)
    have hn := h (ofAdd (-3 : ℤ)) (by rw [wordLength_eq]; decide)
    rw [← ofAdd_add, wordLength_eq, wordLength_eq] at hp hn
    unfold cost at *
    split_ifs at * <;> omega
  · intro hz g hg
    obtain ⟨y, rfl⟩ := ofAdd.surjective g
    rw [wordLength_eq] at hg
    rw [← ofAdd_add, wordLength_eq, wordLength_eq]
    unfold cost at *
    split_ifs at * <;> omega

theorem escapeDepth_two {z : ℤ} (h : z.natAbs = 1) :
    twoThreeSteps.HasEscapeDepth (ofAdd z) 2 := by
  refine ⟨fun g hg ↦ (isDeadEnd_iff z).mpr h g (by omega), ofAdd (6 * z), ?_, ?_⟩
  · rw [wordLength_eq]
    unfold cost
    split <;> omega
  · rw [← ofAdd_add, wordLength_eq, wordLength_eq]
    unfold cost
    split_ifs <;> omega

end twoThreeSteps

end Int
