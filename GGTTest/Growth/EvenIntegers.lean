/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndexMetric
public import GGT.Growth.Integers

/-!
# Rewriting on the even integers

**Source.** [Schreier's lemma](https://planetmath.org/schreierslemma).
We take the right transversal consisting of zero and one for twice the integers.
-/

@[expose] public section

open Multiplicative Subgroup

namespace EvenIntegers

abbrev H := zpowers (ofAdd (2 : ℤ))
abbrev reps : Set (Multiplicative ℤ) := {1, ofAdd 1}

lemma transversal : IsComplement H reps := by
  rw [isComplement_iff_existsUnique_mul_inv_mem]
  intro g
  have hr : ofAdd (g.toAdd % 2) ∈ reps := by
    rcases show g.toAdd % 2 = 0 ∨ g.toAdd % 2 = 1 by omega with h | h
    · exact Or.inl (congrArg ofAdd h)
    · exact Or.inr (congrArg ofAdd h)
  refine ⟨⟨_, hr⟩, mem_zpowers_iff.mpr ⟨g.toAdd / 2, ?_⟩, ?_⟩
  · rw [← ofAdd_zsmul, zsmul_eq_mul]
    apply toAdd.injective
    change g.toAdd / 2 * 2 = g.toAdd + -(g.toAdd % 2)
    omega
  · rintro ⟨r, hr'⟩ h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    rw [← ofAdd_zsmul, zsmul_eq_mul] at hk
    apply Subtype.ext
    apply toAdd.injective
    have he : k * 2 = g.toAdd + -r.toAdd := congrArg toAdd hk
    change r.toAdd = g.toAdd % 2
    rcases (show r = 1 ∨ r = ofAdd 1 from hr') with rfl | rfl <;> simp_all <;> omega

theorem index_two : H.index = 2 := by
  rw [← transversal.ncard_right]
  exact Set.ncard_pair (by decide)

theorem wordGrowth_le (r : ℕ) : Int.unitStep.wordGrowth r ≤
    2 * (Int.unitStep.schreierGenerators transversal (Or.inl rfl)).wordGrowth r := by
  have : H.FiniteIndex := ⟨by rw [index_two]; decide⟩
  simpa only [index_two] using
    Int.unitStep.wordGrowth_le_index_mul_schreier transversal (Or.inl rfl) r

/-- The inclusion of the even integers with their subgroup word metric is coarsely onto. -/
theorem inclusion_quasiIsometry :
    (Int.unitStep.schreierGenerators transversal (Or.inl rfl)).IsQuasiIsometry
      Int.unitStep H.subtype := by
  have : H.FiniteIndex := ⟨by rw [index_two]; decide⟩
  have := transversal.finite_right.to_subtype
  have : H.subtype.range.FiniteIndex := by rw [H.range_subtype]; infer_instance
  exact Group.Generators.isQuasiIsometry_of_finiteIndex _ _ _ H.subtype_injective

end EvenIntegers
