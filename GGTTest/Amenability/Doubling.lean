/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Ends
public import GGT.FreeGroup.Ends
public import GGT.FreeGroup.Nonamenable

/-!
# The rank-two free group and its product with the integers

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19).
Test a displacement bound in the standard basis and the necessity of the
multiple-ends assumption for detecting nonamenability by end count.
-/

@[expose] public section

namespace DoublingChecks

open SimpleGraph MulAction FreeGroup

abbrev F := FreeGroup (Fin 2)
abbrev Z := Multiplicative ℤ

example {α : Type*} [Finite α] (hα : 2 ≤ Nat.card α) :
    ∃ f : Bool × FreeGroup α ≃ FreeGroup α, ∀ p,
      (mulCayley (Set.range (standardGenerators α).val)).dist p.2 (f p) ≤ 1 := by
  let P := standardGenerators α
  let := P.mulCayley_locallyFinite
  refine (P.mulCayley_connected.doublesAt_iff 1).mp
    (P.mulCayley_connected.doublesAt_of_expansion (by decide : 0 < 1) ?_)
  intro s
  have h := FreeGroup.mul_ncard_le_externalBoundary s.finite_toSet
  rw [Set.ncard_coe_finset] at h
  rw [Nat.mul_one]
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * Nat.card α - 2)).trans h

example {ι : Type*} [Finite ι] (P : Group.Generators F ι) : ¬ HasInvariantProbability F F := by
  have := FreeGroup.uncountable_ends_of_generators (α := Fin 2) (by simp) P
  exact P.not_amenable_of_infinite_ends

example {ι : Type*} [Finite ι] (P : Group.Generators (F × Z) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 ∧
      ¬ HasInvariantProbability (F × Z) (F × Z) := by
  have := FreeGroup.uncountable_ends (α := Fin 2) (by simp)
  obtain ⟨e⟩ := (inferInstance : Nonempty (mulCayley (Set.range (of (α := Fin 2)))).end)
  have : Infinite F :=
    Set.infinite_univ_iff.mp ((end_component_infinite e ∅).mono (Set.subset_univ _))
  refine ⟨P.card_ends_prod, fun h ↦ FreeGroup.not_hasInvariantProbability (Fin 2) ?_⟩
  exact h.of_injective (MonoidHom.inl F Z) (fun _ _ he ↦ congrArg Prod.fst he)

end DoublingChecks
