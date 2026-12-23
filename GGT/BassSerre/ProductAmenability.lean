/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Amenable
public import GGT.BassSerre.ProductIndex

/-!
# Amenability criteria in terms of the original factors

**Source.** *Groups acting on trees*,
[Theorems 4.3 and 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
The indices in the coset tree agree with the indices in the factors
when both attaching maps are injective.
-/

public section

open MulAction Subgroup

namespace BassSerre.Amalgam

open Monoid Monoid.PushoutI

variable {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H]
    (φ : ∀ i, H →* F i) (hi : ∀ i, Function.Injective (φ i))

include hi

/-- This includes a surjective attaching map, where the other factor is the whole group. -/
theorem amenable_iff :
    HasInvariantProbability (PushoutI φ) (PushoutI φ) ↔
      HasInvariantProbability (F false) (F false) ∧ HasInvariantProbability (F true) (F true) ∧
      ((φ false).range.index = 1 ∨ (φ true).range.index = 1 ∨
        (φ false).range.index = 2 ∧ (φ true).range.index = 2) := by
  rw [BassSerre.amenable_iff _ _ (sup_eq_top φ) (isTree φ),
    factor_relIndex φ hi (by decide : false ≠ true),
    factor_relIndex φ hi (by decide : true ≠ false), factor, factor,
    HasInvariantProbability.range_iff (of_injective hi false),
    HasInvariantProbability.range_iff (of_injective hi true)]

end BassSerre.Amalgam

namespace BassSerre.FreeProduct

open Monoid.Coprod

variable (A B : Type*) [Group A] [Group B]

/-- For nontrivial factors only the infinite dihedral case is amenable. -/
theorem amenable_iff [Nontrivial A] [Nontrivial B] :
    HasInvariantProbability (A ∗ B) (A ∗ B) ↔ Nat.card A = 2 ∧ Nat.card B = 2 := by
  have ha : ¬ first A B ≤ second A B := by
    rw [← relIndex_eq_one, first_relIndex, Nat.card_eq_one_iff_unique]
    exact fun h ↦ not_subsingleton A h.1
  have hb : ¬ second A B ≤ first A B := by
    rw [← relIndex_eq_one, second_relIndex, Nat.card_eq_one_iff_unique]
    exact fun h ↦ not_subsingleton B h.1
  rw [amenable_iff_of_incomparable _ _ range_inl_sup_range_inr (isTree A B) ha hb,
    first_relIndex, second_relIndex, inf_eq_bot]
  apply and_iff_right
  exact HasInvariantProbability.of_fixed 1 (fun _ ↦ Subsingleton.elim _ _)

end BassSerre.FreeProduct
