/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.Foelner
import GGT.Amenability.Integers
import GGT.FreeGroup.Nonamenable

/-!
# Testing the Følner criterion and Tarski alternative

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorems 7 and 25](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
Compare the left regular free group action with an action having a fixed point.
-/

open MulAction
open scoped Pointwise

example (K : Set (Multiplicative ℤ)) (hk : K.Finite) (n : ℕ) :
    ∃ s : Set ℤ, s.Finite ∧ (n + 1) * (K • s \ s).ncard < s.ncard := by
  have h : HasInvariantProbability (Multiplicative ℤ) ℤ :=
    Int.exists_translation_invariant_probability
  exact h.foelnerCondition K hk n

example : IsParadoxical (FreeGroup (Fin 2)) (FreeGroup (Fin 2)) :=
  isParadoxical_iff_not_amenable.mpr (FreeGroup.not_hasInvariantProbability _)

example {G X : Type*} [Group G] [MulAction G X] (x : X) (hx : ∀ g : G, g • x = x) :
    FoelnerCondition G X ∧ ¬ IsParadoxical G X :=
  ⟨(HasInvariantProbability.of_fixed x hx).foelnerCondition,
    (HasInvariantProbability.of_fixed x hx).not_isParadoxical⟩

example {G X : Type*} [Group G] [MulAction G X] [IsEmpty X] : IsParadoxical G X := by
  apply isParadoxical_of_not_foelnerCondition
  intro h
  obtain ⟨s, _, hs⟩ := h ∅ Set.finite_empty 0
  rw [Set.eq_empty_of_isEmpty s, Set.ncard_empty] at hs
  exact Nat.not_lt_zero _ hs
