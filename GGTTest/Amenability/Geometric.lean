/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.Geometric
import GGT.Examples.BaumslagSolitarAmenability
import GGT.Examples.BaumslagSolitarGrowth

/-!
# Two one-ended groups distinguished by expansion

**Sources.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorems 32 and 51](https://people.tamu.edu/~grigorch/publications/zCGH.pdf)
and [Baumslag–Solitar subgroup spaces I, p. 3](https://arxiv.org/pdf/2210.14990#page=3).
-/

open SimpleGraph BaumslagSolitar

example {ι : Type*} [Finite ι] (P : Group.Generators (BS 1 2) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 ∧
      ¬ HasSubexponentialGrowth P.wordGrowth ∧
      ¬ (mulCayley (Set.range P.val)).HasVertexExpansion := by
  refine ⟨one_end 1 2 P, not_subexponential 2 (by decide) P, fun h ↦ ?_⟩
  exact P.not_amenable_iff_cayley_expansion.mpr h ((amenable_iff 1 2).mpr (by decide))

example {ι : Type*} [Finite ι] (P : Group.Generators (BS 2 3) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 ∧
      (mulCayley (Set.range P.val)).HasVertexExpansion := by
  refine ⟨one_end 2 3 P, P.not_amenable_iff_cayley_expansion.mp ?_⟩
  rw [amenable_iff]
  decide

example : ¬ (Int.unitStep.simpleSchreier ℤ).HasVertexExpansion := by
  intro h
  exact (Int.unitStep.not_amenable_iff_schreier_expansion ℤ).mpr h
    Int.exists_translation_invariant_probability
