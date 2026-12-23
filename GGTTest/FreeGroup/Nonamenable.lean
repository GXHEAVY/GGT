/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.SchreierBall
import GGT.FreeGroup.Nonamenable
import GGT.Growth.FiniteIndex

/-!
# Testing the free subgroup obstruction

**Source.** Combine the two arguments from Riley, *What is amenability?*,
[pages 4 and 8](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=4).
-/

open MulAction

example {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
    (h : HasSubexponentialGrowth P.wordGrowth) (f : FreeGroup (Fin 2) →* G) :
    ¬ Function.Injective f :=
  FreeGroup.not_injective_of_amenable (P.amenable_of_subexponential_growth h) f

example {X : Type*} [MulAction (FreeGroup (Fin 2)) X]
    (hf : ∀ x : X, Function.Injective (fun g : FreeGroup (Fin 2) ↦ g • x)) :
    ¬ HasInvariantProbability (FreeGroup (Fin 2)) X :=
  fun h ↦ FreeGroup.not_hasInvariantProbability _ (h.of_free hf)

example {G X : Type*} [Group G] [MulAction G X] (x : X)
    (hf : ∀ y : X, Function.Injective (fun g : G ↦ g • y)) :
    HasInvariantProbability G G ↔ HasInvariantProbability G X :=
  ⟨fun h ↦ h.of_group x, fun h ↦ h.of_free hf⟩
