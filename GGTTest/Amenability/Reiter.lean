/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.Reiter
import GGT.Amenability.Integers
import GGT.FreeGroup.Nonamenable

/-!
# Testing the finite Reiter criterion

**Source.** Valette,
[Theorem 2.3](https://users.fuw.edu.pl/~psoltan/pdf/Affine%20isometric%20actions%20on%20Hilbert%20spaces%20and%20amenability.pdf#page=6)
motivates the regular action test. We use integer translations and the rank-two free group.
-/

open MulAction

example : ReiterTwo (Multiplicative ℤ) ℤ :=
  amenable_iff_reiterTwo.mp
    (Int.unitStep.amenableAction_of_subexponential_growth 0 Int.unitStep_subexponential)

example : ¬ ReiterTwo (FreeGroup Bool) (FreeGroup Bool) :=
  fun h ↦ FreeGroup.not_hasInvariantProbability Bool (amenable_iff_reiterTwo.mpr h)
