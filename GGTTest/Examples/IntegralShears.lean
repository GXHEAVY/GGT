/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.IntegralShears
import GGT.Amenability.SchreierBall
import GGT.Growth.FiniteIndex

/-!
# Growth of the integral modular group

**Source.** Löh, *Geometric Group Theory*,
[Example 3.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=84)
gives the matrices. We apply the free subgroup and subexponential growth obstructions.
-/

open Matrix Matrix.SpecialLinearGroup

example : Function.Injective (FreeGroup.lift
    (shearPair (by decide : (0 : Fin 2) ≠ 1))) :=
  shearPair_injective _

example {ι : Type*} [Finite ι] (P : Group.Generators (SpecialLinearGroup (Fin 2) ℤ) ι) :
    ¬ HasSubexponentialGrowth P.wordGrowth :=
  fun h ↦ sl2Int_not_hasInvariantProbability (P.amenable_of_subexponential_growth h)
