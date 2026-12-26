/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.StableReduce
meta import GGT.Coxeter.StableReduce

/-!
# Computing stable length without cyclic reduction

**Source.** [Green's theorem via Ferov, Theorem 3.1](https://arxiv.org/pdf/1409.8594#page=8)
allows commuting syllables to be shuffled. Our example includes
a commuting involution and an outer conjugation.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace RightAngledTests

/-- Letters 0 and 1 generate the line group. Letter 2 commutes with
both, and letter 3 commutes with none of the others. -/
private def D : CoxeterMatrix (Fin 4) where
  M := !![1, 0, 2, 0; 0, 1, 2, 0; 2, 2, 1, 0; 0, 0, 0, 1]
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem right : D.IsRightAngled := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def w : List (Fin 4) := [3, 0, 1, 2, 3]

#guard (D.reduceRightAngled w).length == 5
#guard (D.reduceRightAngled (w ++ w)).length == 6
#guard D.rightAngledSpeed w == 2
#guard D.rightAngledSpeed [3, 0, 2, 1, 3, 3, 3] == 2
#guard D.rightAngledSpeed [0, 2, 0] == 0
#guard D.rightAngledSpeed [0, 1, 0, 1] == 4
#guard D.rightAngledSpeed [] == 0

variable {W : Type*} [Group W] (cs : CoxeterSystem D W)

example : cs.generators.stableWordLength (cs.wordProd w) = 2 := by
  rw [← cs.rightAngledSpeed_eq right]
  exact_mod_cast (show D.rightAngledSpeed w = 2 by decide)

example : ¬cs.IsStraight (cs.wordProd w) := by
  rw [cs.isStraight_iff_rightAngledSpeed right]
  decide

example : cs.IsStraight (cs.wordProd [0, 1]) := by
  rw [cs.isStraight_iff_rightAngledSpeed right]
  decide

end RightAngledTests
