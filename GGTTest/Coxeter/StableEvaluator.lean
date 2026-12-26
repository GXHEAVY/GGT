/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.StableLine
import GGT.Coxeter.StableCounts
meta import GGT.Coxeter.StableCounts
meta import GGT.Coxeter.StableLine

/-!
# Computing speeds with one color

**Source.** Mathlib's [dihedral groups](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean)
provide the operations and equality for these tests. The two simple
reflections act on the line. The last checks use the letter counts for a right-angled square.
-/

set_option linter.hashCommand false

namespace SpeedTests

open CoxeterSystem.DihedralLine

#guard speed [] == 0
#guard speed [0] == 0
#guard speed [0, 1] == 2
#guard speed [0, 1, 0] == 0
#guard speed [1, 0, 1, 0] == 4
#guard speed [0, 1, 1, 0] == 0
#guard speed [0, 0, 0, 1] == 2

example (l : List (Fin 2)) :
    (speed l : ℝ) = system.generators.stableWordLength (system.wordProd l) := speed_eq l

example : system.generators.stableWordLength (system.wordProd [0, 0, 0, 1]) = 2 := by
  rw [← speed_eq]
  exact_mod_cast (show speed [0, 0, 0, 1] = 2 by decide)

open CoxeterSystem

#guard squareCount ([0, 1, 2] : List ℕ) [0, 1, 0, 1] == 2
#guard squareCount ([0, 1, 0] : List ℕ) [] == 0

example {B W : Type*} [Group W] [DecidableEq B] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hr : M.IsRightAngled) {l k : List B}
    (hl : cs.IsReduced l) (hk : cs.IsReduced k) (he : cs.wordProd k = cs.wordProd l ^ 2) :
    cs.generators.stableWordLength (cs.wordProd l) = squareCount l k :=
  cs.stableWordLength_eq_squareCount hr hl hk he

end SpeedTests
