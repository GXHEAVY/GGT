/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.WallCutoff
import GGT.Coxeter.StableDihedral
import GGT.Coxeter.StableLine
meta import GGT.Coxeter.StableLine
meta import GGT.Coxeter.WallCutoff
meta import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# Testing the diagram cutoff

**Source.** [Mathlib's rank-two diagrams](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Matrix.lean#L154-L167)
use the exponent m + 2 for type I. We exercise prime search on finite
diagrams and test an infinite dihedral group.
-/

set_option linter.hashCommand false

namespace CutoffTests

#guard (CoxeterMatrix.A 1).wallPrime == 2
#guard (CoxeterMatrix.A 2).wallPrime == 7
#guard (CoxeterMatrix.A 2).straightCutoff == 50
#guard (CoxeterMatrix.I 4).wallPrime == 13
#guard (CoxeterMatrix.A 3).wallPrime == 13

variable {W : Type*} [Group W] {D : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem D W)

example (w : W) : cs.IsStraight w ↔
    cs.length (w ^ D.straightCutoff) = D.straightCutoff * cs.length w :=
  cs.isStraight_iff_cutoff w

example [DecidableEq W] (h : D 0 1 = 0) : cs.straightWordTest [0, 1] = true := by
  have he : cs.wordProd [0, 1] = cs.simple 0 * cs.simple 1 := by simp [CoxeterSystem.wordProd_cons]
  have hr := (cs.length_pow_pair_iff 1).mpr (.inl h)
  rw [pow_one, Nat.mul_one] at hr
  rw [cs.straightWordTest_iff, CoxeterSystem.IsReduced, he, hr]
  refine ⟨rfl, fun n ↦ ?_⟩
  exact ((cs.length_pow_pair_iff n).mpr (.inl h)).trans (by rw [hr, mul_comm])

example [DecidableEq W] (h : D 0 1 ≠ 0) : cs.straightWordTest [0, 1] = false := by
  rw [Bool.eq_false_iff, Ne, cs.straightWordTest_iff]
  rintro ⟨hr, hs⟩
  have he := hs (D 0 1)
  rw [hr.eq, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil,
    mul_one, cs.simple_mul_simple_pow] at he
  simp [h] at he

example [DecidableEq W] (i : Fin 2) : cs.straightWordTest [i, i] = false := by
  rw [Bool.eq_false_iff, Ne, cs.straightWordTest_iff]
  simp [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons]

open CoxeterSystem.DihedralLine

#guard diagram.straightCutoff == 5
#guard system.straightWordTest [0, 1]
#guard !system.straightWordTest [0]
#guard !system.straightWordTest [0, 0, 0, 1]

end CutoffTests
