/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.TypeA2
import GGT.Growth.WordSphere

/-!
# Coxeter words and the third sphere

**Source.** Mathlib's [braid relation](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Basic.lean#L504-L512)
gives the common product. We test where it lies for the signed word metric.
-/

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

example : cs.wordProd [1, 0, 1] ∈ cs.generators.wordSphere 3 := by
  change cs.generators.wordLength _ = 3
  rw [cs.generators_wordLength, ← cs.reduced_braid_A₂.2.1, cs.length_sts]

example : cs.generators.IsGeodesic [(0, true), (1, false), (0, false)] :=
  (cs.generators_isGeodesic_iff _).mpr cs.reduced_braid_A₂.2.2.1

example : (CoxeterMatrix.A 2).toCoxeterSystem.IsReduced [1, 0, 1] :=
  (CoxeterMatrix.A 2).toCoxeterSystem.reduced_braid_A₂.2.2.2
