/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.TypeA2
import GGT.Coxeter.RightAngledSpeed
import GGT.Coxeter.StableDihedral

/-!
# One more letter in two different Coxeter systems

**Source.** [Mathlib's braid relation](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Basic.lean#L504-L512)
identifies the two alternating triples in type A₂. Both are reduced, but
the product of the two distinct generators has finite order.
-/

open CoxeterSystem

variable {W : Type*} [Group W]

example {B : Type*} {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hr : M.IsRightAngled)
    (w : List (B × Bool)) (hw : cs.generators.HasLocalPowers w.length w) :
    cs.generators.stableWordLength (cs.generators.wordProd w) =
      {t ∈ cs.leftInversions (cs.generators.wordProd w) |
        MulAut.conj (cs.generators.wordProd w) t ≠ t}.ncard := by
  rw [cs.rightAngled_stableWordLength_eq_card hr hw, cs.card_geodesicOffsets_eq_moved hw]

example (cs : CoxeterSystem (CoxeterMatrix.A 2) W) :
    let w : List (Fin 2 × Bool) := [(0, true), (1, true)]
    cs.generators.HasLocalPowers 3 w ∧
      (cs.generators.geodesicOffsets 3 w).card = 2 ∧
      cs.generators.stableWordLength (cs.generators.wordProd w) = 0 := by
  intro w
  have h : cs.generators.HasLocalPowers 3 w := by
    rw [Group.Generators.hasLocalPowers_iff_windows]
    intro i hi
    change i < 2 at hi
    rw [cs.generators_wordLength, cs.generators_wordProd]
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact cs.reduced_braid_A₂.2.2.1
    · exact cs.reduced_braid_A₂.2.2.2
  refine ⟨h, ?_, ?_⟩
  · rw [(cs.generators.geodesicOffsets_eq_range_iff _ _).mpr h, Finset.card_range]
    rfl
  · rw [cs.generators_wordProd]
    change cs.generators.stableWordLength (cs.wordProd [0, 1]) = 0
    rw [wordProd_cons, wordProd_cons, wordProd_nil, mul_one,
      cs.stableWordLength_pair, ite_eq_right (by decide)]
