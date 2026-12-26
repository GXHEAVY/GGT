/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WordLength
import Mathlib.GroupTheory.Perm.Basic

/-!
# Two reduced expressions in type A₂

**Source.** Mathlib's
[braid relation](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Basic.lean#L504-L512)
gives equality. We use parity and a permutation action to certify the length.
-/

@[expose] public section

namespace CoxeterSystem

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

private def swapA₂ (i : Fin 2) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

private theorem swapA₂_liftable : (CoxeterMatrix.A 2).IsLiftable swapA₂ := by
  unfold CoxeterMatrix.IsLiftable
  decide

/-- The alternating triple cannot be shortened to a single generator. -/
theorem length_sts : cs.length (cs.wordProd [0, 1, 0]) = 3 := by
  have hle := cs.length_wordProd_le [0, 1, 0]
  have hodd : cs.length (cs.wordProd [0, 1, 0]) % 2 = 1 := by
    have hp := cs.length_mul_mod_two (cs.simple 1) (cs.simple 0)
    simp only [wordProd_cons, wordProd_nil, mul_one, length_mul_mod_two, length_simple]
    rw [length_simple, length_simple] at hp
    omega
  have hne : cs.length (cs.wordProd [0, 1, 0]) ≠ 1 := by
    intro he
    obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp he
    have hp := congrArg (cs.lift ⟨swapA₂, swapA₂_liftable⟩) hi
    simp only [wordProd_cons, wordProd_nil, mul_one, map_mul, lift_apply_simple] at hp
    exact (show ∀ j, swapA₂ 0 * (swapA₂ 1 * swapA₂ 0) ≠ swapA₂ j by decide) i hp
  change cs.length (cs.wordProd [0, 1, 0]) ≤ 3 at hle
  omega

/-- Distinct reduced expressions can represent a single element of the sphere. -/
theorem reduced_braid_A₂ :
    ([0, 1, 0] : List (Fin 2)) ≠ [1, 0, 1] ∧
    cs.wordProd [0, 1, 0] = cs.wordProd [1, 0, 1] ∧
    cs.IsReduced [0, 1, 0] ∧ cs.IsReduced [1, 0, 1] := by
  have he : cs.wordProd [0, 1, 0] = cs.wordProd [1, 0, 1] :=
    cs.wordProd_braidWord_eq 1 0
  refine ⟨by decide, he, cs.length_sts, ?_⟩
  rw [IsReduced, ← he, length_sts]
  rfl

end CoxeterSystem
