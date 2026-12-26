/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.Walls
import GGT.Coxeter.TypeA2

/-!
# Two routes through the same three walls

**Source.** Dyer,
[equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion coordinates. We compare the two braid words in type A₂.
-/

open SimpleGraph Set
open scoped symmDiff

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

example : {t | t ∈ cs.leftInvSeq [0, 1, 0]} = {t | t ∈ cs.leftInvSeq [1, 0, 1]} := by
  obtain ⟨_, he, h, h'⟩ := cs.reduced_braid_A₂
  rw [← cs.leftInversions_wordProd h, ← cs.leftInversions_wordProd h', he]

example : (cs.leftInversions (cs.wordProd [0, 1, 0])).ncard = 3 := by
  rw [cs.ncard_leftInversions, cs.length_sts]

example : cs.leftInversions (cs.wordProd [0, 1, 0]) =
    {cs.simple 0, cs.simple 0 * cs.simple 1 * cs.simple 0, cs.simple 1} := by
  have he := cs.reduced_braid_A₂.2.1
  simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one, ← mul_assoc] at he
  rw [cs.leftInversions_wordProd cs.reduced_braid_A₂.2.2.1]
  ext t
  simp only [CoxeterSystem.leftInvSeq, List.map_nil, List.map_cons, MulAut.conj_apply,
    cs.inv_simple, ← mul_assoc, he, cs.simple_mul_simple_cancel_right]
  simp

example (x y : W) :
    (mulCayley (range cs.simple)).dist x y =
      (cs.leftInversions x ∆ cs.leftInversions y).ncard :=
  cs.dist_eq_ncard_leftInversions x y

example {x y : W} (h : cs.leftInversions x ⊆ cs.leftInversions y) :
    x ∈ (mulCayley (range cs.simple)).vertexInterval 1 y :=
  cs.mem_vertexInterval_one_iff.mpr h

example : ∃ j < 3, (1 : W) = cs.wordProd ([0, 1, 1].eraseIdx j) := by
  have he : cs.wordProd [0, 1, 1] = cs.simple 0 := by simp [CoxeterSystem.wordProd_cons]
  have h : cs.IsLeftInversion (cs.wordProd [0, 1, 1]) (cs.simple 0) := by
    rw [he]
    exact ⟨cs.isReflection_simple _, by simp [cs.length_simple]⟩
  have e := cs.eraseIdx_of_isLeftInversion h
  rw [he, cs.simple_mul_simple_self] at e
  exact e
