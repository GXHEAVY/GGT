/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.ReflectionSides
import GGT.Coxeter.MedianLimits

/-!
# The missing intersection in graph coordinates

**Source.** [Cashen, Figure 3, p. 103](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=103)
depicts the three walls in type A₂. We test the two edges labelled by the long reflection.
-/

open SimpleGraph Set
open scoped symmDiff

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

example : let R := edgeSides (mulCayley (range cs.simple)) (1 : W)
    R (cs.wordProd [0, 1]) ∩ R (cs.wordProd [1, 0]) ∉ range R := by
  intro R
  rintro ⟨m, hm⟩
  exact cs.inter_braid_missing ⟨m, (cs.edgeSides_inter_one_iff _ _ _).mp hm⟩

example (v : W) :
    let R := edgeSides (mulCayley (range cs.simple)) (1 : W)
    R v ⊆ R (cs.wordProd [0, 1]) ∧ R v ⊆ R (cs.wordProd [1, 0]) ↔ R v ⊆ R 1 := by
  simp only [← cs.weakPrefix_iff_edgeSides, cs.weakMeet_braid]

example (x : W) (i : Fin 2) :
    x * cs.simple i * x⁻¹ ∈ cs.leftInversions (x * cs.simple i) ↔
      x * cs.simple i * x⁻¹ ∉ cs.leftInversions x := by
  have h : x * cs.simple i * x⁻¹ ∈
      cs.leftInversions x ∆ cs.leftInversions (x * cs.simple i) := by
    rw [cs.changed_reflection]
    exact mem_singleton _
  rw [mem_symmDiff] at h
  tauto

example :
    cs.leftInversions (cs.simple 0) ∆ cs.leftInversions (cs.simple 0 * cs.simple 1) =
    cs.leftInversions (cs.simple 1) ∆ cs.leftInversions (cs.simple 1 * cs.simple 0) := by
  rw [cs.changed_reflection, cs.changed_reflection, cs.inv_simple, cs.inv_simple]
  obtain ⟨_, he, _, _⟩ := cs.reduced_braid_A₂
  simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one, ← mul_assoc] at he
  rw [he]
