/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RipsFaces
public import GGT.Examples.CompleteGraph
public import Mathlib.Data.ZMod.Basic

/-!
# The first invariant face of a two-element group

**Source.** Compare the small orbit in Meintrup and Schick,
[proof of Proposition 7](https://nyjm.albany.edu/j/2002/8-1.pdf#page=4).
Here we test setwise stabilisers in the original complex at scales one and zero.
-/

public section

namespace RipsFaceTest

open Metric MulAction SimpleGraph
open scoped Pointwise

abbrev C := Multiplicative (ZMod 2)

def generators : Group.Generators C C := ⟨id, by simp⟩

theorem zero_error : let := generators.normedGroup
    HasGromovProductBound C 0 := by
  have h : let := generators.mulCayley_connected.vertexMetric
      HasGromovProductBound C 0 := by
    have he : mulCayley (Set.range generators.val) = (⊤ : SimpleGraph C) := by
      simp [generators, mulCayley_univ]
    exact (show ∀ D : SimpleGraph C, ∀ c : D.Connected, D = ⊤ →
        let := c.vertexMetric
        HasGromovProductBound C 0 from by
      rintro D c rfl
      exact completeGraph_hasGromovProductBound) _ generators.mulCayley_connected he
  rw [generators.mulCayley_vertexMetric] at h
  exact h

example : ∃ s ∈ generators.wordRips 1, stabilizer C s = ⊤ := by
  exact (generators.finite_iff_wordRips_stabilizer zero_error (by simp) ⊤).mp inferInstance

example : ¬ ∃ s ∈ generators.wordRips 0, stabilizer C s = ⊤ := by
  rintro ⟨s, hs, he⟩
  obtain ⟨x, hx⟩ := (generators.mem_wordRips.mp hs).1
  let a : C := Multiplicative.ofAdd 1
  have ha : a ∈ stabilizer C s := he.symm ▸ Subgroup.mem_top _
  have hm := (mem_stabilizer_finset.mp ha x).mpr hx
  have hz := (generators.mem_wordRips.mp hs).2 x hx (a * x) hm
  have ht : a * x = x := by
    have : x⁻¹ * (a * x) = 1 := generators.wordLength_eq_zero_iff.mp (by simpa using hz)
    exact (inv_mul_eq_one.mp this).symm
  exact (show a ≠ 1 by decide) (mul_right_cancel (ht.trans (one_mul x).symm))

example : (Quotient.mk (orbitRel C (Finset C)) '' (generators.wordRips 1).faces).Finite :=
  generators.finite_wordRips_orbits 1

end RipsFaceTest
