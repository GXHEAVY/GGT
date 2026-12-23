/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.PlaneRectangles
public import GGT.Presentation.Dehn

/-!
# Linear and quadratic fillings

**Sources.** Riley,
[Proposition 2.11](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7)
and Alonso et al.,
[Theorem 2.16](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/MSRInotes2004.pdf#page=27).
-/

open Group SquareLattice
open scoped commutatorElement

example : presentation.dehnFunction 0 = 0 := by rw [dehnFunction_eq]
example : presentation.dehnFunction 7 = 2 := by rw [dehnFunction_eq]
example : presentation.dehnFunction 8 = 4 := by rw [dehnFunction_eq]
example : presentation.dehnFunction 10 = 6 := by rw [dehnFunction_eq]

example : HasAreaLE relations ⁅a ^ (-3 : ℤ), b ^ (5 : ℤ)⁆ 15 := by
  rw [rectangle_area_iff]
  decide

example : ¬HasAreaLE relations (FreeGroup.mk (rectangle 3 5)) 14 := by
  rw [rectangle_word_area_iff]
  decide

example {G ι : Type*} [Group G] [Finite ι] (h : WordHyperbolic G) (P : Generators G ι) :
    ∃ Q : Presentation G ι, Q.toGenerators = P ∧ Q.rel.Finite ∧ ∀ n, Q.dehnFunction n ≤ n := by
  obtain ⟨Q, he, hf, hu⟩ := h.exists_presentation P
  exact ⟨Q, he, hf, by simpa using Q.hasLinearFilling_iff.mp hu⟩
