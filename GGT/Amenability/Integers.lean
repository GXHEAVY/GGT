/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.SchreierBall
public import GGT.Growth.Integers

/-!
# The integer line

**Source.** *Dynamics of Group Actions*,
[Lecture 2](https://u.math.biu.ac.il/~solomyb/TEACH/17/GrAct/Lec2.pdf),
Example 3.2, gives boxes in the integer lattice as a Følner sequence. Here we use the
one-dimensional case to test the growth criterion.

We let the integers act on themselves by translation. The multiplicative type tag
lets us use the general theorems about left actions without changing the vertices.
-/

@[expose] public section

open Multiplicative Set
open scoped ENNReal

namespace Int

/-- A translation-invariant finitely additive probability on all subsets of the integers. -/
theorem exists_translation_invariant_probability :
    ∃ m : Set ℤ → ℝ≥0∞, m univ = 1 ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
      ∀ (k : ℤ) (s : Set ℤ), m ((fun z ↦ k + z) '' s) = m s := by
  obtain ⟨m, h1, hadd, hinv⟩ :=
    unitStep.amenableAction_of_subexponential_growth 0 unitStep_subexponential
  exact ⟨m, h1, hadd, fun k s ↦ hinv (ofAdd k) s⟩

end Int
