/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.Cantor
import GGT.FreeGroup.Ends
import GGT.Examples.LineEnds

/-!
# Cantor ends and the line

**Source.** Druţu and Kapovich,
[Theorem 9.22(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=315).
Test all finite generating families of free groups of finite rank at least two
and the two isolated ends of the integer line.
-/

open SimpleGraph Set
open scoped SimpleGraph.EndTopology

example {α ι : Type*} [Finite α] [Finite ι] (h : 2 ≤ Nat.card α)
    (P : Group.Generators (FreeGroup α) ι) :
    Nonempty ((mulCayley (range P.val)).end ≃ₜ (ℕ → Bool)) := by
  have := FreeGroup.uncountable_ends_of_generators h P
  exact P.cantor_ends

example : ¬ PerfectSpace PeriodicLine.line.end := by
  obtain ⟨e, _, _, _⟩ := Nat.card_eq_two_iff.mp PeriodicLine.card_ends
  have : Finite PeriodicLine.line.end :=
    Nat.finite_of_card_ne_zero (by rw [PeriodicLine.card_ends]; decide)
  intro h
  obtain ⟨y, ⟨hy, _⟩, hne⟩ := preperfect_iff_nhds.mp h.univ_preperfect e (mem_univ e)
    {e} ((isOpen_discrete _).mem_nhds (mem_singleton e))
  exact hne (mem_singleton_iff.mp hy)

example {V : Type*} {D : SimpleGraph V} (c : D.Connected) [D.LocallyFinite]
    [Nonempty D.end] [PerfectSpace D.end] :
    Nonempty (D.end ≃ₜ (ℕ → Bool)) := c.cantor_ends_of_perfect
