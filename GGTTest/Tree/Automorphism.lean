/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.LineAutomorphisms

/-!
# Checking the three cases on the integer line

**Source.** Figà-Talamanca and Nebbia,
[Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7).
-/

open SimpleGraph PeriodicLine

example : ∃ x, (Iso.refl (G := line)) x = x := ⟨0, rfl⟩

example : InvertsEdge (reflect 1) := by simpa using reflect_odd 0

example (x : ℤ) : reflect 1 x ≠ x := (reflect_odd 0).no_fixed isTree x

example : TranslatesLine (shift 1) id 1 :=
  translates_shift (n := 1) (by decide)

example (l : ℤ → ℤ) (m : ℕ) (h : TranslatesLine (shift 4) l m) :
    m = 4 ∧ Set.range l = Set.univ := by
  have he : TranslatesLine (shift 4) id 4 := translates_shift (n := 4) (by decide)
  simpa using h.unique isTree he

example : ∃ l m, TranslatesLine (shift 3) l m := by
  have h : TranslatesLine (shift 3) id 3 := translates_shift (n := 3) (by decide)
  rcases isTree.automorphism_cases (shift 3) with ⟨x, hx⟩ | e | ⟨l, m, hl, _⟩
  · exact (h.no_fixed isTree x hx).elim
  · exact (h.not_invertsEdge isTree e).elim
  · exact ⟨l, m, hl⟩
