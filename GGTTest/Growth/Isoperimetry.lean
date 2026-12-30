/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Growth.Isoperimetry
import GGT.Examples.Heisenberg

/-!
# Testing both boundary conventions and right multiplication

**Source.** [Druţu and Kapovich, Propositions 8.90–91](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=303).
-/

open SimpleGraph Set Group.Generators

variable {G ι : Type*} [Group G] (P : Group.Generators G ι) [Finite ι]

example (r : ℕ) : (∅ : Set G).ncard ≤
    2 * r * ((mulCayley (range P.val)).externalBoundary ∅).ncard :=
  P.ncard_le_growth_boundary finite_empty (.inr rfl) (by simp)

example [Infinite G] (x : G) :
    1 ≤ ((mulCayley (range P.val)).innerBoundary {x}).ncard := by
  have h := P.ncard_le_diameter_boundary (finite_singleton x) (.inl rfl)
    (d := 0) (by simp)
  simpa using h

example {s : Set G} (hs : s.Finite) {r : ℕ} (h : P.wordGrowth r = 2 * s.ncard) :
    s.ncard ≤ 2 * r * ((mulCayley (range P.val)).externalBoundary s).ncard :=
  P.ncard_le_growth_boundary hs (.inr rfl) h.ge

open IntegralHeisenberg

example :
    (mulCayley (range generators.val)).Adj a (a * b) ∧
    ¬ (mulCayley (range generators.val)).Adj a (b * a) := by
  constructor
  · exact (mulCayley_adj' ..).mpr ⟨by decide, b, ⟨true, rfl⟩, .inl rfl⟩
  · intro h
    obtain ⟨_, _, ⟨i, rfl⟩, he⟩ := (mulCayley_adj' ..).mp h
    cases i <;> revert he <;> decide
