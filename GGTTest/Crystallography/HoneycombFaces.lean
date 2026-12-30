/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Crystallography.HoneycombFaces
import GGT.Crystallography.HoneycombFaces

/-!
# Tests for scales one and two in the honeycomb

**Source.** Jacko and Jendrol’,
[Theorem 1.1](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=2).
Check face sizes and evaluate the colours at both types of site.
-/

open Honeycomb

example (p : Site) : starAt p ∉ faces 1 := by
  intro h
  have hb := card_le_at_one h
  rw [starAt_card] at hb
  omega

example (p : Site) : ∃ s ∈ faces 2, p ∈ s ∧ s.card = 4 :=
  ⟨starAt p, starAt_face p, Finset.mem_insert_self _ _, starAt_card p⟩

example (s : Finset Site) (h : s ∈ faces 2) : s.card ≤ 4 := card_le_at_two h

example : (net.graph.stepGraph 1).chromaticNumber = 2 ∧
    (net.graph.stepGraph 2).chromaticNumber = 4 := ⟨chromatic_one, chromatic_two⟩

set_option linter.hashCommand false

#guard ([origin, (true, (3, -2))] : List Site).all fun p ↦
  ((starAt p).image shade).card == 4 &&
    ((net.shell p 1) ∪ (net.shell p 2)).card == 9
