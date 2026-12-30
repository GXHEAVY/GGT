/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.DihedralCube
import GGT.Examples.RootedLimits
meta import GGT.Examples.DihedralCube
meta import GGT.Examples.RootedLimits

/-!
# The three intersection tests

**Sources.** [Dixon, Examples 1 and 2](https://doi.org/10.1017/S0004972700034055)
and [Imrich, Klavžar and Mulder, Theorem 2.2](https://faculty.washington.edu/moishe/branko/MR/Maximal%20simplicial%20arrangements/Simplicial%20Arrangements/Imrich.Klavzar.pdf#page=3).
-/

open SimpleGraph DihedralCube

set_option linter.hashCommand false

#guard interTest DihedralCube.code
#guard !interTest DihedralHexagon.code
#guard interTest PuncturedCube.code

example : b * c * b * c * a = 1 := by
  obtain ⟨ha, hb, hc, _, _, he, _⟩ := relations
  exact odd_relation ha hb hc he

example : ¬ printed.IsMedianGraph ∧ (mulCayley reflections).IsMedianGraph :=
  ⟨printed_not_median, median⟩

example : (∀ x ∈ reflections, x ≠ 1 ∧ x * x = 1) ∧
    b ∈ reflections ∧ c ∈ reflections ∧ ¬ Commute b c :=
  ⟨involutions, by simp [reflections], by simp [reflections],
    fun h ↦ relations.2.2.2.2.2.2 h.eq⟩

example (s : Finset (Fin 3)) : ∃ x, DihedralCube.code x = s := all_corners s

example : ¬ (mulCayley DihedralHexagon.generators).IsMedianGraph :=
  DihedralHexagon.not_median

example : interTest PuncturedCube.code = true ∧ ¬ PuncturedCube.graph.IsMedianGraph :=
  ⟨PuncturedCube.closed, PuncturedCube.not_median⟩
