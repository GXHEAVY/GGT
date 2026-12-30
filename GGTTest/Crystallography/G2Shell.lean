/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Crystallography.RootGraphs
import GGT.Crystallography.G2Shell

/-!
# Checking the root sphere counts and the first-shell exception

**Source.** [Baake and Grimm, p. 5 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=5).
-/

open RootGraph

example (n : ℕ) (hn : 0 < n) : (g2.wordSphereFinset n).card = 18 * n - 6 := by
  rw [g2.card_wordSphereFinset, g2_sphere_ncard hn]

example (n : ℕ) :
    (g2.wordSphere (n + 2)).ncard =
      2 * (a2.wordSphere (n + 2)).ncard + (a2.wordSphere (n + 1)).ncard :=
  g2_sphere_comparison (by omega)

example : (g2.wordSphere 1).ncard ≠
    2 * (a2.wordSphere 1).ncard + (a2.wordSphere 0).ncard := by
  rw [g2_sphere_ncard (by decide), a2_sphere_ncard (by decide),
    ← a2.card_wordSphereFinset, Group.Generators.wordSphereFinset, Finset.card_singleton]
  decide

example : g2.wordLength (point 2 0) = 2 ∧ g2.wordLength (point 2 1) = 1 := by
  rw [g2_length_pair_sums, g2_length_pair_sums]
  decide

set_option linter.hashCommand false

#guard ((List.range 7).map fun r ↦ (g2.wordSphereFinset r).card) == [1, 12, 30, 48, 66, 84, 102]
