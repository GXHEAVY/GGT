/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Crystallography.RootGraphs
import GGT.Crystallography.RootGraphs
import GGT.Crystallography.G2Coordinates
import GGT.Crystallography.HexagonSides

/-!
# Comparing the two coordination sequences

**Source.** Baake and Grimm,
[Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=6)
lists positive shells. We include the centre as shell zero.
-/

open RootGraph SimpleGraph

example (x : Plane) :
    ((mulCayley (Set.range g2.val)).neighborSet x).ncard =
      2 * ((mulCayley (Set.range a2.val)).neighborSet x).ncard := by
  rw [g2_neighbors, a2_neighbors]

example (x y : ℤ × ℤ) :
    (mulCayley (Set.range g2.val)).dist (.ofAdd x) (.ofAdd y) =
      g2.wordLength (.ofAdd (y - x)) := dist_eq g2 x y

example (n : ℕ) : (g2.wordSphereFinset n).card = (g2.wordSphere n).ncard :=
  g2.card_wordSphereFinset n

example (n : ℕ) : (a2.wordSphereFinset (n + 1)).card = 6 * (n + 1) := by
  rw [a2.card_wordSphereFinset, a2_sphere_ncard (Nat.succ_pos n)]

example : a2.wordLength (point 2 1) = 2 := by
  rw [a2_length]
  decide

example : RootPairing.EmbeddedG2.allCoeffs.map fromSimple =
    (List.finRange 6).flatMap (fun i ↦ [g2.val i, (g2.val i)⁻¹]) := g2_coefficients

set_option linter.hashCommand false

#guard ((List.range 6).map fun r ↦ (a2.wordSphereFinset r).card) == [1, 6, 12, 18, 24, 30]
#guard ((List.range 6).map fun r ↦ (g2.wordSphereFinset r).card) == [1, 12, 30, 48, 66, 84]
