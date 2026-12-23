/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.RegularForest
import GGT.Amenability.Integers
import GGT.Examples.LineAutomorphisms
import GGT.Examples.BaumslagSolitarAmenability

/-!
# The valence threshold for bounded forests

**Source.** F. M. Schneider, [Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=4).
The integer line itself supplies degree two but cannot support degree three
with bounded edges. BS(2,3) admits a forest of degree four.
-/

open PeriodicLine SimpleGraph

example : line.IsAcyclic ∧ line.IsRegularOfDegree 2 ∧
    ∀ x y, line.Adj x y → line.dist x y ≤ 1 := by
  refine ⟨PeriodicLine.isTree.isAcyclic, fun x ↦ ?_,
    fun _ _ h ↦ (dist_eq_one_iff_adj.mpr h).le⟩
  have he : line.neighborSet x = {x - 1, x + 1} := by
    ext y
    simp only [mem_neighborSet, line_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [← line.ncard_neighborSet, he, Set.ncard_pair (by omega)]

example : ¬ ∃ (r : ℕ) (D : SimpleGraph ℤ) (_ : D.LocallyFinite),
    D.IsAcyclic ∧ D.IsRegularOfDegree 3 ∧ ∀ x y, D.Adj x y → line.dist x y ≤ r := by
  have he : Int.unitStep.simpleSchreier ℤ ≃g line := SimpleGraph.Iso.refl
  rw [← Int.unitStep.not_amenable_iff_schreier_forest he connected (le_refl 3)]
  exact not_not.mpr (Int.unitStep.amenableAction_of_subexponential_growth 0
    Int.unitStep_subexponential)

open BaumslagSolitar

example {ι : Type*} [Finite ι] (P : Group.Generators (BS 2 3) ι) :
    ∃ (r : ℕ) (D : SimpleGraph (BS 2 3)) (_ : D.LocallyFinite),
      D.IsAcyclic ∧ D.IsRegularOfDegree 4 ∧ ∀ x y, D.Adj x y → P.wordLength (x⁻¹ * y) ≤ r := by
  rw [← P.not_amenable_iff_regular_forest (by decide : 3 ≤ 4), amenable_iff]
  decide
