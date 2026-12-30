/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallEnd
public import GGT.Examples.LineEnds
public import GGT.Examples.LineOrientation

/-!
# The two threshold choices at infinity

**Source.** Chen, Poulin, Tao and Tserunyan,
[Proposition 2.59](https://arxiv.org/pdf/2308.13010v2#page=19)
motivate comparing ends with choices of sides. Here the label i changes only
between i and i + 1. We use the known end count of the integer line.
-/

@[expose] public section

namespace PeriodicLine

open SimpleGraph WallDual Set

theorem finiteCrossingCover_thresholds : FiniteCrossingCover line thresholds := by
  intro i
  refine ⟨{i}, fun x y hx hy a ↦ ?_⟩
  rw [line_adj] at a
  simp only [Finset.mem_singleton] at hx hy
  change i < x ↔ i < y
  omega

def forwardChoice : Boundary thresholds := ⟨univ, forward_consistent, forward_missing⟩

def backwardChoice : Boundary thresholds := by
  refine ⟨∅, ?_, ?_⟩
  · intro i j
    refine ⟨min i j, ?_, ?_⟩ <;> simp [side, thresholds]
  · rintro ⟨x, hx⟩
    have h : x - 1 ∈ thresholds x := show x - 1 < x by omega
    simp [hx] at h

theorem thresholdEnds_bijective :
    Function.Bijective (fun b : Boundary thresholds ↦
      b.toEnd isWallMap_thresholds isTree.isMedianGraph) :=
  (Boundary.toEnd_bijective_iff _ _).mpr finiteCrossingCover_thresholds

theorem thresholdEnds_ne :
    forwardChoice.toEnd isWallMap_thresholds isTree.isMedianGraph ≠
    backwardChoice.toEnd isWallMap_thresholds isTree.isMedianGraph := by
  intro he
  have h : (univ : Set ℤ) = ∅ := congrArg Subtype.val (thresholdEnds_bijective.1 he)
  exact (show (0 : ℤ) ∉ (∅ : Set ℤ) by simp) (h ▸ mem_univ 0)

theorem card_boundary_thresholds : Nat.card (Boundary thresholds) = 2 :=
  (Nat.card_congr (Equiv.ofBijective _ thresholdEnds_bijective)).trans card_ends

end PeriodicLine
