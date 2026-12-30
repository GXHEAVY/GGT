/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.WallEnds
public import GGT.Examples.LineWallEnds

/-!
# Comparing choices beyond vertices with graph ends

**Source.** Compare Chen, Poulin, Tao and Tserunyan,
[Proposition 2.59](https://arxiv.org/pdf/2308.13010v2#page=19).
Test both descriptions of the line and the effect of a missing finite cover.
-/

public section

open SimpleGraph WallDual PeriodicLine

example : Nat.card (Boundary thresholds) = 2 := card_boundary_thresholds

example : forwardChoice.toEnd isWallMap_thresholds isTree.isMedianGraph ≠
    backwardChoice.toEnd isWallMap_thresholds isTree.isMedianGraph := thresholdEnds_ne

example (o : ℤ) : Nat.card (Boundary (line.edgeWalls o)) = 2 :=
  (Nat.card_congr (Equiv.ofBijective _ (isTree.toEnd_bijective o))).trans card_ends

example {V ι : Type*} {D : SimpleGraph V} [D.LocallyFinite] {W : V → Set ι}
    (h : D.IsWallMap W) (g : D.IsMedianGraph) (hc : ¬ FiniteCrossingCover D W) :
    ¬ Function.Injective (fun b : Boundary W ↦ b.toEnd h g) :=
  fun hinj ↦ hc ((Boundary.toEnd_bijective_iff h g).mp ⟨hinj, Boundary.toEnd_surjective h g⟩)
