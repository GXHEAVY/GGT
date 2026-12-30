/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallEnd
public import GGT.Tree.Median
public import GGT.Tree.Walls

/-!
# Tree ends from edge choices

**Source.** Chen, Poulin, Tao and Tserunyan,
[Proposition 2.59](https://arxiv.org/pdf/2308.13010v2#page=19)
compare compactifications for finite hyperplanes. Here just one endpoint
covers the crossings of a tree edge. We specialise the comparison of sets.
-/

public section

namespace SimpleGraph.IsTree

open WallDual

variable {V : Type*} {D : SimpleGraph V}

theorem finiteCrossingCover_edgeWalls (t : D.IsTree) (o : V) :
    FiniteCrossingCover D (D.edgeWalls o) := by
  intro i
  refine ⟨{i.val.1}, fun x y hx hy a ↦ ?_⟩
  constructor
  · intro h
    by_contra hn
    exact hy (Finset.mem_singleton.mpr (t.crossing_edgeSide i.property.1 a.symm hn h).1)
  · intro h
    by_contra hn
    exact hx (Finset.mem_singleton.mpr (t.crossing_edgeSide i.property.1 a hn h).1)

theorem toEnd_bijective [D.LocallyFinite] (t : D.IsTree) (o : V) :
    Function.Bijective (fun b : Boundary (D.edgeWalls o) ↦
      b.toEnd (t.isWallMap_edgeWalls o) t.isMedianGraph) :=
  (Boundary.toEnd_bijective_iff _ _).mpr (t.finiteCrossingCover_edgeWalls o)

end SimpleGraph.IsTree
