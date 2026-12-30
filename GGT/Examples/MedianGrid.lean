/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.SquareLoops
public import GGT.Metric.MedianProduct
public import GGT.Tree.Median

/-!
# The axial grid is median

**Source.** Gregor, *Hypercube problems*,
[Lecture 5, §4](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=4)
lists grids among median graphs. We take the product of two integer lines,
the same graph that admits arbitrarily long locally geodesic square loops.
-/

@[expose] public section

namespace AxialGrid

theorem isMedianGraph : graph.IsMedianGraph :=
  PeriodicLine.isTree.isMedianGraph.boxProd PeriodicLine.isTree.isMedianGraph

end AxialGrid
