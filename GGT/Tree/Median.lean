/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Median
public import GGT.Tree.Projection

/-!
# Trees are median graphs

**Source.** Cashen, *Notes on Coxeter Groups*,
[Exercise 1.3.2, p. 179](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179).
We apply the tree median theorem proved using projection to an interval.
-/

@[expose] public section

namespace SimpleGraph

theorem IsTree.isMedianGraph {V : Type*} {D : SimpleGraph V} (h : D.IsTree) :
    D.IsMedianGraph where
  connected := h.connected
  median := h.existsUnique_median

end SimpleGraph
