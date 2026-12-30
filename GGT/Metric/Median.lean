/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Interval

/-!
# Medians of graph vertices

**Source.** Cashen, *Notes on Coxeter Groups*,
[Definition 1.3.1, p. 179](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179).
We use intervals of vertices, including their endpoints. Each pair may use
a different shortest walk through the median.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V}

/-- A common vertex of the three pairwise intervals. -/
def IsMedianVertex (D : SimpleGraph V) (x y z m : V) : Prop :=
  m ∈ D.vertexInterval x y ∧ m ∈ D.vertexInterval z x ∧ m ∈ D.vertexInterval z y

/-- Every triple in this connected graph has exactly one median. -/
structure IsMedianGraph (D : SimpleGraph V) : Prop where
  connected : D.Connected
  median : ∀ x y z, ∃! m, D.IsMedianVertex x y z m

/-- A repeated endpoint forces the answer even without the median graph hypothesis. -/
theorem Connected.isMedianVertex_self_iff (c : D.Connected) (x y m : V) :
    D.IsMedianVertex x x y m ↔ m = x := by
  constructor
  · intro h
    have he := c.mem_vertexInterval.mp h.1
    rw [dist_self] at he
    apply c.dist_eq_zero_iff.mp
    omega
  · rintro rfl
    simp [IsMedianVertex, c.mem_vertexInterval]

end SimpleGraph
