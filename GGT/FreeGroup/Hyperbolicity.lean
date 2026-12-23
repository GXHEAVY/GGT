/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Hyperbolicity
public import GGT.Metric.WordHyperbolic
public import GGT.FreeGroup.CayleyTree

/-!
# Zero-hyperbolicity for the word metric of a free basis

**Source.** Löh, *Geometric Group Theory*,
[§§6.2.4–6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173).
We use the Gromov product of vertices with respect to the specified generators.
-/

public section

open Metric SimpleGraph

/-- The word metric of any generating family whose Cayley graph is a tree
satisfies the Gromov product inequality with zero error. -/
theorem Group.Generators.min_gromovProduct_le_of_isTree {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (ht : (mulCayley (Set.range P.val)).IsTree) (o x y z : G) :
    let := P.normedGroup
    min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x z := by
  have h := ht.min_gromovProduct_le o x y z
  rw [P.mulCayley_vertexMetric] at h
  exact h

/-- The standard word metric works for an arbitrary free basis. -/
theorem FreeGroup.standard_min_gromovProduct_le {α : Type*} (o x y z : FreeGroup α) :
    let := (standardGenerators α).normedGroup
    min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x z :=
  (standardGenerators α).min_gromovProduct_le_of_isTree (isTree_mulCayley α) o x y z

theorem FreeGroup.wordHyperbolic (α : Type*) [Finite α] : Group.WordHyperbolic (FreeGroup α) := by
  apply (standardGenerators α).wordHyperbolic_iff.mpr
  refine ⟨0, fun o x y z ↦ ?_⟩
  rw [sub_zero]
  exact standard_min_gromovProduct_le o x y z
