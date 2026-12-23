/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphTriangles
public import GGT.Tree.Hyperbolicity
public import GGT.Metric.Prod
import Mathlib.Tactic.Linarith

/-!
# A tree with two layers

**Source.** Löh,
[Proposition 6.2.17](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173).
Apply the tree inequality to the projection and test sharpness on a square.
-/

public section

namespace SimpleGraph

open Metric

variable {V W : Type*} {D : SimpleGraph V}

namespace IsTree

variable (t : D.IsTree)

/-- Projection onto a tree shortens distances by at most one when the
second factor is a complete graph. -/
theorem complete_factor_bound [Nonempty W] :
    let := (t.connected.boxProd (connected_top (V := W))).vertexMetric
    HasGromovProductBound (V × W) 1 := by
  classical
  let := t.connected.vertexMetric
  let := (t.connected.boxProd (connected_top (V := W))).vertexMetric
  rw [← zero_add (1 : ℝ)]
  refine t.hasGromovProductBound.of_dist_le_add Prod.fst ?_ ?_
  · intro x y
    change (D.dist x.1 y.1 : ℝ) ≤ (D □ (⊤ : SimpleGraph W)).dist x y
    rw [t.connected.dist_boxProd connected_top]
    exact_mod_cast Nat.le_add_right _ _
  · intro x y
    change ((D □ (⊤ : SimpleGraph W)).dist x y : ℝ) ≤ (D.dist x.1 y.1 : ℝ) + 1
    rw [t.connected.dist_boxProd connected_top, dist_top]
    split <;> simp

/-- A single edge in each factor supplies a square attaining the bound. -/
theorem ladder_bound_iff {a b : V} (hab : D.Adj a b) (δ : ℝ) :
    let := (t.connected.boxProd (connected_top (V := Bool))).vertexMetric
    HasGromovProductBound (V × Bool) δ ↔ 1 ≤ δ := by
  let := (t.connected.boxProd (connected_top (V := Bool))).vertexMetric
  refine ⟨fun h ↦ ?_, fun hd ↦ t.complete_factor_bound.mono hd⟩
  have hs := hasGromovProductBound_iff_four_point.mp h (a, false) (b, false) (b, true) (a, true)
  have he (x y : V × Bool) : Dist.dist x y =
      ((D.dist x.1 y.1 + (⊤ : SimpleGraph Bool).dist x.2 y.2 : ℕ) : ℝ) :=
    congrArg Nat.cast (t.connected.dist_boxProd connected_top x y)
  simp only [he, dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hab.symm,
    dist_self, dist_top] at hs
  norm_num at hs
  linarith

end IsTree

end SimpleGraph
