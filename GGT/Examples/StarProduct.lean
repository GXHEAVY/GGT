/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.FactorGate
public import GGT.Tree.WallEnds
public import GGT.Metric.Graph
public import GGT.Metric.QuasiIsometry
public import GGT.Examples.LineWallEnds
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith

/-!
# A quasi-isometry that loses a vertex end

**Source.** Krön, [Example 5, Figure 5d](https://arxiv.org/pdf/math/0010033#page=12),
uses a chain of infinite cliques. We use a Cartesian product with a star
to keep median structure and a gate projection. All ends here use finite vertex cuts.
For quasi-isometry see Löh,
[Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97).
-/

@[expose] public section

open SimpleGraph Set SimpleGraph.WallDual

namespace StarProduct

variable {V U ι : Type*} {D : SimpleGraph V}

theorem no_end (o : U) : IsEmpty (starGraph o).end := by
  refine ⟨fun e ↦ ?_⟩
  let K : Finset U := {o}
  obtain ⟨x, hx⟩ := (end_component_infinite e K).nonempty
  apply end_component_infinite e K
  apply (Set.finite_singleton x).subset
  intro y hy
  have eq := ComponentCompl.eq_of_mem (D := starGraph o) (K := (K : Set U)) id
    (fun a b ha hb h ↦ by
      rcases (starGraph_adj.mp h).2 with h | h
      · exact (ha (Finset.mem_singleton.mpr h)).elim
      · exact (hb (Finset.mem_singleton.mpr h)).elim) hy hx
  exact eq

theorem no_boundary (o : U) : IsEmpty (Boundary ((starGraph o).edgeWalls o)) :=
  ⟨fun b ↦ (no_end o).false (b.toEnd ((isTree_starGraph o).isWallMap_edgeWalls o)
    (isTree_starGraph o).isMedianGraph)⟩

theorem project_boundary [Nonempty V] (W : V → Set ι) (o : U) :
    ∀ b : Boundary (productWalls W ((starGraph o).edgeWalls o)),
      gateRow (productWalls W ((starGraph o).edgeWalls o)) (univ ×ˢ {o}) b.val ∉
        range (productWalls W ((starGraph o).edgeWalls o)) :=
  (gateRow_slice_iff _ _ o).mpr (no_boundary o)

theorem dominates_center [Infinite V] [Infinite U] (c : D.Connected)
    (o : U) (e : (D □ starGraph o).end) (a : V) : DominatesEnd (a, o) e := by
  apply dominatesEnd_iff.mpr
  apply c.approachesEnd_boxProd (connected_starGraph o)
  have hi : Function.Injective (Prod.mk a : U → V × U) := fun _ _ h ↦ (Prod.mk.inj h).2
  apply ((finite_singleton o).infinite_compl.image hi.injOn).mono
  rintro _ ⟨y, hy, rfl⟩
  exact boxProd_adj_right.mpr (starGraph_center_adj (Ne.symm hy))

theorem dist_center (o y : U) : (starGraph o).dist y o ≤ 1 := by
  by_cases he : o = y
  · simp [he]
  · exact (dist_eq_one_iff_adj.mpr (starGraph_center_adj' he)).le

theorem displacement (c : D.Connected) (o : U) (x : V × U) :
    (D □ starGraph o).dist x (sliceGate o x) ≤ 1 := by
  rw [c.dist_boxProd (connected_starGraph o)]
  simpa [sliceGate] using dist_center o x.2

theorem quasiIsometry_fst (c : D.Connected) (o : U) :
    let := c.vertexMetric
    let := (c.boxProd (connected_starGraph o)).vertexMetric
    Metric.QuasiIsometry (Prod.fst : V × U → V) := by
  intro _ _
  refine ⟨⟨1, 2, le_rfl, by norm_num, fun x y ↦ ?_⟩,
    0, le_rfl, fun y ↦ ⟨(y, o), by simp⟩⟩
  have h := (connected_starGraph o).dist_triangle (u := x.2) (v := o) (w := y.2)
  rw [SimpleGraph.dist_comm (u := o) (v := y.2)] at h
  have hd : ((starGraph o).dist x.2 y.2 : ℝ) ≤ 2 := by
    exact_mod_cast h.trans (Nat.add_le_add (dist_center o _) (dist_center o _))
  change (D.dist x.1 y.1 : ℝ) ≤ 1 * ((D □ starGraph o).dist x y : ℝ) + 2 ∧
    ((D □ starGraph o).dist x y : ℝ) ≤ 1 * (D.dist x.1 y.1 : ℝ) + 2
  rw [c.dist_boxProd (connected_starGraph o), Nat.cast_add]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((starGraph o).dist x.2 y.2)]

open PeriodicLine

theorem ends_differ (o : ℕ) :
    Nat.card (line □ starGraph o).end = 1 ∧ Nat.card line.end = 2 :=
  ⟨connected.card_ends_boxProd (connected_starGraph o), card_ends⟩

end StarProduct
