/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.MedianProduct

/-!
# Checking an embedding into a Cartesian product

**Source.** Bandelt, Chepoi and Eppstein,
[Theorem 1, p. 9](https://arxiv.org/pdf/1005.1721#page=9) characterise graphs
that admit isometric embeddings into two trees. Here we test a given map,
using interval preservation in each coordinate. The factors need only be connected.
-/

@[expose] public section

namespace SimpleGraph

variable {V U T : Type*} {D : SimpleGraph V} {H : SimpleGraph U} {K : SimpleGraph T}

/-- An edge map preserving betweenness preserves the length of a shortest walk.
It suffices to test the first step towards each destination. -/
theorem Connected.dist_map_of_step (c : D.Connected) (d : H.Connected) (f : V → U)
    (edge : ∀ ⦃x y⦄, D.Adj x y → H.Adj (f x) (f y))
    (step : ∀ ⦃x y z⦄, D.Adj x y → D.dist y z < D.dist x z →
      f y ∈ H.vertexInterval (f x) (f z)) (x z : V) :
    H.dist (f x) (f z) = D.dist x z := by
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x z
  induction p with
  | nil => simp
  | @cons x y z a p ih =>
    rw [Walk.length_cons] at hp
    have he := c.dist_triangle (u := x) (v := y) (w := z)
    rw [dist_eq_one_iff_adj.mpr a] at he
    have := dist_le p
    have hf := d.mem_vertexInterval.mp (step a (z := z) (by omega))
    rw [dist_eq_one_iff_adj.mpr (edge a), ih (by omega)] at hf
    omega

/-- Check a proposed product embedding by one-edge moves and progress
towards each target in both factors. A coordinate may stay still. -/
theorem Connected.dist_boxProd_map_iff (c : D.Connected) (d : H.Connected)
    (e : K.Connected) (f : V → U × T) :
    (∀ x z, (H □ K).dist (f x) (f z) = D.dist x z) ↔
    (∀ ⦃x y⦄, D.Adj x y → (H □ K).Adj (f x) (f y)) ∧
    ∀ ⦃x y z⦄, D.Adj x y → D.dist y z < D.dist x z →
      (f y).1 ∈ H.vertexInterval (f x).1 (f z).1 ∧
      (f y).2 ∈ K.vertexInterval (f x).2 (f z).2 := by
  constructor
  · intro h
    refine ⟨fun x y a ↦ dist_eq_one_iff_adj.mp ((h x y).trans (dist_eq_one_iff_adj.mpr a)),
      fun x y z a hlt ↦ ?_⟩
    apply (d.mem_vertexInterval_boxProd e).mp
    rw [(d.boxProd e).mem_vertexInterval, h, h, h, dist_eq_one_iff_adj.mpr a]
    have := c.dist_triangle (u := x) (v := y) (w := z)
    rw [dist_eq_one_iff_adj.mpr a] at this
    omega
  · rintro ⟨edge, step⟩
    exact c.dist_map_of_step (d.boxProd e) f edge fun _ _ _ a hlt ↦
      (d.mem_vertexInterval_boxProd e).mpr (step a hlt)

end SimpleGraph
