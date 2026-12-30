/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Median
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Medians in Cartesian products

**Source.** Bottinelli and Kaiser,
[§3, after Definition 3.1, p. 126](https://archive.intlpress.com/site/pub/files/_fulltext/journals/hha/2021/0023/0002/HHA-2021-0023-0002-a007.pdf#page=6)
observe that the intervals factor and Cartesian products preserve median graphs.
We include triples with repeated vertices.
-/

@[expose] public section

namespace SimpleGraph

variable {V U : Type*} {D : SimpleGraph V} {H : SimpleGraph U}
  {x y z m : V × U}

theorem Connected.dist_boxProd (c : D.Connected) (d : H.Connected) (x y : V × U) :
    (D □ H).dist x y = D.dist x.1 y.1 + H.dist x.2 y.2 := by
  change ((D □ H).edist x y).toNat = _
  rw [edist_boxProd, ← (c x.1 y.1).coe_dist_eq_edist,
    ← (d x.2 y.2).coe_dist_eq_edist, ← Nat.cast_add, ENat.toNat_natCast]

theorem Connected.mem_vertexInterval_boxProd (c : D.Connected) (d : H.Connected) :
    m ∈ (D □ H).vertexInterval x y ↔
      m.1 ∈ D.vertexInterval x.1 y.1 ∧ m.2 ∈ H.vertexInterval x.2 y.2 := by
  rw [(c.boxProd d).mem_vertexInterval, c.mem_vertexInterval, d.mem_vertexInterval,
    c.dist_boxProd d, c.dist_boxProd d, c.dist_boxProd d]
  have h₁ := c.dist_triangle (u := x.1) (v := m.1) (w := y.1)
  have h₂ := d.dist_triangle (u := x.2) (v := m.2) (w := y.2)
  omega

theorem Connected.isMedianVertex_boxProd (c : D.Connected) (d : H.Connected) :
    (D □ H).IsMedianVertex x y z m ↔
      D.IsMedianVertex x.1 y.1 z.1 m.1 ∧ H.IsMedianVertex x.2 y.2 z.2 m.2 := by
  simp only [IsMedianVertex, c.mem_vertexInterval_boxProd d]
  tauto

theorem IsMedianGraph.boxProd (g : D.IsMedianGraph) (h : H.IsMedianGraph) :
    (D □ H).IsMedianGraph := by
  refine ⟨g.connected.boxProd h.connected, fun x y z ↦ ?_⟩
  obtain ⟨a, ha, ua⟩ := g.median x.1 y.1 z.1
  obtain ⟨b, hb, ub⟩ := h.median x.2 y.2 z.2
  refine ⟨(a, b), (g.connected.isMedianVertex_boxProd h.connected).mpr ⟨ha, hb⟩, ?_⟩
  intro n hn
  obtain ⟨h₁, h₂⟩ := (g.connected.isMedianVertex_boxProd h.connected).mp hn
  exact Prod.ext (ua _ h₁) (ub _ h₂)

end SimpleGraph
