/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphTriangles
public import GGT.GroupAction.GraphOrbit
public import GGT.Ends.QNormal

/-!
# Vertex stabilisers with finite intervals

**Source.** Martínez-Pedroza and Wise,
[Lemma 2.2](https://msp.org/agt/2011/11-1/agt-v11-n1-p12-s.pdf#page=5),
give the intersection theorem for fine graphs. We use only the possible
images of the first edge of a shortest walk. We then apply the
[q-normality criterion](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18).
-/

@[expose] public section

namespace SimpleGraph

open MulAction Subgroup Set
open scoped Pointwise

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}
    (c : D.Connected) (ha : D.InvariantUnder G)
    (hf : ∀ u v, D.Adj u v → Finite (stabilizer G (u, v)))

include c ha hf

/-- Pointwise stabilisers of adjacent pairs suffice, even for actions with inversions. -/
theorem Connected.finite_stabilizer_inf {x y : V} (hne : x ≠ y)
    (hi : (D.vertexInterval x y).Finite) :
    Finite ↥(stabilizer G x ⊓ stabilizer G y) := by
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x y
  let w := p.getVert 1
  have hw := c.mem_vertexInterval_of_shortest hp (p.getVert_mem_support 1)
  have hn : 1 ≤ D.dist x y := c.pos_dist_of_ne hne
  have hd : D.dist x w = 1 := c.dist_getVert_of_shortest hp hn
  have := hf x w (dist_eq_one_iff_adj.mp hd)
  have hs : (↑(stabilizer G x ⊓ stabilizer G y) : Set G).Finite := by
    refine (hi.biUnion fun z _ ↦ finite_smul_fiber G (x, w) (x, z)).subset ?_
    intro g hg
    have hx := mem_stabilizer_iff.mp hg.1
    have hy := mem_stabilizer_iff.mp hg.2
    refine mem_iUnion₂.mpr ⟨g • w, ?_, Prod.ext hx rfl⟩
    rw [c.mem_vertexInterval]
    have he := c.mem_vertexInterval.mp hw
    change D.dist x w + D.dist w y = _ at he
    simpa only [hx, hy] using
      (show D.dist (g • x) (g • w) + D.dist (g • w) (g • y) = D.dist x y by
        rw [ha.dist_smul, ha.dist_smul, he])
  exact hs.to_subtype

/-- A q-normal subgroup fixing a vertex forces the whole group to fix it. -/
theorem Connected.fixed_of_qNormal {x : V} {A : Subgroup G}
    (hi : ∀ y, (D.vertexInterval x y).Finite)
    (hq : A.IsQNormal) (hx : A ≤ stabilizer G x) (g : G) : g • x = x := by
  have h : ⊤ ≤ stabilizer G x := by
    rw [← hq.2, closure_le]
    intro k hk
    apply mem_stabilizer_iff.mpr
    by_contra hn
    have he : MulAut.conj k • A ≤ stabilizer G (k • x) := by
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hx
    have := c.finite_stabilizer_inf ha hf (Ne.symm hn) (hi _)
    have hle := inf_le_inf hx he
    have : Finite ↥(A ⊓ MulAut.conj k • A) :=
      Finite.of_injective _ (Subgroup.inclusion_injective hle)
    exact @_root_.not_finite ↥(A ⊓ MulAut.conj k • A) hk this
  exact mem_stabilizer_iff.mp (h (mem_top g))

end SimpleGraph
