/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Graph

/-!
# Orbits of groups acting on graphs

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111).
For a locally finite graph, finitely many vertex orbits give coarse density.
A finite stabiliser gives finiteness of the set of elements moving a vertex a
bounded distance. We separate the two hypotheses.
-/

@[expose] public section

open Set MulAction

/-- Finite stabilisers give finite fibres of the orbit map. -/
theorem MulAction.finite_smul_fiber {V : Type*} (G : Type*) [Group G] [MulAction G V]
    (o x : V) [Finite (stabilizer G o)] : {g : G | g • o = x}.Finite := by
  by_cases h : ∃ g : G, g • o = x
  · obtain ⟨g, rfl⟩ := h
    refine (finite_range fun k : stabilizer G o ↦ g * k.val).subset ?_
    intro u hu
    have hk : g⁻¹ * u ∈ stabilizer G o := by
      rw [mem_stabilizer_iff, mul_smul, show u • o = g • o from hu, inv_smul_smul]
    exact ⟨⟨_, hk⟩, mul_inv_cancel_left _ _⟩
  · push Not at h
    simp [h]

namespace SimpleGraph

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}

/-- The group action on the vertex set preserves adjacency. -/
def InvariantUnder (D : SimpleGraph V) (G : Type*) [Group G] [MulAction G V] : Prop :=
  ∀ (g : G) (x y : V), D.Adj (g • x) (g • y) ↔ D.Adj x y

namespace InvariantUnder

/-- For a group action, preserving adjacency in one direction suffices. -/
theorem of_smul_adj (h : ∀ (g : G) (x y : V), D.Adj x y → D.Adj (g • x) (g • y)) :
    D.InvariantUnder G :=
  fun g x y ↦ ⟨fun ha ↦ by simpa using h g⁻¹ _ _ ha, h g x y⟩

variable (ha : D.InvariantUnder G)

include ha

theorem dist_smul (g : G) (x y : V) : D.dist (g • x) (g • y) = D.dist x y :=
  let e : D ≃g D := { toEquiv := MulAction.toPerm g, map_rel_iff' := ha g _ _ }
  e.dist_eq x y

theorem dist_orbit (g h : G) (x : V) :
    D.dist ((g⁻¹ * h) • x) x = D.dist (h • x) (g • x) := by
  rw [← ha.dist_smul g, ← mul_smul, mul_inv_cancel_left]

/-- For a connected graph a finite family of orbit representatives gives a uniform
    distance to any one orbit. -/
theorem exists_radius [Finite (orbitRel.Quotient G V)] (o : V) :
    ∃ R : ℕ, ∀ x : V, ∃ g : G, D.dist (g • o) x ≤ R := by
  obtain ⟨R, hR⟩ := (finite_range fun q : orbitRel.Quotient G V ↦ D.dist o q.out).bddAbove
  refine ⟨R, fun x ↦ ?_⟩
  let q := Quotient.mk (orbitRel G V) x
  have h : orbitRel G V x q.out := Quotient.exact (Quotient.out_eq q).symm
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  exact (congrArg (D.dist (g • o)) hg.symm).trans_le
    ((ha.dist_smul g o q.out).trans_le (hR (mem_range_self q)))

/-- Coarse density bounds the size of all balls by a single enlarged ball. -/
theorem uniform_ball_bound (c : D.Connected) [D.LocallyFinite] (o : V)
    {R : ℕ} (hd : ∀ x : V, ∃ g : G, D.dist (g • o) x ≤ R) (r : ℕ) (x : V) :
    {y | D.dist y x ≤ r}.ncard ≤ {y | D.dist y o ≤ r + R}.ncard := by
  obtain ⟨g, hg⟩ := hd x
  refine ncard_le_ncard_of_injOn (MulAction.toPerm g⁻¹) ?_
    (MulAction.toPerm g⁻¹).injective.injOn (c.finite_closedBall o _)
  intro y hy
  change D.dist (g⁻¹ • y) o ≤ r + R
  rw [← ha.dist_smul g, smul_inv_smul]
  rw [dist_comm] at hg
  exact c.dist_triangle.trans (Nat.add_le_add hy hg)

end InvariantUnder

/-- The elements with bounded displacement form a finite union of finite fibres
of the orbit map. No assumption on the number of orbits is needed. -/
theorem Connected.finite_displacement (c : D.Connected) [D.LocallyFinite]
    (o : V) [Finite (stabilizer G o)] (r : ℕ) : {g : G | D.dist (g • o) o ≤ r}.Finite := by
  refine ((c.finite_closedBall o r).biUnion (fun x _ ↦ MulAction.finite_smul_fiber G o x)).subset ?_
  intro g hg
  exact mem_biUnion (x := g • o) hg rfl

end SimpleGraph
