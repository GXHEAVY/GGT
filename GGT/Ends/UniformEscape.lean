/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.OneEnded
public import GGT.Metric.UniformEscape
public import GGT.Metric.GraphTriangles

/-!
# Escape from balls using distinct ends

**Source.** Jörg Lehnert, [*Some remarks on depth of dead ends in groups*,
Theorem 2](https://arxiv.org/pdf/math/0703636#page=4). We first keep the
point of escape fixed and allow the centre of the ball to vary.
-/

public section

namespace SimpleGraph

open Opposite Set

variable {V : Type*} {D : SimpleGraph V}

theorem Walk.meets_cut {K : Set V} {C : D.ComponentCompl K} {x z : V}
    (w : D.Walk x z) (hx : x ∉ C) (hz : z ∈ C) :
    ∃ p ∈ w.support, p ∈ K := by
  by_contra! h
  apply hx
  clear hx
  induction w with
  | nil => exact hz
  | cons ha w ih =>
    exact ComponentCompl.mem_of_adj _ _ (ih hz (fun p hp ↦ h p (by simp [hp])))
      (h _ (by simp)) ha.symm

/-- A cut contained in the radius-r ball about o gives escape from o in
at most 2r + 1 steps, for any centre outside an infinite component. -/
theorem Connected.escape_of_cut (c : D.Connected) [D.LocallyFinite]
    {K : Set V} {C : D.ComponentCompl K} {x o : V} {r : ℕ}
    (hr : ∀ p ∈ K, D.dist p o ≤ r) (hi : C.supp.Infinite) (hx : x ∉ C) :
    ∃ y, D.dist y o ≤ 2 * r + 1 ∧ D.dist x o < D.dist x y := by
  obtain ⟨z, hz, hfar⟩ := hi.exists_notMem_finite (c.finite_closedBall o (2 * r))
  change ¬D.dist z o ≤ 2 * r at hfar
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x z
  obtain ⟨p, hp, hk⟩ := w.meets_cut hx hz
  have he := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hw hp)
  have hpo := hr p hk
  have ht := c.dist_triangle (u := z) (v := p) (w := o)
  rw [dist_comm (u := z) (v := p)] at ht
  obtain ⟨u, hu⟩ := c.exists_walk_length_eq_dist p z
  let y := u.getVert (r + 1)
  have hy : D.dist p y = r + 1 := c.dist_getVert_of_shortest hu (by omega)
  have hyz : D.dist p y + D.dist y z = D.dist p z :=
    c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hu (u.getVert_mem_support _))
  refine ⟨y, ?_, ?_⟩
  · have := c.dist_triangle (u := y) (v := p) (w := o)
    rw [dist_comm (u := y) (v := p)] at this
    omega
  · have h₁ := c.dist_triangle (u := x) (v := p) (w := o)
    have h₂ := c.dist_triangle (u := x) (v := y) (w := z)
    omega

theorem Connected.escape_of_multiple_ends (c : D.Connected) [D.LocallyFinite]
    (h : Nontrivial D.end) (o : V) :
    ∃ R : ℕ, ∀ x, ∃ y, D.dist y o ≤ R ∧ D.dist x o < D.dist x y := by
  obtain ⟨e, f, hne⟩ := h
  obtain ⟨K, hd⟩ := exists_disjoint_components hne
  obtain ⟨r, hr⟩ := (K.finite_toSet.image (fun p ↦ D.dist p o)).bddAbove
  have hb : ∀ p ∈ (K : Set V), D.dist p o ≤ r := fun p hp ↦ hr ⟨p, hp, rfl⟩
  refine ⟨2 * r + 1, fun x ↦ ?_⟩
  by_cases hx : x ∈ (e.val (op K)).supp
  · exact c.escape_of_cut hb (end_component_infinite f K) (Set.disjoint_left.mp hd hx)
  exact c.escape_of_cut hb (end_component_infinite e K) hx

end SimpleGraph

namespace Group.Generators

open SimpleGraph Set

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

theorem uniformEscape_of_multiple_ends (h : Nontrivial (mulCayley (range P.val)).end) :
    ∃ R, P.HasUniformEscape R := by
  let := P.mulCayley_locallyFinite
  obtain ⟨R, hR⟩ := P.mulCayley_connected.escape_of_multiple_ends h 1
  refine ⟨R, fun g ↦ ?_⟩
  simpa only [mulCayley_dist, inv_inv, mul_one, wordLength_inv] using hR g⁻¹

theorem HasUnboundedDepth.oneEnded {P : Generators G ι}
    (h : P.HasUnboundedDepth) : OneEnded G := by
  have := h.infinite
  let := P.mulCayley_locallyFinite
  rcases subsingleton_or_nontrivial (mulCayley (range P.val)).end with he | he
  · exact P.oneEnded_iff.mpr (Nat.card_eq_one_iff_unique.mpr
      ⟨he, P.mulCayley_connected.exists_end⟩)
  obtain ⟨R, hR⟩ := P.uniformEscape_of_multiple_ends he
  exact (h.not_uniform R hR).elim

end Group.Generators
