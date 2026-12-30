/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Metric.GateImage
public import GGT.Metric.Semicube

/-!
# Incident edges and minimal halfspaces

**Source.** Cashen, [Proposition 1.3.38](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
and [Lemmas 1.3.45–46, pp. 193–194](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=193).
We orient the wall towards the vertex. The first edge towards a gate
replaces the separation argument. Our halfspaces allow the full set,
so the minimality criterion assumes a nonempty opposite side.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {v w : V} {s : Set V}

theorem IsMedianGraph.semicube_halfspace (g : D.IsMedianGraph) (e : D.Adj v w) :
    D.IsHalfspace (D.semicube v w) := by
  have h := g.isWallMap_edgeSides v
  obtain ⟨i, hi, _⟩ := h e
  have he : D.semicube v w = WallDual.side (D.edgeSides v) (D.edgeSides v v) i :=
    Set.ext (h.mem_semicube_iff g.connected e hi)
  rw [he]
  exact WallDual.side_halfspace h g.connected _ _

/-- Every halfspace separating the ends of an edge is its oriented semicube. -/
theorem IsHalfspace.eq_semicube (hs : D.IsHalfspace s) (g : D.IsMedianGraph)
    (e : D.Adj v w) (hv : v ∈ s) (hw : w ∉ s) : s = D.semicube v w := by
  ext x
  change x ∈ s ↔ D.dist x v < D.dist x w
  rcases g.edge_dist x e with h | h
  · have hx : x ∈ s := by
      by_contra hn
      exact (hs.2 x hn w hw (show v ∈ D.vertexInterval x w by
        rw [g.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr e]
        exact h)) hv
    exact iff_of_true hx (by omega)
  · have hx : x ∉ s := fun ha ↦ hw (hs.1 x ha v hv (show w ∈ D.vertexInterval x v by
      rw [g.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr e.symm]
      exact h))
    exact iff_of_false hx (by omega)

theorem IsMedianGraph.unique_halfspace (g : D.IsMedianGraph) (e : D.Adj v w) :
    ∃! t, D.IsHalfspace t ∧ v ∈ t ∧ w ∉ t := by
  refine ⟨D.semicube v w, ⟨g.semicube_halfspace e, ?_, ?_⟩,
    fun _ ht ↦ ht.1.eq_semicube g e ht.2.1 ht.2.2⟩ <;>
    simp [semicube, dist_eq_one_iff_adj.mpr e]

/-- At each inner boundary point the other endpoint is the gate to the opposite side. -/
theorem IsHalfspace.gate_of_crossing (hs : D.IsHalfspace s) (g : D.IsMedianGraph)
    (e : D.Adj v w) (hv : v ∈ s) (hw : w ∉ s) : D.IsGate sᶜ v w := by
  obtain ⟨a, ha, _⟩ := g.existsUnique_gate ⟨w, hw⟩ hs.2 v
  have hn : D.dist v a ≠ 0 := fun h ↦ ha.1 ((g.connected.dist_eq_zero_iff.mp h) ▸ hv)
  have he := ha.eq_of_nearest g.connected (b := w) hw (by
    rw [dist_eq_one_iff_adj.mpr e]
    omega)
  exact he ▸ ha

/-- Neighbours index the halfspaces whose inner boundary contains the vertex. -/
theorem IsMedianGraph.bijOn_semicube (g : D.IsMedianGraph) (v : V) :
    BijOn (D.semicube v) (D.neighborSet v) {t | D.IsHalfspace t ∧ v ∈ D.innerBoundary t} := by
  have side (w : V) (e : D.Adj v w) : v ∈ D.semicube v w ∧ w ∉ D.semicube v w := by
    simp [semicube, dist_eq_one_iff_adj.mpr e]
  refine ⟨fun w e ↦ ⟨g.semicube_halfspace e, (side w e).1, w, (side w e).2, e⟩, ?_, ?_⟩
  · intro w e u f he
    have h := g.semicube_halfspace e
    have hu : u ∉ D.semicube v w := he.symm ▸ (side u f).2
    exact (g.existsUnique_gate ⟨w, (side w e).2⟩ h.2 v).unique
      (h.gate_of_crossing g e (side w e).1 (side w e).2) (h.gate_of_crossing g f (side w e).1 hu)
  · rintro t ⟨ht, hv, w, hw, e⟩
    exact ⟨w, e, (ht.eq_semicube g e hv hw).symm⟩

/-- A proper halfspace through v contains a semicube from an edge at v. -/
theorem IsHalfspace.exists_semicube_subset (hs : D.IsHalfspace s) (g : D.IsMedianGraph)
    (hv : v ∈ s) (hne : sᶜ.Nonempty) : ∃ w, D.Adj v w ∧ D.semicube v w ⊆ s := by
  obtain ⟨a, ha, _⟩ := g.existsUnique_gate hne hs.2 v
  obtain ⟨p, hp⟩ := g.connected.exists_walk_length_eq_dist v a
  cases p with
  | nil => exact (ha.1 hv).elim
  | @cons _ w _ e p =>
    refine ⟨w, e, ?_⟩
    intro x hx
    by_contra hn
    have he := ha.dist_add g.connected (b := x) hn
    have ht := g.connected.dist_triangle (u := w) (v := a) (w := x)
    rw [Walk.length_cons] at hp
    have := SimpleGraph.dist_le p
    change D.dist x v < D.dist x w at hx
    rw [dist_comm (u := x) (v := v), dist_comm (u := x) (v := w)] at hx
    omega

/-- For a proper side, minimality among all halfspaces containing v is equivalent
to membership in its inner boundary. -/
theorem IsHalfspace.minimal_iff_mem_innerBoundary (hs : D.IsHalfspace s)
    (g : D.IsMedianGraph) (hne : sᶜ.Nonempty) :
    Minimal (fun t ↦ D.IsHalfspace t ∧ v ∈ t) s ↔ v ∈ D.innerBoundary s := by
  constructor
  · rintro ⟨⟨_, hv⟩, hmin⟩
    obtain ⟨w, e, hsub⟩ := hs.exists_semicube_subset g hv hne
    have h := hmin ⟨g.semicube_halfspace e, by simp [semicube, dist_eq_one_iff_adj.mpr e]⟩ hsub
    exact ⟨hv, w, fun hw ↦ (by simp [semicube] : w ∉ D.semicube v w) (h hw), e⟩
  · rintro ⟨hv, w, hw, e⟩
    refine ⟨⟨hs, hv⟩, ?_⟩
    rintro t ⟨ht, hvt⟩ hsub
    exact le_of_eq ((g.unique_halfspace e).unique ⟨hs, hv, hw⟩
      ⟨ht, hvt, fun h ↦ hw (hsub h)⟩)

end SimpleGraph
