/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Median
public import GGT.Metric.Walls

/-!
# Edge semicubes of median graphs

**Sources.** [Ovchinnikov, Theorem 3.4, (iii) ⇒ (i)](https://arxiv.org/pdf/0704.0010#page=10)
chooses one side of each cut. [Cashen, Proposition 1.3.38 and Corollary 1.3.39](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
describe the walls of median graphs. We prove the crossing rule directly by median
uniqueness and choose the sides missing a fixed vertex.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {u v x y z : V}

/-- The vertices strictly nearer the first endpoint. -/
def semicube (D : SimpleGraph V) (u v : V) : Set V := {z | D.dist z u < D.dist z v}

/-- Label by the sets themselves, so different edges can supply the same label. -/
def edgeSides (D : SimpleGraph V) (o x : V) : Set (Set V) :=
  {s | x ∈ s ∧ o ∉ s ∧ ∃ u v, D.Adj u v ∧ s = D.semicube u v}

theorem IsMedianGraph.edge_dist (g : D.IsMedianGraph) (o : V) (e : D.Adj x y) :
    D.dist o x + 1 = D.dist o y ∨ D.dist o y + 1 = D.dist o x := by
  obtain ⟨m, ⟨hm, hx, hy⟩, _⟩ := g.median x y o
  rw [g.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr e, dist_comm (u := x)] at hm
  rw [g.connected.mem_vertexInterval] at hx hy
  omega

private theorem nearer (g : D.IsMedianGraph) (e : D.Adj u v) (a : D.Adj x y)
    (hx : x ∈ D.semicube u v) (hy : y ∈ D.semicube v u)
    (hz : z ∈ D.semicube u v) : z ∈ D.semicube x y := by
  simp only [semicube, mem_ofPred_eq] at hx hy hz ⊢
  have hu := g.edge_dist u a
  have hv := g.edge_dist v a
  rw [dist_comm (u := u) (v := x), dist_comm (u := u) (v := y)] at hu
  rw [dist_comm (u := v) (v := x), dist_comm (u := v) (v := y)] at hv
  have c := g.connected
  have xu : u ∈ D.vertexInterval x v := by
    rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr e]
    omega
  have vy : y ∈ D.vertexInterval v x := by
    rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr a.symm,
      dist_comm (u := v) (v := y), dist_comm (u := v) (v := x)]
    omega
  have zu : u ∈ D.vertexInterval z v := by
    rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr e]
    have := g.edge_dist z e
    omega
  by_contra hn
  have zy : y ∈ D.vertexInterval z x := by
    rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr a.symm]
    have := g.edge_dist z a
    omega
  obtain ⟨r, ⟨hr, hru, hrx⟩, _⟩ := g.median u x z
  obtain ⟨t, ⟨ht, htv, hty⟩, _⟩ := g.median v y z
  have hr' : D.IsMedianVertex v x z r := by
    rw [vertexInterval_comm] at hr
    refine ⟨?_, c.mem_vertexInterval_of_mem_left zu hru, hrx⟩
    rw [vertexInterval_comm]
    exact c.mem_vertexInterval_of_mem_left xu hr
  have ht' : D.IsMedianVertex v x z t :=
    ⟨c.mem_vertexInterval_of_mem_left vy ht, htv, c.mem_vertexInterval_of_mem_left zy hty⟩
  have he := (g.median v x z).unique hr' ht'
  subst t
  rw [c.mem_vertexInterval] at hr hrx hty zy
  have h := c.dist_triangle (u := u) (v := r) (w := y)
  rw [dist_comm (u := u) (v := y)] at h
  rw [dist_comm (u := u) (v := x)] at hr
  omega

/-- An edge crossing a cut recovers it, including the orientation. -/
theorem IsMedianGraph.semicube_eq (g : D.IsMedianGraph) (e : D.Adj u v) (a : D.Adj x y)
    (hx : x ∈ D.semicube u v) (hy : y ∉ D.semicube u v) :
    D.semicube u v = D.semicube x y := by
  have hy' : y ∈ D.semicube v u := by
    simp only [semicube, mem_ofPred_eq] at hy ⊢
    have := g.edge_dist y e
    omega
  ext z
  refine ⟨nearer g e a hx hy', fun hz ↦ ?_⟩
  by_contra hn
  have hz' : z ∈ D.semicube v u := by
    simp only [semicube, mem_ofPred_eq] at hn ⊢
    have := g.edge_dist z e
    omega
  change D.dist z x < D.dist z y at hz
  exact (not_lt_of_ge hz.le) (nearer g e.symm a.symm hy' hx hz')

private def Crossing (D : SimpleGraph V) : Prop :=
  ∀ u v x y, D.Adj u v → D.Adj x y → x ∈ D.semicube u v → y ∉ D.semicube u v →
    D.semicube u v = D.semicube x y

private theorem edge_side (cross : Crossing D) (a : D.Adj x y) {o : V}
    (ho : o ∈ D.semicube y x) :
    D.edgeSides o x ∆ D.edgeSides o y = {D.semicube x y} ∧
    ∀ z, D.semicube x y ∈ D.edgeSides o z ↔ z ∈ D.semicube x y := by
  have hn : o ∉ D.semicube x y := by
    change D.dist o y < D.dist o x at ho
    exact not_lt_of_ge ho.le
  have mem (z : V) : D.semicube x y ∈ D.edgeSides o z ↔ z ∈ D.semicube x y :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, hn, x, y, a, rfl⟩⟩
  refine ⟨?_, mem⟩
  ext s
  rw [mem_symmDiff, mem_singleton_iff]
  constructor
  · rintro (⟨⟨hx, h, u, v, e, rfl⟩, hy⟩ | ⟨⟨hy, h, u, v, e, rfl⟩, hx⟩)
    · exact cross _ _ _ _ e a hx fun hy' ↦ hy ⟨hy', h, u, v, e, rfl⟩
    · have he := cross _ _ _ _ e a.symm hy fun hx' ↦ hx ⟨hx', h, u, v, e, rfl⟩
      exact (h (he.symm ▸ ho)).elim
  · rintro rfl
    left
    rw [mem, mem]
    simp [semicube, dist_eq_one_iff_adj.mpr a]

private theorem walls_of_crossing (cross : Crossing D)
    (jump : ∀ x y, D.Adj x y → ∀ z, D.dist z x + 1 = D.dist z y ∨ D.dist z y + 1 = D.dist z x)
    (o : V) : D.IsWallMap (D.edgeSides o) := by
  intro x y a
  rcases jump x y a o with h | h
  · obtain ⟨he, hm⟩ := edge_side cross a.symm (o := o) (by
      change D.dist o x < D.dist o y
      omega)
    refine ⟨_, (symmDiff_comm ..).trans he, fun z hz ↦ ?_⟩
    rw [mem_symmDiff, hm, hm]
    right
    rw [dist_comm (u := x), dist_comm (u := y)] at hz
    exact ⟨hz, by simp [semicube]⟩
  · obtain ⟨he, hm⟩ := edge_side cross a (o := o) (by
      change D.dist o y < D.dist o x
      omega)
    refine ⟨_, he, fun z hz ↦ ?_⟩
    rw [mem_symmDiff, hm, hm]
    left
    rw [dist_comm (u := x), dist_comm (u := y)] at hz
    exact ⟨by simp [semicube, dist_eq_one_iff_adj.mpr a], not_lt_of_ge hz.le⟩

/-- Every median graph, finite or infinite, supplies its own exact coordinates. -/
theorem IsMedianGraph.isWallMap_edgeSides (g : D.IsMedianGraph) (o : V) :
    D.IsWallMap (D.edgeSides o) := by
  exact walls_of_crossing (fun _ _ _ _ ↦ g.semicube_eq) (fun _ _ a z ↦ g.edge_dist z a) o

variable {ι : Type*} {W : V → Set ι}

private theorem edge_interval (h : D.IsWallMap W) (c : D.Connected)
    (e : D.Adj u v) {i : ι} (hi : W u ∆ W v = {i}) (z : V) :
    D.dist z u + 1 = D.dist z v ↔ (i ∈ W z ↔ i ∈ W u) := by
  have ht := h.mem_vertexInterval_iff c (x := z) (y := u) (z := v)
  rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr e, hi, disjoint_singleton_right,
    mem_symmDiff] at ht
  tauto

/-- A semicube is read from the single coordinate changed by its edge. -/
theorem IsWallMap.mem_semicube_iff (h : D.IsWallMap W) (c : D.Connected)
    (e : D.Adj u v) {i : ι} (hi : W u ∆ W v = {i}) (z : V) :
    z ∈ D.semicube u v ↔ (i ∈ W z ↔ i ∈ W u) := by
  rw [← edge_interval h c e hi]
  change D.dist z u < D.dist z v ↔ _
  have ht := c.dist_triangle (u := z) (v := u) (w := v)
  rw [dist_eq_one_iff_adj.mpr e] at ht
  omega

private theorem wall_crossing (h : D.IsWallMap W) (c : D.Connected)
    (e : D.Adj u v) (a : D.Adj x y) (hx : x ∈ D.semicube u v) (hy : y ∉ D.semicube u v) :
    D.semicube u v = D.semicube x y := by
  obtain ⟨i, hi, _⟩ := h e
  obtain ⟨j, hj, _⟩ := h a
  rw [h.mem_semicube_iff c e hi] at hx hy
  have he : i = j := by
    rw [← mem_singleton_iff, ← hj, mem_symmDiff]
    tauto
  subst j
  ext z
  rw [h.mem_semicube_iff c e hi, h.mem_semicube_iff c a hj, hx]

/-- Reconstruct exact coordinates from any wall map, discarding constant labels
and forgetting the names and orientations of the remaining ones. -/
theorem IsWallMap.isWallMap_edgeSides (h : D.IsWallMap W) (c : D.Connected) (o : V) :
    D.IsWallMap (D.edgeSides o) := by
  refine walls_of_crossing (fun _ _ _ _ ↦ wall_crossing h c) ?_ o
  intro x y a z
  obtain ⟨i, hi, _⟩ := h a
  have hx : i ∈ W x ∆ W y := hi.symm ▸ mem_singleton i
  rw [mem_symmDiff] at hx
  rw [edge_interval h c a hi, edge_interval h c a.symm ((symmDiff_comm ..).trans hi)]
  tauto

end SimpleGraph
