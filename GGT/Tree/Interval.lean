/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Intervals of vertices in a tree

**Sources.** Druţu and Kapovich, *Geometric Group Theory*,
[§6.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=197) and Löh,
[§6.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173).
We work with vertices. Every side of a tree triangle lies in the union of the other two.
-/

@[expose] public section

namespace SimpleGraph

open Set

variable {V : Type*} {D : SimpleGraph V} {x y z w : V}

/-- Vertices on shortest walks between the endpoints. The reachability condition
excludes pairs in different components, where natural distance defaults to zero. -/
def vertexInterval (D : SimpleGraph V) (x y : V) : Set V :=
  {z | D.Reachable x y ∧ D.dist x z + D.dist z y = D.dist x y}

theorem Connected.mem_vertexInterval (c : D.Connected) :
    z ∈ D.vertexInterval x y ↔ D.dist x z + D.dist z y = D.dist x y :=
  and_iff_right (c x y)

theorem vertexInterval_comm (D : SimpleGraph V) (x y : V) :
    D.vertexInterval x y = D.vertexInterval y x := by
  ext z
  simp only [vertexInterval, mem_ofPred_eq, reachable_comm (u := x) (v := y),
    dist_comm (u := x) (v := z), dist_comm (u := z) (v := y),
    dist_comm (u := x) (v := y), add_comm]

theorem Connected.mem_vertexInterval_of_mem_left (c : D.Connected)
    (hy : y ∈ D.vertexInterval x z) (hw : w ∈ D.vertexInterval x y) :
    w ∈ D.vertexInterval x z := by
  rw [c.mem_vertexInterval] at *
  have := c.dist_triangle (u := w) (v := y) (w := z)
  have := c.dist_triangle (u := x) (v := w) (w := z)
  omega

namespace IsTree

variable (t : D.IsTree)
include t

theorem length_eq_dist {p : D.Walk x y} (hp : p.IsPath) : p.length = D.dist x y := by
  obtain ⟨q, hq, he⟩ := t.connected.exists_path_of_dist x y
  rwa [(t.existsUnique_path x y).unique hp hq]

theorem mem_vertexInterval_iff {p : D.Walk x y} (hp : p.IsPath) :
    z ∈ D.vertexInterval x y ↔ z ∈ p.support := by
  rw [t.connected.mem_vertexInterval]
  constructor
  · intro he
    obtain ⟨q, _, hq⟩ := t.connected.exists_path_of_dist x z
    obtain ⟨r, _, hr⟩ := t.connected.exists_path_of_dist z y
    have h := (q.append r).isPath_of_length_eq_dist (by rw [Walk.length_append, hq, hr, he])
    rw [(t.existsUnique_path x y).unique hp h, Walk.mem_support_append_iff]
    exact Or.inl q.end_mem_support
  · intro h
    obtain ⟨q, r, hq, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp h
    rw [← t.length_eq_dist hq, ← t.length_eq_dist hr, ← t.length_eq_dist hp, Walk.length_append]

/-- A tree triangle is zero-slim in the vertex metric. -/
theorem vertexInterval_subset (x y z : V) :
    D.vertexInterval x z ⊆ D.vertexInterval x y ∪ D.vertexInterval y z := by
  classical
  obtain ⟨p, hp, _⟩ := t.existsUnique_path x y
  obtain ⟨q, hq, _⟩ := t.existsUnique_path y z
  intro w hw
  rw [t.mem_vertexInterval_iff (p.append q).bypass_isPath] at hw
  rw [mem_union, t.mem_vertexInterval_iff hp, t.mem_vertexInterval_iff hq,
    ← Walk.mem_support_append_iff]
  exact (p.append q).support_bypass_subset_support hw

/-- Two neighbours closer to the same root must coincide. -/
theorem parent_unique (o : V) (hy : D.Adj x y) (hz : D.Adj x z)
    (ly : D.dist o y < D.dist o x) (lz : D.dist o z < D.dist o x) : y = z := by
  obtain ⟨p, hp, _⟩ := t.existsUnique_path o x
  have e (a : V) (h : D.Adj x a) (l : D.dist o a < D.dist o x) : a = p.penultimate := by
    apply t.isAcyclic.eq_penultimate_of_adj_end hp h
    rw [← t.mem_vertexInterval_iff hp, t.connected.mem_vertexInterval,
      dist_eq_one_iff_adj.mpr h.symm]
    have := t.dist_eq_dist_add_one_of_adj o h
    omega
  exact (e y hy ly).trans (e z hz lz).symm

end IsTree
end SimpleGraph
