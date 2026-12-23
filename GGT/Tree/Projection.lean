/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Interval

/-!
# Projections and medians of vertices in a tree

**Sources.** Druţu and Kapovich, *Geometric Group Theory*,
[§6.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=197) for medians and
[§11.7](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=401) for projections.
We prove an exact projection property for nonempty convex vertex sets in a tree.
-/

public section

namespace SimpleGraph.IsTree

variable {V : Type*} {D : SimpleGraph V} {s : Set V} (t : D.IsTree)
include t

theorem vertexInterval_convex (x y : V) {a b : V}
    (ha : a ∈ D.vertexInterval x y) (hb : b ∈ D.vertexInterval x y) :
    D.vertexInterval a b ⊆ D.vertexInterval x y := by
  intro w hw
  rcases t.vertexInterval_subset a x b hw with h | h
  · rw [vertexInterval_comm] at h
    exact t.connected.mem_vertexInterval_of_mem_left ha h
  · exact t.connected.mem_vertexInterval_of_mem_left hb h

/-- The nearest vertex in a convex set lies on every path from the point to the set. -/
theorem mem_interval_of_nearest
    (hc : ∀ a ∈ s, ∀ b ∈ s, D.vertexInterval a b ⊆ s)
    {z m : V} (hm : m ∈ s) (hmin : ∀ a ∈ s, D.dist z m ≤ D.dist z a)
    (y : V) (hy : y ∈ s) : m ∈ D.vertexInterval z y := by
  by_cases he : m = z
  · simp [he, t.connected.mem_vertexInterval]
  obtain ⟨p, hp, _⟩ := t.existsUnique_path m z
  have ha : D.Adj m p.snd := Walk.adj_snd (fun h ↦ he h.eq)
  have hq : p.snd ∈ D.vertexInterval m z :=
    (t.mem_vertexInterval_iff hp).mpr (p.getVert_mem_support 1)
  have hstep := t.connected.mem_vertexInterval.mp hq
  rw [dist_eq_one_iff_adj.mpr ha, dist_comm (u := m) (v := z),
    dist_comm (u := p.snd) (v := z)] at hstep
  have ho : p.snd ∉ D.vertexInterval m y := by
    intro h
    have := hmin _ (hc m hm y hy h)
    omega
  have hz := (t.vertexInterval_subset m y z hq).resolve_left ho
  rw [t.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr ha] at ho
  rw [t.connected.mem_vertexInterval, dist_comm (u := p.snd) (v := z),
    dist_comm (u := y) (v := z), dist_comm (u := y) (v := p.snd)] at hz
  have hd := t.dist_eq_dist_add_one_of_adj y ha
  rw [dist_comm (u := y) (v := m), dist_comm (u := y) (v := p.snd)] at hd
  rw [t.connected.mem_vertexInterval]
  omega

/-- Every nonempty convex set of vertices has a unique nearest vertex to any point. -/
theorem existsUnique_nearest (hs : s.Nonempty)
    (hc : ∀ a ∈ s, ∀ b ∈ s, D.vertexInterval a b ⊆ s) (z : V) :
    ∃! m, m ∈ s ∧ ∀ a ∈ s, D.dist z m ≤ D.dist z a := by
  classical
  have hex : ∃ n, ∃ a ∈ s, D.dist z a = n :=
    ⟨_, hs.choose, hs.choose_spec, rfl⟩
  obtain ⟨m, hm, he⟩ := Nat.find_spec hex
  have hmin : ∀ a ∈ s, D.dist z m ≤ D.dist z a := by
    intro a ha
    rw [he]
    exact Nat.find_min' hex ⟨a, ha, rfl⟩
  refine ⟨m, ⟨hm, hmin⟩, fun a ha ↦ ?_⟩
  have hg := t.connected.mem_vertexInterval.mp (t.mem_interval_of_nearest hc hm hmin a ha.1)
  have := ha.2 m hm
  exact (t.connected.dist_eq_zero_iff.mp (show D.dist m a = 0 by omega)).symm

/-- Projecting two points onto the same convex set cannot increase distance. -/
theorem dist_nearest_le (hc : ∀ a ∈ s, ∀ b ∈ s, D.vertexInterval a b ⊆ s)
    {x y a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (hx : ∀ v ∈ s, D.dist x a ≤ D.dist x v) (hy : ∀ v ∈ s, D.dist y b ≤ D.dist y v) :
    D.dist a b ≤ D.dist x y := by
  have h₁ := t.connected.mem_vertexInterval.mp (t.mem_interval_of_nearest hc ha hx b hb)
  have h₂ := t.connected.mem_vertexInterval.mp (t.mem_interval_of_nearest hc hb hy a ha)
  have h₃ := t.connected.dist_triangle (u := x) (v := y) (w := b)
  have h₄ := t.connected.dist_triangle (u := y) (v := x) (w := a)
  rw [dist_comm (u := b) (v := a)] at h₂
  rw [dist_comm (u := y) (v := x)] at h₄
  omega

/-- The three pairwise intervals meet in a unique vertex, the centre of the tripod. -/
theorem existsUnique_median (x y z : V) :
    ∃! m, m ∈ D.vertexInterval x y ∧ m ∈ D.vertexInterval z x ∧ m ∈ D.vertexInterval z y := by
  have hc := fun a ha b hb ↦ t.vertexInterval_convex x y (a := a) (b := b) ha hb
  have hx : x ∈ D.vertexInterval x y := by simp [t.connected.mem_vertexInterval]
  have hy : y ∈ D.vertexInterval x y := by simp [t.connected.mem_vertexInterval]
  obtain ⟨m, ⟨hm, hmin⟩, hu⟩ := t.existsUnique_nearest ⟨x, hx⟩ hc z
  have hg := t.mem_interval_of_nearest hc hm hmin
  refine ⟨m, ⟨hm, hg x hx, hg y hy⟩, fun a ha ↦ hu a ⟨ha.1, ?_⟩⟩
  intro b hb
  obtain ⟨hxy, hzx, hzy⟩ := ha
  rw [t.connected.mem_vertexInterval, dist_comm (u := x) (v := a)] at hxy
  rw [t.connected.mem_vertexInterval] at hzx hzy hb
  have h₁ := t.connected.dist_triangle (u := z) (v := b) (w := x)
  have h₂ := t.connected.dist_triangle (u := z) (v := b) (w := y)
  rw [dist_comm (u := b) (v := x)] at h₁
  omega

end SimpleGraph.IsTree
