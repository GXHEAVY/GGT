/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Median

/-!
# Projection to convex sets in median graphs

**Source.** Cashen, *Notes on Coxeter Groups*,
[Definition 1.3.20 and Propositions 1.3.21 and 1.3.23](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185).
We explicitly require nonemptiness. We prove the distance estimate directly
from the two gate identities, for any connected graph.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {s : Set V} {x y a b : V}

/-- In a connected graph the set contains every shortest route between its vertices. -/
def IsIntervalConvex (D : SimpleGraph V) (s : Set V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, D.vertexInterval a b ⊆ s

/-- In a connected graph, for each destination in the set some shortest route
from x goes through a. -/
def IsGate (D : SimpleGraph V) (s : Set V) (x a : V) : Prop :=
  a ∈ s ∧ ∀ b ∈ s, a ∈ D.vertexInterval x b

theorem IsGate.dist_add (h : D.IsGate s x a) (c : D.Connected) (hb : b ∈ s) :
    D.dist x a + D.dist a b = D.dist x b :=
  c.mem_vertexInterval.mp (h.2 b hb)

theorem IsGate.nearest (h : D.IsGate s x a) (c : D.Connected) (b : V) (hb : b ∈ s) :
    D.dist x a ≤ D.dist x b :=
  (Nat.le_add_right _ _).trans_eq (h.dist_add c hb)

theorem IsGate.eq_of_nearest (h : D.IsGate s x a) (c : D.Connected) (hb : b ∈ s)
    (hle : D.dist x b ≤ D.dist x a) : a = b := by
  have := h.dist_add c hb
  apply c.dist_eq_zero_iff.mp
  omega

theorem IsGate.dist_le (h : D.IsGate s x a) (k : D.IsGate s y b) (c : D.Connected) :
    D.dist a b ≤ D.dist x y := by
  have ha := h.dist_add c k.1
  have hb := k.dist_add c h.1
  have hx := c.dist_triangle (u := x) (v := y) (w := b)
  have hy := c.dist_triangle (u := y) (v := x) (w := a)
  rw [dist_comm (u := b) (v := a)] at hb
  rw [dist_comm (u := y) (v := x)] at hy
  omega

theorem IsMedianGraph.isGate_of_nearest (g : D.IsMedianGraph) (hc : D.IsIntervalConvex s)
    (ha : a ∈ s) (hmin : ∀ v ∈ s, D.dist x a ≤ D.dist x v) : D.IsGate s x a := by
  refine ⟨ha, fun b hb ↦ ?_⟩
  obtain ⟨m, ⟨hm, hxa, hxb⟩, _⟩ := g.median a b x
  have hle := hmin m (hc a ha b hb hm)
  have he := g.connected.mem_vertexInterval.mp hxa
  have hma : m = a := g.connected.dist_eq_zero_iff.mp (by omega)
  exact hma ▸ hxb

theorem IsMedianGraph.existsUnique_gate (g : D.IsMedianGraph) (hs : s.Nonempty)
    (hc : D.IsIntervalConvex s) (x : V) : ∃! a, D.IsGate s x a := by
  classical
  have hex : ∃ n, ∃ v ∈ s, D.dist x v = n :=
    ⟨_, hs.choose, hs.choose_spec, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec hex
  have hmin : ∀ b ∈ s, D.dist x a ≤ D.dist x b := by
    intro b hb
    rw [he]
    exact Nat.find_min' hex ⟨b, hb, rfl⟩
  exact ⟨a, g.isGate_of_nearest hc ha hmin, fun b h ↦
    h.eq_of_nearest g.connected ha (hmin b h.1)⟩

theorem IsMedianGraph.existsUnique_nearest (g : D.IsMedianGraph) (hs : s.Nonempty)
    (hc : D.IsIntervalConvex s) (x : V) :
    ∃! a, a ∈ s ∧ ∀ b ∈ s, D.dist x a ≤ D.dist x b := by
  obtain ⟨a, h, _⟩ := g.existsUnique_gate hs hc x
  exact ⟨a, ⟨h.1, h.nearest g.connected⟩, fun _ k ↦
    (h.eq_of_nearest g.connected k.1 (k.2 a h.1)).symm⟩

/-- A gate for each vertex forces convexity by applying its two distance
identities to the ends of an interval. -/
theorem Connected.convex_of_gates (c : D.Connected) (hg : ∀ x, ∃ a, D.IsGate s x a) :
    D.IsIntervalConvex s := by
  intro u hu v hv z hz
  obtain ⟨a, ha⟩ := hg z
  have h₁ := ha.dist_add c hu
  have h₂ := ha.dist_add c hv
  have h₃ := c.dist_triangle (u := u) (v := a) (w := v)
  have h₄ := c.mem_vertexInterval.mp hz
  rw [dist_comm (u := a) (v := u), dist_comm (u := z) (v := u)] at h₁
  have e : z = a := c.dist_eq_zero_iff.mp (by omega)
  exact e.symm ▸ ha.1

/-- Every vertex on a shortest route to a gate has the same gate. -/
theorem IsGate.of_mem_interval (p : D.IsGate s x a) (c : D.Connected)
    (hy : y ∈ D.vertexInterval x a) : D.IsGate s y a := by
  refine ⟨p.1, fun z hz ↦ c.mem_vertexInterval.mpr ?_⟩
  have := p.dist_add c hz
  have := c.mem_vertexInterval.mp hy
  have := c.dist_triangle (u := x) (v := y) (w := z)
  have := c.dist_triangle (u := y) (v := a) (w := z)
  omega

end SimpleGraph
