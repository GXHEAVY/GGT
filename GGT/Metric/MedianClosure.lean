/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DualRestriction
public import GGT.Metric.Semicube

/-!
# Median generation from pairs of halfspaces

**Source.** Bandelt, Chepoi and Eppstein,
[paragraph after Proposition 6, p. 10](https://arxiv.org/pdf/0905.4537#page=10),
recall the pair criterion. We use two distance minima in a median graph
and relate the criterion to a prescribed family of labels.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {s t : Set V} {x y z m : V}

/-- Vertices obtained by finitely many applications of the median rule. -/
inductive MedianClosure (D : SimpleGraph V) (s : Set V) : V → Prop where
  | base {x : V} (hx : x ∈ s) : D.MedianClosure s x
  | step {x y z m : V} (hx : D.MedianClosure s x) (hy : D.MedianClosure s y)
      (hz : D.MedianClosure s z) (hm : D.IsMedianVertex x y z m) : D.MedianClosure s m

theorem IsHalfspace.two_of_median (hs : D.IsHalfspace s) (hm : D.IsMedianVertex x y z m)
    (h : m ∈ s) : (x ∈ s ∧ y ∈ s) ∨ (y ∈ s ∧ z ∈ s) ∨ (z ∈ s ∧ x ∈ s) := by
  have hxy (a : x ∉ s) (b : y ∉ s) : False := hs.2 _ a _ b hm.1 h
  have hzx (a : z ∉ s) (b : x ∉ s) : False := hs.2 _ a _ b hm.2.1 h
  have hzy (a : z ∉ s) (b : y ∉ s) : False := hs.2 _ a _ b hm.2.2 h
  tauto

theorem MedianClosure.pair (h : D.MedianClosure s m)
    {a b : Set V} (ha : D.IsHalfspace a) (hb : D.IsHalfspace b)
    (hma : m ∈ a) (hmb : m ∈ b) : ∃ x ∈ s, x ∈ a ∧ x ∈ b := by
  induction h with
  | base hx => exact ⟨_, hx, hma, hmb⟩
  | step _ _ _ hm ix iy iz =>
    have h₁ := ha.two_of_median hm hma
    have h₂ := hb.two_of_median hm hmb
    grind

private theorem min_vertex (D : SimpleGraph V) (x : V) (ht : t.Nonempty) :
    ∃ a ∈ t, ∀ b ∈ t, D.dist x a ≤ D.dist x b := by
  classical
  have e : ∃ n, ∃ v ∈ t, D.dist x v = n := ⟨_, ht.choose, ht.choose_spec, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec e
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  rw [he]
  exact Nat.find_min' e ⟨b, hb, rfl⟩

/-- A gate from a generated vertex to the generated part of a convex set. -/
theorem MedianClosure.gate (hx : D.MedianClosure s x) (g : D.IsMedianGraph)
    (ht : D.IsIntervalConvex t) (hne : (s ∩ t).Nonempty) :
    ∃ a, D.IsGate {v | D.MedianClosure s v ∧ v ∈ t} x a := by
  obtain ⟨b, hb, hbt⟩ := hne
  let u := {v | D.MedianClosure s v ∧ v ∈ t}
  obtain ⟨a, ha, hmin⟩ := min_vertex D x (show u.Nonempty from ⟨b, .base hb, hbt⟩)
  refine ⟨a, ha, fun v hv ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := g.median a v x
  have hle := hmin p ⟨.step ha.1 hv.1 hx hp, ht _ ha.2 _ hv.2 hp.1⟩
  have he := g.connected.mem_vertexInterval.mp hp.2.1
  have hpa : p = a := g.connected.dist_eq_zero_iff.mp (by omega)
  exact hpa ▸ hp.2.2

open WallDual

theorem IsWallMap.medianClosure_iff (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) :
    D.MedianClosure s y ↔ ∀ i j, ∃ v ∈ s, (i ∈ W v ↔ i ∈ W y) ∧ (j ∈ W v ↔ j ∈ W y) := by
  constructor
  · exact fun hy i j ↦ hy.pair (side_halfspace h g.connected (W y) i)
      (side_halfspace h g.connected (W y) j) Iff.rfl Iff.rfl
  intro hp
  obtain ⟨x, hx, hmin⟩ := min_vertex D y (show {v | D.MedianClosure s v}.Nonempty from
    ⟨hs.choose, .base hs.choose_spec⟩)
  change D.MedianClosure s x at hx
  suffices W x = W y from h.injective g.connected this ▸ hx
  ext i
  obtain ⟨v, hv, hi, _⟩ := hp i i
  obtain ⟨a, ha⟩ := hx.gate g (side_halfspace h g.connected (W y) i).1 ⟨v, hv, hi⟩
  have hxy : a ∈ D.vertexInterval x y := by
    apply (h.mem_vertexInterval_iff g.connected).mpr
    apply Set.disjoint_left.mpr
    intro j hj hk
    obtain ⟨w, hw, hiw, hjw⟩ := hp i j
    have force : j ∈ forcedWalls W x {u | D.MedianClosure s u ∧ u ∈ side W (W y) i} :=
      ((h.isGate_iff g.connected).mp ha).2 ▸ hj
    have hw' := force w ⟨.base hw, hiw⟩
    simp only [mem_symmDiff] at hj hk hw'
    tauto
  have he := g.connected.mem_vertexInterval.mp hxy
  have hle := hmin a ha.1.1
  rw [dist_comm (u := y) (v := a), dist_comm (u := y) (v := x)] at hle
  have hxa : x = a := g.connected.dist_eq_zero_iff.mp (by omega)
  exact hxa.symm ▸ (show i ∈ W a ↔ i ∈ W y from ha.1.2)

theorem IsMedianGraph.medianClosure_iff (g : D.IsMedianGraph) :
    D.MedianClosure s y ↔ ∀ a b, D.IsHalfspace a → D.IsHalfspace b →
      y ∈ a → y ∈ b → ∃ v ∈ s, v ∈ a ∧ v ∈ b := by
  constructor
  · exact fun hy _ _ ha hb ↦ hy.pair ha hb
  intro hp
  have hu : D.IsHalfspace Set.univ := by
    simp [IsHalfspace, IsIntervalConvex]
  obtain ⟨x, hx, _⟩ := hp _ _ hu hu (mem_univ y) (mem_univ y)
  have h := g.isWallMap_edgeSides y
  exact (h.medianClosure_iff g ⟨x, hx⟩).mpr fun i j ↦ hp _ _
    (side_halfspace h g.connected _ i) (side_halfspace h g.connected _ j) Iff.rfl Iff.rfl

theorem WallDual.realizesPairs_iff_medianClosure {U : Type*} [Nonempty U] (f : U → V)
    (h : D.IsWallMap W) (g : D.IsMedianGraph) :
    RealizesPairs W f ↔ ∀ y, D.MedianClosure (range f) y := by
  simp only [RealizesPairs, h.medianClosure_iff g (range_nonempty f), Set.exists_range_iff]

end SimpleGraph
