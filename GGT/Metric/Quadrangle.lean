/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallMedian

/-!
# Completing a square towards a vertex

**Source.** Bandelt and Chepoi, [Metric graph theory and geometry,
p. 17](https://www.math.ucdavis.edu/~saito/data/LapEig/bandelt-chepoi-metric-graphs-survey.pdf#page=17)
give the quadrangle condition. We work with wall coordinates. They force
unequal distances across edges and uniqueness of medians. We prove
existence by moving towards two targets until no common step remains.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}

/-- Two distinct neighbours closer to the target have a common neighbour closer still. -/
def QuadrangleCondition (D : SimpleGraph V) : Prop :=
  ∀ ⦃x a b z⦄, D.Adj x a → D.Adj x b → a ≠ b →
    D.dist a z < D.dist x z → D.dist b z < D.dist x z →
    ∃ q, D.Adj a q ∧ D.Adj b q ∧ D.dist q z < D.dist a z

theorem IsWallMap.dist_ne_of_adj (h : D.IsWallMap W) (c : D.Connected)
    {x y : V} (a : D.Adj x y) (z : V) : D.dist x z ≠ D.dist y z := by
  obtain ⟨i, hi, _⟩ := h a
  have he : i ∈ W x ∆ W y := hi.symm ▸ mem_singleton i
  by_cases hy : i ∈ W y ∆ W z
  · have hx : i ∉ W x ∆ W z := by
      simp only [mem_symmDiff] at hy he ⊢
      tauto
    have e : x ∈ D.vertexInterval y z := by
      rwa [h.mem_vertexInterval_iff c, symmDiff_comm, hi, disjoint_singleton_left]
    rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr a.symm] at e
    omega
  · have e : y ∈ D.vertexInterval x z := by
      rwa [h.mem_vertexInterval_iff c, hi, disjoint_singleton_left]
    rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr a] at e
    omega

/-- If no first step towards y approaches z, every shortest walk to y
moves away from z throughout. -/
private theorem no_common_step (h : D.IsWallMap W) (c : D.Connected)
    (sq : D.QuadrangleCondition) {x y z : V} (p : D.Walk x y)
    (hp : p.length = D.dist x y)
    (stop : ∀ a, D.Adj x a → D.dist a y < D.dist x y → D.dist x z < D.dist a z) :
    D.dist x z + D.dist x y = D.dist y z := by
  induction p with
  | nil => simp
  | @cons x a y e p ih =>
    rw [Walk.length_cons] at hp
    have ht := c.dist_triangle (u := x) (v := a) (w := y)
    have hu := c.dist_triangle (u := a) (v := x) (w := z)
    rw [dist_eq_one_iff_adj.mpr e] at ht
    rw [dist_eq_one_iff_adj.mpr e.symm] at hu
    have := dist_le p
    have hx := stop a e (by omega)
    suffices D.dist a z + D.dist a y = D.dist y z by omega
    apply ih (by omega)
    intro b eb hb
    refine (h.dist_ne_of_adj c eb z).lt_or_gt.resolve_right fun hlt ↦ ?_
    have hxb : x ≠ b := by rintro rfl; omega
    obtain ⟨q, eq, fq, hq⟩ := sq e.symm eb hxb hx hlt
    have hv := c.dist_triangle (u := q) (v := b) (w := y)
    rw [dist_eq_one_iff_adj.mpr fq.symm] at hv
    have := stop q eq (by omega)
    omega

theorem IsWallMap.isMedianGraph_of_quadrangle (h : D.IsWallMap W) (c : D.Connected)
    (sq : D.QuadrangleCondition) : D.IsMedianGraph := by
  refine ⟨c, fun x y z ↦ ?_⟩
  suffices ∃ m, D.IsMedianVertex x y z m by
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm, fun _ hn ↦ h.median_unique c hn hm⟩
  induction hn : D.dist x y using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases step : ∃ a, D.Adj x a ∧ D.dist a y < D.dist x y ∧ D.dist a z < D.dist x z
    · obtain ⟨a, e, hy, hz⟩ := step
      obtain ⟨m, hm, h₁, h₂⟩ := ih _ (hy.trans_eq ‹D.dist x y = n›) a rfl
      refine ⟨m, ?_, ?_, h₂⟩
      · rw [vertexInterval_comm] at hm ⊢
        apply c.mem_vertexInterval_of_mem_left _ hm
        rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr e.symm, dist_comm (u := y) (v := a),
          dist_comm (u := y) (v := x)]
        have := c.dist_triangle (u := x) (v := a) (w := y)
        rw [dist_eq_one_iff_adj.mpr e] at this
        omega
      · apply c.mem_vertexInterval_of_mem_left _ h₁
        rw [c.mem_vertexInterval, dist_eq_one_iff_adj.mpr e.symm, dist_comm (u := z) (v := a),
          dist_comm (u := z) (v := x)]
        have := c.dist_triangle (u := x) (v := a) (w := z)
        rw [dist_eq_one_iff_adj.mpr e] at this
        omega
    · obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x y
      refine ⟨x, by simp [c.mem_vertexInterval], by simp [c.mem_vertexInterval], ?_⟩
      rw [c.mem_vertexInterval, dist_comm (u := z) (v := x), dist_comm (u := z) (v := y)]
      exact no_common_step h c sq p hp fun a e hy ↦
        (h.dist_ne_of_adj c e z).lt_or_gt.resolve_right fun hz ↦ step ⟨a, e, hy, hz⟩

end SimpleGraph
