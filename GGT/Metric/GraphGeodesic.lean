/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphIntervals
public import GGT.Metric.ShortPath
import Mathlib.Tactic.Linarith

/-!
# Geodesics in the geometric realisation

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.3.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=110).
We follow a minimising route by concatenating the initial partial edge, a
shortest walk and the final partial edge, or travelling within one edge.
-/

@[expose] public section

namespace SimpleGraph

open Metric Set

variable {V : Type*} {D : SimpleGraph V} {c : D.Preconnected} {x y : V}

namespace Realisation

theorem walk_path (c : D.Preconnected) (w : D.Walk x y) :
    ShortPath (vertex c x) (vertex c y) w.length := by
  induction w with
  | nil => simpa using ShortPath.refl _
  | cons h w ih =>
    have h₁ := ShortPath.interval (edge_isometry c h) ⟨0, le_rfl, zero_le_one⟩
      ⟨1, zero_le_one, le_rfl⟩
    rw [edge_zero, edge_one] at h₁
    simpa [add_comm] using h₁.trans ih

theorem vertex_path (c : D.Preconnected) (x y : V) :
    ShortPath (vertex c x) (vertex c y) (D.vertexDist x y) := by
  obtain ⟨w, hw⟩ := (c x y).exists_walk_length_eq_dist
  simpa [hw, vertexDist] using walk_path c w

end Realisation

open Realisation

namespace EdgePoint

variable (p : EdgePoint c)

/-- Every nondegenerate label can be read along either orientation. -/
theorem on_edge (h : D.Adj x y) (e : Equiv.Perm Bool)
    (hx : p.v (e false) = x) (hy : p.v (e true) = y) :
    Realisation.edge c h ⟨p.leg (e false), p.nonneg _, p.leg_le _⟩ = p.point := by
  have hl := p.leg_sum e
  rw [hx, hy, vertexDist, dist_eq_one_iff_adj.mpr h, Nat.cast_one] at hl
  apply point_eq_iff.mpr
  refine Or.inl ⟨e, ?_, ?_⟩
  · rintro (_ | _)
    · exact hx.symm
    · exact hy.symm
  · rintro (_ | _)
    · rfl
    · exact (sub_eq_iff_eq_add'.mpr hl.symm)

theorem degenerate (h : ¬ D.Adj (p.v false) (p.v true)) :
    D.vertexDist (p.v false) (p.v true) = 0 := by
  have hs : D.dist (p.v false) (p.v true) ≤ 1 := by
    exact_mod_cast (show (D.dist (p.v false) (p.v true) : ℝ) ≤ 1 from p.short)
  rw [← dist_eq_one_iff_adj] at h
  have hz : D.dist (p.v false) (p.v true) = 0 := by omega
  simp [vertexDist, hz]

theorem path_endpoint (i : Bool) :
    ShortPath p.point (vertex c (p.v i)) (p.leg i) := by
  by_cases h : D.Adj (p.v false) (p.v true)
  · let t : Icc (0 : ℝ) 1 := ⟨p.leg false, p.nonneg _, p.leg_le _⟩
    have hp : Realisation.edge c h t = p.point := p.on_edge h (Equiv.refl _) rfl rfl
    cases i
    · have hs := ShortPath.interval (edge_isometry c h) t ⟨0, le_rfl, zero_le_one⟩
      rw [hp, edge_zero] at hs
      simpa [t, abs_of_nonneg (p.nonneg false)] using hs
    · have hs := ShortPath.interval (edge_isometry c h) t ⟨1, zero_le_one, le_rfl⟩
      rw [hp, edge_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.property.2)] at hs
      have hl := p.length_eq
      rw [vertexDist, dist_eq_one_iff_adj.mpr h, Nat.cast_one] at hl
      exact (show 1 - t.val = p.leg true from sub_eq_iff_eq_add'.mpr hl.symm) ▸ hs
  · have hi : p.leg i = 0 := by
      cases i <;> linarith [p.nonneg false, p.nonneg true, p.degenerate h, p.length_eq]
    rw [dist_eq_zero.mp ((p.dist_endpoint i).trans hi), hi]
    exact ShortPath.refl _

variable {p} {q : EdgePoint c} {d : ℝ}

theorem Direct.path (h : p.Direct q d) : ShortPath p.point q.point d := by
  obtain ⟨e, hv, hd⟩ := h
  by_cases ha : D.Adj (p.v false) (p.v true)
  · have hp := p.on_edge ha (Equiv.refl _) rfl rfl
    have hq := q.on_edge ha e (hv false).symm (hv true).symm
    rw [← hp, ← hq, ← hd false]
    exact ShortPath.interval (edge_isometry c ha) _ _
  · have hl := q.leg_sum e
    rw [← hv, ← hv, p.degenerate ha] at hl
    have hp : p.leg false = 0 := by
      linarith [p.degenerate ha, p.length_eq, p.nonneg false, p.nonneg true]
    have hq : q.leg (e false) = 0 := by linarith [q.nonneg (e false), q.nonneg (e true)]
    rw [point_eq_iff.mpr (Or.inr ⟨_, _, hp, hq, hv false⟩), ← hd false, hp, hq,
      sub_zero, abs_zero]
    exact ShortPath.refl _

theorem Cost.path (h : p.Cost q d) : ShortPath p.point q.point d := by
  rcases h with h | ⟨i, j, rfl⟩
  · exact h.path
  · exact ((p.path_endpoint i).trans (vertex_path c _ _)).trans (q.path_endpoint j).symm

end EdgePoint

theorem Realisation.vertex_or_edge (z : Realisation c) :
    (∃ x, vertex c x = z) ∨
    ∃ (x y : V) (h : D.Adj x y) (t : Icc (0 : ℝ) 1), Realisation.edge c h t = z := by
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk z
  by_cases h : D.Adj (p.v false) (p.v true)
  · exact Or.inr ⟨_, _, h, _, p.on_edge h (Equiv.refl _) rfl rfl⟩
  · have he : p.leg false = 0 := by
      linarith [p.nonneg false, p.nonneg true, p.length_eq, p.degenerate h]
    exact Or.inl ⟨_, (dist_eq_zero.mp ((p.dist_endpoint false).trans he)).symm⟩

/-- When an edge exists the directed intervals alone cover the whole space. -/
theorem Realisation.edge_cover (ha : D.Adj x y) (z : Realisation c) :
    ∃ (u v : V) (h : D.Adj u v) (t : Icc (0 : ℝ) 1), Realisation.edge c h t = z := by
  rcases vertex_or_edge z with ⟨u, rfl⟩ | h
  · let : Nontrivial V := ⟨x, y, ha.ne⟩
    obtain ⟨v, h⟩ := c.exists_adj_of_nontrivial u
    exact ⟨u, v, h, _, edge_zero c h⟩
  · exact h

theorem Realisation.geodesicSpace (c : D.Preconnected) : GeodesicSpace (Realisation c) := by
  intro x y
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk y
  exact ShortPath.geodesic (p.cost_distance q).path

end SimpleGraph
