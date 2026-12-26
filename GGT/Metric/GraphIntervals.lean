/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphRealisation
public import GGT.Metric.Geodesic
public import GGT.Metric.QuasiIsometry
import Mathlib.Tactic.Linarith

/-!
# Edge intervals and the inclusion of vertices

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.3.6 and Proposition 4.3.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=108).
The distance to an endpoint is exactly the corresponding interval length.
It detects the distance between any two points on that edge.
-/

@[expose] public section

noncomputable section

namespace SimpleGraph

open Set Metric

variable {V : Type*} {D : SimpleGraph V} {c : D.Preconnected}

namespace Realisation

/-- A vertex is represented by two copies of itself. -/
def vertexLabel (c : D.Preconnected) (x : V) : EdgePoint c where
  v _ := x
  leg _ := 0
  nonneg _ := le_rfl
  length_eq := by simp
  short := by simp

def vertex (c : D.Preconnected) (x : V) : Realisation c :=
  SeparationQuotient.mk (vertexLabel c x)

end Realisation

open Realisation

namespace EdgePoint

variable (p q : EdgePoint c)

/-- The point of the realisation given by this label. -/
def point : Realisation c := SeparationQuotient.mk p

theorem dist_point : Dist.dist p.point q.point = p.distance q := rfl

theorem leg_bound (i j : Bool) :
    p.leg i ≤ p.leg j + D.vertexDist (p.v j) (p.v i) := by
  cases i <;> cases j
  · simp
  · rw [vertexDist_comm, ← p.length_eq]; linarith [p.nonneg true]
  · rw [← p.length_eq]; linarith [p.nonneg false]
  · simp

/-- Leaving the edge through the other endpoint cannot shorten this segment. -/
theorem dist_endpoint (i : Bool) : Dist.dist p.point (vertex c (p.v i)) = p.leg i := by
  change p.distance (vertexLabel c (p.v i)) = p.leg i
  apply le_antisymm
  · refine (Cost.bound (p := p) (q := vertexLabel c (p.v i))
      (Or.inr ⟨i, false, rfl⟩)).trans ?_
    simp [via, vertexLabel]
  · rcases p.cost_distance (vertexLabel c (p.v i)) with ⟨e, _, h⟩ | ⟨j, k, he⟩
    · rw [← h i]
      simpa [vertexLabel] using le_abs_self (p.leg i)
    · rw [he]
      simpa [via, vertexLabel] using p.leg_bound i j

variable {p q} {d : ℝ}

theorem Direct.dist_eq (h : p.Direct q d) : Dist.dist p.point q.point = d := by
  refine le_antisymm (Cost.bound (Or.inl h)) ?_
  obtain ⟨e, hv, hd⟩ := h
  rw [← hd false, ← p.dist_endpoint, ← q.dist_endpoint, hv]
  exact abs_dist_sub_le _ _ _

/-- Equality means coincident interval labels (up to reversal) or a shared endpoint. -/
theorem point_eq_iff : p.point = q.point ↔
    (∃ e : Equiv.Perm Bool, (∀ i, p.v i = q.v (e i)) ∧ ∀ i, p.leg i = q.leg (e i)) ∨
    ∃ i j, p.leg i = 0 ∧ q.leg j = 0 ∧ p.v i = q.v j := by
  constructor
  · intro h
    have hz : p.distance q = 0 := by rw [← dist_point, h, _root_.dist_self]
    have hm := p.cost_distance q
    rw [hz] at hm
    rcases hm with ⟨e, hv, hd⟩ | ⟨i, j, he⟩
    · exact Or.inl ⟨e, hv, fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (hd i))⟩
    · unfold via at he
      have hi := p.nonneg i
      have hj := q.nonneg j
      have hk := D.vertexDist_nonneg (p.v i) (q.v j)
      refine Or.inr ⟨i, j, by linarith, by linarith, (c _ _).dist_eq_zero_iff.mp ?_⟩
      have : D.vertexDist (p.v i) (q.v j) = 0 := by linarith
      exact_mod_cast (show (D.dist (p.v i) (q.v j) : ℝ) = 0 from this)
  · rintro (⟨e, hv, hd⟩ | ⟨i, j, hi, hj, he⟩)
    · exact dist_eq_zero.mp (Direct.dist_eq ⟨e, hv, fun i ↦ by simp [hd]⟩)
    · rw [dist_eq_zero.mp ((p.dist_endpoint i).trans hi),
        dist_eq_zero.mp ((q.dist_endpoint j).trans hj), he]

end EdgePoint

namespace Realisation

theorem dist_vertex (c : D.Preconnected) (x y : V) :
    Dist.dist (vertex c x) (vertex c y) = D.vertexDist x y := by
  let p := vertexLabel c x
  let q := vertexLabel c y
  change p.distance q = _
  apply le_antisymm
  · refine (EdgePoint.Cost.bound (p := p) (q := q) (Or.inr ⟨false, false, rfl⟩)).trans ?_
    simp [EdgePoint.via, p, q, vertexLabel]
  · rcases p.cost_distance q with ⟨e, hv, hd⟩ | ⟨i, j, he⟩
    · have h : x = y := hv false
      rw [h, vertexDist_self]
      exact (p.cost_distance q).nonneg
    · rw [he]
      simp [EdgePoint.via, p, q, vertexLabel]

/-- A directed edge at unit speed, including both endpoints. -/
def edgeLabel (c : D.Preconnected) {x y : V} (h : D.Adj x y)
    (t : Icc (0 : ℝ) 1) : EdgePoint c where
  v i := if i then y else x
  leg i := if i then 1 - t.val else t.val
  nonneg i := by
    cases i
    · exact t.property.1
    · exact sub_nonneg.mpr t.property.2
  length_eq := by simp [vertexDist, dist_eq_one_iff_adj.mpr h]
  short := by simp [vertexDist, dist_eq_one_iff_adj.mpr h]

def edge (c : D.Preconnected) {x y : V} (h : D.Adj x y) (t : Icc (0 : ℝ) 1) :
    Realisation c := (edgeLabel c h t).point

variable (c) {x y : V} (h : D.Adj x y)

theorem edge_isometry : Isometry (edge c h) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [Subtype.dist_eq, Real.dist_eq]
  apply EdgePoint.Direct.dist_eq
  refine ⟨Equiv.refl _, fun _ ↦ rfl, ?_⟩
  rintro (_ | _)
  · rfl
  · change |1 - s.val - (1 - t.val)| = _
    rw [show 1 - s.val - (1 - t.val) = t.val - s.val by linarith, abs_sub_comm]

theorem edge_zero : edge c h ⟨0, le_rfl, zero_le_one⟩ = vertex c x :=
  dist_eq_zero.mp ((edgeLabel c h ⟨0, le_rfl, zero_le_one⟩).dist_endpoint false)

theorem edge_one : edge c h ⟨1, zero_le_one, le_rfl⟩ = vertex c y :=
  dist_eq_zero.mp (((edgeLabel c h ⟨1, zero_le_one, le_rfl⟩).dist_endpoint true).trans
    (sub_self _))

theorem edge_reverse (s t : Icc (0 : ℝ) 1) (he : s.val + t.val = 1) :
    edge c h s = edge c h.symm t := by
  apply EdgePoint.point_eq_iff.mpr
  refine Or.inl ⟨Equiv.swap false true, ?_, ?_⟩
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> simp only [edgeLabel, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Bool.false_eq_true, ↓reduceIte] <;> linarith

end Realisation

/-- Vertex metric allowing the empty graph. -/
@[instance_reducible]
def Preconnected.vertexMetric (c : D.Preconnected) : MetricSpace V where
  dist := D.vertexDist
  dist_self := D.vertexDist_self
  dist_comm := D.vertexDist_comm
  dist_triangle := c.vertexDist_triangle
  eq_of_dist_eq_zero {x y} h := (c x y).dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)

namespace Realisation

theorem vertex_isometry (c : D.Preconnected) :
    let := c.vertexMetric
    Isometry (vertex c) := by
  let := c.vertexMetric
  exact Isometry.of_dist_eq (dist_vertex c)

theorem vertex_quasiIsometry (c : D.Preconnected) :
    let := c.vertexMetric
    QuasiIsometry (vertex c) := by
  let := c.vertexMetric
  have hi : Isometry (vertex c) := vertex_isometry c
  refine ⟨⟨1, 0, le_rfl, le_rfl, fun x y ↦ by simp [hi.dist_eq]⟩, 1, zero_le_one, fun y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨p.v false, ?_⟩
  rw [_root_.dist_comm]
  exact (p.dist_endpoint false).trans_le (p.leg_le false)

end Realisation

end SimpleGraph
