/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphGeodesic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geodesic models of quasi-geodesic spaces

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.3.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=110).
Increase the additive error by one so that the sampling step is positive even
for geodesics. Join distinct points at distance at most twice this new error.
-/

@[expose] public section

namespace Metric

universe u

variable {X : Type u} [PseudoMetricSpace X] {R c b : ℝ}

/-- The graph at scale R, allowing distinct points of distance zero. -/
def proximityGraph (X : Type u) [PseudoMetricSpace X] (R : ℝ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ dist x y ≤ R
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (dist_comm _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

namespace proximityGraph

theorem chain (p : ℕ → X) (hp : ∀ i, dist (p i) (p (i + 1)) ≤ R) (n : ℕ) :
    (proximityGraph X R).Reachable (p 0) (p n) ∧ (proximityGraph X R).dist (p 0) (p n) ≤ n := by
  induction n with
  | zero => exact ⟨.rfl, by simp⟩
  | succ n ih =>
    by_cases he : p n = p (n + 1)
    · rw [← he]; exact ⟨ih.1, ih.2.trans (Nat.le_succ _)⟩
    have ha : (proximityGraph X R).Adj (p n) (p (n + 1)) := ⟨he, hp n⟩
    exact ⟨ih.1.trans ha.reachable, (ih.1.dist_triangle_left _).trans
      (Nat.add_le_add ih.2 (SimpleGraph.dist_eq_one_iff_adj.mpr ha).le)⟩

theorem walk_bound {x y : X} (w : (proximityGraph X R).Walk x y) :
    dist x y ≤ R * w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add h.2 ih)

theorem lower {x y : X} (h : (proximityGraph X R).Reachable x y) :
    dist x y ≤ R * (proximityGraph X R).vertexDist x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  simpa [hw, SimpleGraph.vertexDist] using walk_bound w

end proximityGraph

namespace QuasiGeodesicSpace

theorem increase (h : QuasiGeodesicSpace X c b) : QuasiGeodesicSpace X c (b + 1) := by
  refine ⟨h.1, by linarith [h.2.1], fun x y ↦ ?_⟩
  obtain ⟨a, z, ha, f, hx, hy, hf⟩ := h.2.2 x y
  exact ⟨a, z, ha, f, hx, hy, fun s t ↦
    ⟨(sub_le_sub_left (le_add_of_nonneg_right zero_le_one) _).trans (hf s t).1,
      (hf s t).2.trans (by linarith)⟩⟩

theorem graph_bound (h : QuasiGeodesicSpace X c b) (hb : 0 < b) (x y : X) :
    (proximityGraph X (2 * b)).Reachable x y ∧
      (proximityGraph X (2 * b)).vertexDist x y ≤ (dist x y + b) * c / (b / c) + 1 := by
  obtain ⟨n, p, _, hl, hx, hy, hp⟩ := h.steps hb x y
  have hh := proximityGraph.chain p hp n
  rw [hx, hy] at hh
  exact ⟨hh.1, (Nat.cast_le.mpr hh.2).trans hl⟩

theorem graph_preconnected (h : QuasiGeodesicSpace X c b) (hb : 0 < b) :
    (proximityGraph X (2 * b)).Preconnected := fun x y ↦ (h.graph_bound hb x y).1

/-- The comparison map simply regards a point as a vertex in the realisation. -/
theorem graph_quasiIsometry (h : QuasiGeodesicSpace X c b) (hb : 0 < b) :
    QuasiIsometry (SimpleGraph.Realisation.vertex (h.graph_preconnected hb)) := by
  let g := h.graph_preconnected hb
  let A := c / (b / c)
  have hc := h.1
  have ha : 0 ≤ A := by unfold A; positivity
  have he : 0 ≤ A * b + 1 := by positivity
  refine ⟨⟨max 1 (max A (2 * b)), A * b + 1, le_max_left _ _, he, fun x y ↦ ?_⟩,
    (SimpleGraph.Realisation.vertex_quasiIsometry g).2⟩
  rw [SimpleGraph.Realisation.dist_vertex]
  constructor
  · refine (h.graph_bound hb x y).2.trans ?_
    calc
      _ = A * dist x y + (A * b + 1) := by unfold A; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg) _
  · refine (proximityGraph.lower (g x y)).trans ?_
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (SimpleGraph.vertexDist_nonneg _ _ _)).trans (le_add_of_nonneg_right he)

/-- The model has the same universe as the original space, even for an empty space. -/
theorem exists_geodesic_model (h : QuasiGeodesicSpace X c b) :
    ∃ (Y : Type u) (_ : MetricSpace Y), GeodesicSpace Y ∧ ∃ f : X → Y, QuasiIsometry f := by
  have hb : 0 < b + 1 := by linarith [h.2.1]
  let g := h.increase.graph_preconnected hb
  exact ⟨SimpleGraph.Realisation g, inferInstance, SimpleGraph.Realisation.geodesicSpace g,
    _, h.increase.graph_quasiIsometry hb⟩

end QuasiGeodesicSpace

end Metric
