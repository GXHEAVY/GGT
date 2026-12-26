/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GeodesicModel

/-!
# Checking the geometric realisation and approximation theorems

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.3.6 and Propositions 4.3.8–9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=108).
We check the edgeless case and subsegments with reversed orientation.
-/

open Set Metric SimpleGraph

variable {V : Type*} {D : SimpleGraph V} (c : D.Preconnected)

example (hn : ∀ x y, ¬ D.Adj x y) : Function.Surjective (Realisation.vertex c) := by
  intro z
  rcases Realisation.vertex_or_edge z with hx | ⟨x, y, h, _⟩
  · exact hx
  · exact (hn _ _ h).elim

example {x y : V} (h : D.Adj x y) (s t u : Icc (0 : ℝ) 1) (ht : t.val + u.val = 1) :
    dist (Realisation.edge c h s) (Realisation.edge c h.symm u) = |s.val - t.val| := by
  rw [← Realisation.edge_reverse c h t u ht, (Realisation.edge_isometry c h).dist_eq,
    Subtype.dist_eq, Real.dist_eq]

example (h : D.Connected) :
    let := h.vertexMetric
    Isometry (Realisation.vertex h.preconnected) ∧
    QuasiIsometry (Realisation.vertex h.preconnected) ∧ GeodesicSpace (Realisation c) :=
  ⟨Realisation.vertex_isometry _, Realisation.vertex_quasiIsometry _,
    Realisation.geodesicSpace _⟩

universe u

example {X : Type u} [MetricSpace X] {a : ℝ} (h : QuasiGeodesicSpace X a 0) :
    ∃ (Y : Type u) (_ : MetricSpace Y), GeodesicSpace Y ∧ ∃ f : X → Y, QuasiIsometry f :=
  h.exists_geodesic_model
