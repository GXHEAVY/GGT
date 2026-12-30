/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GeodesicModel
public import GGT.Metric.RipsComplex
public import GGT.Metric.DoubleRay

/-!
# Coarse connectedness by chains

**Sources.** Druţu and Kapovich,
[Definition 9.29(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
and the degree zero case of
[Corollary 9.36](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=320).
Compare Cencelj, Dydak, Vavpetič and Virk,
[Corollary 6.3 and Proposition 6.4](https://arxiv.org/pdf/0906.1372#page=13).
We use closed steps, allow pseudometrics and require a nonempty vertex set.
-/

@[expose] public section

namespace Metric

open NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The one-skeleton of the Rips complex is the proximity graph. -/
theorem proximityGraph_adj_iff [DecidableEq X] (r : ℝ≥0) (x y : X) :
    (proximityGraph X r).Adj x y ↔ x ≠ y ∧ ({x, y} : Finset X) ∈ ripsComplex X r := by
  change x ≠ y ∧ dist x y ≤ (r : ℝ) ↔ _
  simp [mem_ripsComplex, nnDist_comm y x]

namespace proximityGraph

variable {r t : ℝ} {x y : X}

theorem reachable_of_dist_le (h : dist x y ≤ r) : (proximityGraph X r).Reachable x y := by
  by_cases he : x = y
  · exact he ▸ SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := proximityGraph X r) ⟨he, h⟩

/-- A chain may have repeated consecutive vertices. -/
theorem reachable_iff :
    (proximityGraph X r).Reachable x y ↔
      Relation.ReflTransGen (fun a b ↦ dist a b ≤ r) x y := by
  constructor
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    exact Relation.ReflTransGen.mono (fun _ _ h ↦ h.2) x y
  · exact Relation.reflTransGen_le_of_equivalence_of_le
      (proximityGraph X r).reachable_is_equivalence (fun _ _ h ↦ reachable_of_dist_le h) x y

/-- A map may collapse edges. Only the step bound matters. -/
theorem reachable_image {f : X → Y} (hf : ∀ x y, dist x y ≤ r → dist (f x) (f y) ≤ t)
    (h : (proximityGraph X r).Reachable x y) :
    (proximityGraph Y t).Reachable (f x) (f y) :=
  reachable_iff.mpr (Relation.ReflTransGen.lift (p := fun a b ↦ dist a b ≤ t)
    f hf x y (reachable_iff.mp h))

/-- Add a single step at either end to cover a coarsely dense target. -/
theorem connected_of_dense {f : X → Y} {d : ℝ} (h : (proximityGraph X r).Connected)
    (hf : ∀ x y, dist x y ≤ r → dist (f x) (f y) ≤ t)
    (hd : ∀ y, ∃ x, dist (f x) y ≤ d) :
    (proximityGraph Y (max t d)).Connected := by
  let _ : Nonempty Y := h.nonempty.map f
  refine ⟨fun y z ↦ ?_⟩
  obtain ⟨a, ha⟩ := hd y
  obtain ⟨b, hb⟩ := hd z
  have hy := reachable_of_dist_le (ha.trans (le_max_right t d))
  have hz := reachable_of_dist_le (hb.trans (le_max_right t d))
  exact hy.symm.trans ((reachable_image (f := f)
    (fun u v huv ↦ (hf u v huv).trans (le_max_left t d)) (h a b)).trans hz)

end proximityGraph

/-- The Rips one-skeleton is connected at a common nonnegative scale. -/
def CoarselyConnected (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ (proximityGraph X r).Connected

theorem coarselyConnected_iff_eventually :
    CoarselyConnected X ↔ ∃ r : ℝ, 0 ≤ r ∧ ∀ t ≥ r, (proximityGraph X t).Connected := by
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun t ht ↦ ?_⟩
    have hs : proximityGraph X r ≤ proximityGraph X t := fun _ _ e ↦ ⟨e.1, e.2.trans ht⟩
    exact h.mono hs
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, h r le_rfl⟩

theorem QuasiGeodesicSpace.coarselyConnected [Nonempty X] {c b : ℝ}
    (h : QuasiGeodesicSpace X c b) : CoarselyConnected X := by
  have hp := add_pos_of_nonneg_of_pos h.2.1 zero_lt_one
  exact ⟨2 * (b + 1), (mul_pos zero_lt_two hp).le,
    ⟨h.increase.graph_preconnected hp⟩⟩

theorem QuasiIsometry.coarselyConnected {f : X → Y} (hf : QuasiIsometry f)
    (h : CoarselyConnected X) : CoarselyConnected Y := by
  obtain ⟨r, _, h⟩ := h
  obtain ⟨⟨a, b, ha, _, hu⟩, d, hd, hden⟩ := hf
  refine ⟨max (a * r + b) d, hd.trans (le_max_right _ _),
    proximityGraph.connected_of_dense h ?_ hden⟩
  exact fun x y hxy ↦ (hu x y).1.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hxy (zero_le_one.trans ha)) _)

theorem QuasiIsometry.coarselyConnected_iff {f : X → Y} (hf : QuasiIsometry f) :
    CoarselyConnected X ↔ CoarselyConnected Y := by
  obtain ⟨_, hu, _⟩ := hf.exists_quasiInverse
  exact ⟨hf.coarselyConnected, hu.coarselyConnected⟩

end Metric

/-- At an integer scale on graph vertices we recover the graph power. -/
theorem SimpleGraph.Connected.proximityGraph_eq_stepGraph {V : Type*} {D : SimpleGraph V}
    (c : D.Connected) (r : ℕ) :
    let := c.vertexMetric
    Metric.proximityGraph V r = D.stepGraph r := by
  let := c.vertexMetric
  ext x y
  change x ≠ y ∧ (D.dist x y : ℝ) ≤ r ↔ x ≠ y ∧ D.Reachable x y ∧ D.dist x y ≤ r
  rw [Nat.cast_le, and_iff_right (c x y)]
