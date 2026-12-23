/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Graph
public import GGT.Metric.IntegerAction

/-!
# Hamiltonian double rays in powers of a graph

**Source.** Brandon Seward, [Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7).
We keep the vertex set fixed and use graph powers as the bi-Lipschitz models.
A double ray here need not be an induced subgraph or a geodesic.
-/

@[expose] public section

namespace SimpleGraph

open Metric

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}

/-- A Hamiltonian double ray visits every vertex exactly once, in integer order. -/
def HasHamiltonianDoubleRay (D : SimpleGraph V) : Prop :=
  ∃ e : ℤ ≃ V, ∀ i, D.Adj (e i) (e (i + 1))

/-- Distinct vertices are joined when there is a path of length at most r. -/
def stepGraph (D : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ D.Reachable x y ∧ D.dist x y ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, dist_comm.trans_le h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem le_stepGraph (D : SimpleGraph V) {r : ℕ} (hr : 0 < r) : D ≤ D.stepGraph r :=
  fun _ _ h ↦ ⟨h.ne, h.reachable, (dist_eq_one_iff_adj.mpr h).trans_le hr⟩

/-- The edge bound suffices for the global Lipschitz inequality. -/
theorem Connected.dist_le_mul_of_adj (c : D.Connected) (d : E.Connected)
    (f : V → W) {r : ℕ} (h : ∀ x y, D.Adj x y → E.dist (f x) (f y) ≤ r) (x y : V) :
    E.dist (f x) (f y) ≤ r * D.dist x y := by
  suffices ∀ n z, D.dist z y ≤ n → E.dist (f z) (f y) ≤ r * n from this _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [c.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)]
    simp
  | succ n ih =>
    intro z hz
    rw [Nat.mul_succ, Nat.add_comm]
    rcases (c.dist_le_succ_iff z y n).mp hz with ht | ⟨u, hu, ha⟩
    · exact Nat.le_add_left_of_le (ih _ ht)
    · exact d.dist_triangle.trans (Nat.add_le_add (h _ _ ha.symm) (ih _ hu))

/-- The identity in either direction changes distances by at most a factor r. -/
theorem Connected.stepGraph_bounds (c : D.Connected) {r : ℕ} (hr : 0 < r) (x y : V) :
    (D.stepGraph r).dist x y ≤ D.dist x y ∧ D.dist x y ≤ r * (D.stepGraph r).dist x y :=
  ⟨(c x y).dist_anti (D.le_stepGraph hr),
    (c.mono (D.le_stepGraph hr)).dist_le_mul_of_adj c id (fun _ _ h ↦ h.2.2) x y⟩

theorem Connected.hasTransitiveIntAction_iff (c : D.Connected) :
    let := c.vertexMetric
    HasTransitiveIntAction V ↔ ∃ (e : ℤ ≃ V) (r : ℕ), ∀ n, D.dist (e n) (e (n + 1)) ≤ r := by
  let := c.vertexMetric
  have hw (x y : V) (r : ℕ) : Dist.dist x y ≤ r ↔ D.dist x y ≤ r := Nat.cast_le
  simpa only [HasBoundedEnumeration, hw] using (Metric.hasTransitiveIntAction_iff (X := V))

theorem Connected.hasTransitiveIntAction_iff_stepGraph (c : D.Connected) :
    let := c.vertexMetric
    HasTransitiveIntAction V ↔ ∃ r : ℕ, 0 < r ∧ (D.stepGraph r).HasHamiltonianDoubleRay := by
  let := c.vertexMetric
  refine c.hasTransitiveIntAction_iff.trans ⟨?_, ?_⟩
  · rintro ⟨e, r, he⟩
    exact ⟨r + 1, Nat.succ_pos _, e, fun n ↦
      ⟨e.injective.ne (by omega), c _ _, Nat.le_succ_of_le (he n)⟩⟩
  · rintro ⟨r, _, e, he⟩
    exact ⟨e, r, fun n ↦ (he n).2.2⟩

/-- Seward's bi-Lipschitz formulation, identifying vertex sets via the given bijection. -/
theorem Connected.hasTransitiveIntAction_iff_bilipschitz (c : D.Connected) :
    let := c.vertexMetric
    HasTransitiveIntAction V ↔ ∃ (E : SimpleGraph V) (K : ℕ), E.Connected ∧
      E.HasHamiltonianDoubleRay ∧
      ∀ x y, E.dist x y ≤ K * D.dist x y ∧ D.dist x y ≤ K * E.dist x y := by
  let := c.vertexMetric
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := c.hasTransitiveIntAction_iff_stepGraph.mp h
    refine ⟨D.stepGraph r, r, c.mono (D.le_stepGraph hr), he, fun x y ↦ ?_⟩
    have ht := c.stepGraph_bounds hr x y
    exact ⟨ht.1.trans (Nat.le_mul_of_pos_left _ hr), ht.2⟩
  · rintro ⟨E, K, _, ⟨e, he⟩, h⟩
    refine c.hasTransitiveIntAction_iff.mpr ⟨e, K, fun n ↦ ?_⟩
    simpa only [dist_eq_one_iff_adj.mpr (he n), Nat.mul_one] using (h (e n) (e (n + 1))).2

end SimpleGraph
