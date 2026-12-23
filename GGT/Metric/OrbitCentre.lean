/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GraphTriangles
public import GGT.GroupAction.GraphOrbit
import Mathlib.Tactic.Linarith

/-!
# Small orbits in hyperbolic graphs

**Source.** Meintrup and Schick, *A model for the universal space for proper
actions of a hyperbolic group*, [Lemma 6(a)](https://arxiv.org/pdf/math/0209163#page=3).
We minimise the enclosing radius over vertices. The midpoint estimate uses
integer graph distances, giving a diameter bound of 4δ + 1 for the centres.
-/

public section

namespace SimpleGraph

open Metric Set MulAction

variable {V : Type*} {D : SimpleGraph V} {δ : ℝ} {s : Set V}

/-- A bounded nonempty set of vertices has a smallest enclosing radius.
Every vertex has a point of the set at least that far away. -/
theorem exists_min_radius (hs : s.Nonempty) (hb : ∃ v R, ∀ z ∈ s, D.dist v z ≤ R) :
    ∃ (x : V) (R : ℕ), (∀ z ∈ s, D.dist x z ≤ R) ∧
      ∀ m : V, ∃ z ∈ s, R ≤ D.dist m z := by
  classical
  have h : ∃ R, ∃ x, ∀ z ∈ s, D.dist x z ≤ R := by
    obtain ⟨x, R, hx⟩ := hb
    exact ⟨R, x, hx⟩
  obtain ⟨x, hx⟩ := Nat.find_spec h
  refine ⟨x, Nat.find h, hx, fun m ↦ ?_⟩
  by_contra! hn
  obtain ⟨y, hy⟩ := hs
  have hp := hn y hy
  exact Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    ⟨m, fun z hz ↦ by have := hn z hz; omega⟩

/-- The set of centres has uniformly bounded diameter, independent of the
size of the original set. -/
theorem Connected.dist_centres_le (c : D.Connected)
    (h : let := c.vertexMetric; HasGromovProductBound V δ)
    {x y : V} {R : ℕ} (hx : ∀ z ∈ s, D.dist x z ≤ R) (hy : ∀ z ∈ s, D.dist y z ≤ R)
    (hmin : ∀ m : V, ∃ z ∈ s, R ≤ D.dist m z) : (D.dist x y : ℝ) ≤ 4 * δ + 1 := by
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  let m := w.getVert (D.dist x y / 2)
  have hm : D.dist x m = D.dist x y / 2 := c.dist_getVert_of_shortest hw (by omega)
  have hs : D.dist x m + D.dist m y = D.dist x y :=
    c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hw (w.getVert_mem_support _))
  obtain ⟨z, hz, hl⟩ := hmin m
  let := c.vertexMetric
  have hf := hasGromovProductBound_iff_four_point.mp h x m y z
  change (D.dist x y : ℝ) + D.dist m z ≤
    max ((D.dist x m : ℝ) + D.dist y z) ((D.dist x z : ℝ) + D.dist m y) + 2 * δ at hf
  have hx' : (D.dist x z : ℝ) ≤ D.dist m z := by exact_mod_cast (hx z hz).trans hl
  have hy' : (D.dist y z : ℝ) ≤ D.dist m z := by exact_mod_cast (hy z hz).trans hl
  have h₁ : 2 * (D.dist x m : ℝ) ≤ D.dist x y + 1 := by
    exact_mod_cast (show 2 * D.dist x m ≤ D.dist x y + 1 by omega)
  have h₂ : 2 * (D.dist m y : ℝ) ≤ D.dist x y + 1 := by
    exact_mod_cast (show 2 * D.dist m y ≤ D.dist x y + 1 by omega)
  rw [← sub_le_iff_le_add, le_max_iff] at hf
  rcases hf with hf | hf <;> linarith only [hf, hx', hy', h₁, h₂]

variable {G : Type*} [Group G] [MulAction G V]

/-- A bounded orbit implies an orbit of uniformly bounded diameter. -/
theorem InvariantUnder.exists_small_orbit (ha : D.InvariantUnder G) (c : D.Connected)
    (h : let := c.vertexMetric; HasGromovProductBound V δ) (o : V)
    (hb : ∃ R, ∀ g : G, D.dist o (g • o) ≤ R) :
    ∃ x : V, ∀ g : G, (D.dist x (g • x) : ℝ) ≤ 4 * δ + 1 := by
  obtain ⟨R, hR⟩ := hb
  have hb' : ∀ z ∈ orbit G o, D.dist o z ≤ R := by
    rintro _ ⟨g, rfl⟩
    exact hR g
  obtain ⟨x, r, hx, hm⟩ := exists_min_radius (D := D) (s := orbit G o) ⟨o, mem_orbit_self o⟩
    ⟨o, R, hb'⟩
  refine ⟨x, fun g ↦ c.dist_centres_le h hx ?_ hm⟩
  rintro _ ⟨k, rfl⟩
  rw [← ha.dist_smul g⁻¹, inv_smul_smul, ← mul_smul]
  exact hx _ (mem_orbit _ _)

end SimpleGraph
