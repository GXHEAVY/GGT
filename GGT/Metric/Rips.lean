/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.TriangleSide
import Mathlib.Tactic.Linarith

/-!
# The Rips condition on graph vertices

**Source.** Sébastien Gouëzel,
[thin-triangles-implies-hyperbolic](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=62).
We choose a common vertex on one side strictly before the two branching
parameters, allowing a step for rounding in place of continuity.
-/

@[expose] public section

namespace SimpleGraph

open Metric

variable {V : Type*} {D : SimpleGraph V} {C : ℕ}

/-- Every vertex between two endpoints lies within C steps of the union of
any chosen shortest walks from those endpoints to a third vertex. -/
def HasThinTriangles (D : SimpleGraph V) (C : ℕ) : Prop :=
  ∀ ⦃x y z o : V⦄, z ∈ D.vertexInterval x y → ∀ {p : D.Walk x o} {q : D.Walk y o},
    p.length = D.dist x o → q.length = D.dist y o →
      ∃ w, (w ∈ p.support ∨ w ∈ q.support) ∧ D.dist z w ≤ C

namespace Connected

variable (c : D.Connected)
include c

theorem hasThinTriangles_of_bound {δ : ℝ} (h : let := c.vertexMetric; HasGromovProductBound V δ) :
    D.HasThinTriangles ⌈4 * δ⌉₊ := by
  intro x y z o hz p q hp hq
  obtain ⟨w, hw, he⟩ := c.thin_triangles h hz hp hq
  exact ⟨w, hw, Nat.cast_le.mp (he.trans (Nat.le_ceil _))⟩

/-- Before the branching parameter minus C, a nearby vertex cannot be on
the opposite side. The detour through p therefore costs at most 2C. -/
theorem detour_le_of_thin (h : D.HasThinTriangles C) {o x y p : V}
    (hp : p ∈ D.vertexInterval o y)
    (ht : let := c.vertexMetric; Dist.dist o p + C < gromovProduct o y x) :
    let := c.vertexMetric
    Dist.dist o p + Dist.dist p x ≤ Dist.dist o x + 2 * C := by
  let := c.vertexMetric
  obtain ⟨u, hu⟩ := c.exists_walk_length_eq_dist o x
  obtain ⟨v, hv⟩ := c.exists_walk_length_eq_dist y x
  obtain ⟨w, hw, he⟩ := h hp hu hv
  have he' : Dist.dist p w ≤ (C : ℝ) := Nat.cast_le.mpr he
  rcases hw with hu' | hv'
  · have hs := c.dist_add_of_mem_interval (c.mem_vertexInterval_of_shortest hu hu')
    linarith only [hs, he', _root_.dist_triangle o w p, _root_.dist_triangle p w x,
      _root_.dist_comm w p]
  · have hs := c.dist_add_of_mem_interval (c.mem_vertexInterval_of_shortest hv hv')
    have hl := gromovProduct_le_dist_of_between o hs
    linarith only [hl, ht, he', _root_.dist_triangle o p w]

/-- The vertex version of the Rips condition gives a uniform Gromov product
bound. The extra unit allows an integer depth strictly below a threshold. -/
theorem bound_of_hasThinTriangles (h : D.HasThinTriangles C) :
    let := c.vertexMetric
    HasGromovProductBound V (3 * (C : ℝ) + 1) := by
  let := c.vertexMetric
  dsimp only
  intro o x y z
  let t := min (gromovProduct o x y) (gromovProduct o y z)
  have hc : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  change t - _ ≤ _
  by_cases ht : t ≤ C
  · linarith only [hc, ht, gromovProduct_nonneg o x z]
  let n := ⌈t - C⌉₊ - 1
  have hn : n + 1 = ⌈t - C⌉₊ :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (sub_pos.mpr (lt_of_not_ge ht)))
  have hlt : (n : ℝ) < t - C := Nat.lt_ceil.mp (by omega)
  have hle : t - C ≤ (n : ℝ) + 1 := by
    simpa only [← hn, Nat.cast_add, Nat.cast_one] using Nat.le_ceil (t - C)
  have hy : t ≤ Dist.dist o y := (min_le_right _ _).trans (gromovProduct_le_dist_left o y z)
  have hny : n ≤ D.dist o y := Nat.cast_le.mp (show (n : ℝ) ≤ Dist.dist o y by linarith)
  obtain ⟨u, hu⟩ := c.exists_walk_length_eq_dist o y
  let p := u.getVert n
  have hp : p ∈ D.vertexInterval o y :=
    c.mem_vertexInterval_of_shortest hu (u.getVert_mem_support n)
  have he : Dist.dist o p = (n : ℝ) := congrArg Nat.cast (c.dist_getVert_of_shortest hu hny)
  have hs : Dist.dist o p + C < t := by linarith only [he, hlt]
  have hx := c.detour_le_of_thin (x := x) h hp (by
    dsimp only
    rw [gromovProduct_comm]
    exact hs.trans_le (min_le_left _ _))
  have hz := c.detour_le_of_thin (x := z) h hp (hs.trans_le (min_le_right _ _))
  rw [gromovProduct_eq]
  linarith only [hx, hz, he, hle, _root_.dist_triangle x p z, _root_.dist_comm x p]

theorem exists_bound_iff_thin :
    (let := c.vertexMetric; ∃ δ, HasGromovProductBound V δ) ↔ ∃ C, D.HasThinTriangles C := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, c.hasThinTriangles_of_bound h⟩
  · rintro ⟨_, h⟩
    exact ⟨_, c.bound_of_hasThinTriangles h⟩

end Connected

end SimpleGraph

open Metric SimpleGraph

/-- In a fixed generating family the product criterion for the word metric
is equivalent to thin triangles for the associated Cayley graph. -/
theorem Group.Generators.exists_bound_iff_thin {G ι : Type*} [Group G]
    (P : Group.Generators G ι) :
    (let := P.normedGroup; ∃ δ, HasGromovProductBound G δ) ↔
      ∃ C, (mulCayley (Set.range P.val)).HasThinTriangles C := by
  have h := P.mulCayley_connected.exists_bound_iff_thin
  rw [P.mulCayley_vertexMetric] at h
  exact h
