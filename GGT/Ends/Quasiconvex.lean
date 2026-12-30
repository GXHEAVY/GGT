/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductMap
public import GGT.Metric.Gates

/-!
# Quasiconvex subsets and near-minimisers of distance

**Sources.** Gouëzel, [§10, pp. 65–66](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=65),
uses one geodesic per pair and bounds the detour via a nearest point.
We allow a fixed error and round the product to a vertex threshold.
Dowdall et al., [Lemma 2.5](https://www.math.vanderbilt.edu/~dowdalsd/papers/HHG_surface-by-surface.pdf#page=6),
give preservation of quasiconvexity under quasi-isometric embeddings.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V U : Type*} {D : SimpleGraph V} {E : SimpleGraph U}
    {S : Set V} {C Q A : ℕ} {x a : V}

/-- At least one shortest walk per pair stays within Q of the subset. -/
def IsQuasiconvex (D : SimpleGraph V) (Q : ℕ) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ w : D.Walk x y, w.length = D.dist x y ∧
    ∀ z ∈ w.support, ∃ u ∈ S, D.dist z u ≤ Q

/-- An additive error A relative to the distance to every point of the subset. -/
def IsNearMinimizer (D : SimpleGraph V) (A : ℕ) (S : Set V) (x a : V) : Prop :=
  a ∈ S ∧ ∀ y ∈ S, D.dist x a ≤ D.dist x y + A

theorem IsIntervalConvex.isQuasiconvex (hc : D.IsIntervalConvex S) (c : D.Connected) :
    D.IsQuasiconvex 0 S := by
  intro x hx y hy
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  exact ⟨w, hw, fun z hz ↦ ⟨z, hc x hx y hy (c.mem_vertexInterval_of_shortest hw hz),
    dist_self.le⟩⟩

theorem IsGate.isNearMinimizer (hp : D.IsGate S x a) (c : D.Connected) :
    D.IsNearMinimizer 0 S x a := ⟨hp.1, hp.nearest c⟩

theorem exists_nearMinimizer (D : SimpleGraph V) (hs : S.Nonempty) (x : V) (A : ℕ) :
    ∃ a, D.IsNearMinimizer A S x a := by
  classical
  obtain ⟨b, hb⟩ := hs
  have he : ∃ n, ∃ y ∈ S, D.dist x y = n := ⟨_, b, hb, rfl⟩
  obtain ⟨a, ha, hd⟩ := Nat.find_spec he
  refine ⟨a, ha, fun y hy ↦ ?_⟩
  rw [hd]
  exact (Nat.find_min' he ⟨y, hy, rfl⟩).trans (Nat.le_add_right _ _)

theorem IsQuasiconvex.detour (hq : D.IsQuasiconvex Q S) (c : D.Connected)
    (ht : D.HasThinTriangles C) (hp : D.IsNearMinimizer A S x a) {y : V} (hy : y ∈ S) :
    D.dist x a + D.dist a y ≤ D.dist x y + 2 * (A + Q + 2 * C) + 1 := by
  obtain ⟨w, hw, hs⟩ := hq a hp.1 y hy
  let k := (D.dist x a + D.dist x y + 1 - D.dist a y) / 2
  have hl : D.dist x a + D.dist x y ≤ 2 * k + D.dist a y := by unfold k; omega
  obtain ⟨z, hz, he⟩ := c.near_of_low_product ht hl hw
  obtain ⟨u, hu, hd⟩ := hs z hz
  have hh := hp.2 u hu
  have h₁ := c.dist_triangle (u := x) (v := z) (w := u)
  have h₂ := c.dist_triangle (u := a) (v := x) (w := y)
  rw [dist_comm (u := a) (v := x)] at h₂
  unfold k at he
  omega

theorem IsQuasiconvex.near_diameter (hq : D.IsQuasiconvex Q S) (c : D.Connected)
    (ht : D.HasThinTriangles C) (hp : D.IsNearMinimizer A S x a)
    {b : V} (hb : D.IsNearMinimizer A S x b) :
    D.dist a b ≤ 3 * A + 2 * Q + 4 * C + 1 := by
  have h₁ := hq.detour c ht hp hb.1
  have := hb.2 a hp.1
  omega

theorem IsQuasiconvex.image (hq : D.IsQuasiconvex Q S) (c : D.Connected)
    (d : E.Connected) (ht : E.HasThinTriangles C) {f : V → U}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f) :
    ∃ R, E.IsQuasiconvex R (f '' S) := by
  obtain ⟨A, ha⟩ := c.embedding_dist_bounds d hf
  obtain ⟨M, hm⟩ := c.exists_near_image d ht hf
  refine ⟨M + (A * Q + A), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨u, hu, hs⟩ := hq x hx y hy
  obtain ⟨v, hv⟩ := d.exists_walk_length_eq_dist (f x) (f y)
  refine ⟨v, hv, fun z hz ↦ ?_⟩
  obtain ⟨t, ht', h₁⟩ := (hm hu hv).1 _ hz
  obtain ⟨s, hs', h₂⟩ := hs _ ht'
  exact ⟨f s, mem_image_of_mem _ hs', d.dist_triangle.trans
    (Nat.add_le_add h₁ ((ha t s).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A h₂) A)))⟩

end SimpleGraph
