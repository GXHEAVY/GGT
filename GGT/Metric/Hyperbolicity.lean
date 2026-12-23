/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Morse
public import GGT.Metric.QuasiIsometry

/-!
# Hyperbolicity under quasi-isometric embeddings of graphs

**Source.** Gouëzel,
[Quasi-isometry invariance](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=85).
The discrete Morse lemma lets us pull thin triangles back along a
quasi-isometric embedding. Coarse density is only used to reverse the map.
-/

public section

namespace SimpleGraph.Connected

open Metric

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}
  (c : D.Connected) (d : E.Connected) {f : V → W} {C A : ℕ} {x y z : V}

include c

theorem exists_shortest_through (hz : z ∈ D.vertexInterval x y) :
    ∃ w : D.Walk x y, w.length = D.dist x y ∧ z ∈ w.support := by
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x z
  obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist z y
  exact ⟨p.append q, by rw [Walk.length_append, hp, hq, c.mem_vertexInterval.mp hz],
    by rw [Walk.mem_support_append_iff]; exact .inl p.end_mem_support⟩

theorem map_shortest_isQuasiGeodesic
    (hf : ∀ x y, E.dist (f x) (f y) ≤ A * D.dist x y + A ∧
      D.dist x y ≤ A * E.dist (f x) (f y) + A)
    {w : D.Walk x y} (hw : w.length = D.dist x y) :
    E.IsQuasiGeodesic (2 * A) w.length (f ∘ w.getVert) := by
  constructor
  · intro i hi
    apply (hf _ _).1.trans
    rw [dist_eq_one_iff_adj.mpr (w.adj_getVert_succ hi), mul_one, two_mul]
  · intro i j hi hj
    have ht := c.dist_triangle (u := x) (v := w.getVert j) (w := w.getVert i)
    rw [c.dist_getVert_of_shortest hw (hi.trans_eq hw),
      c.dist_getVert_of_shortest hw (hj.trans_eq hw), dist_comm (u := w.getVert j)] at ht
    simp only [Function.comp_apply, mul_add, mul_one, mul_assoc]
    have := (hf (w.getVert i) (w.getVert j)).2
    omega

include d

theorem embedding_dist_bounds
    (hf : let := c.vertexMetric; let := d.vertexMetric; QuasiIsometricEmbedding f) :
    ∃ A : ℕ, ∀ x y, E.dist (f x) (f y) ≤ A * D.dist x y + A ∧
      D.dist x y ≤ A * E.dist (f x) (f y) + A := by
  let := c.vertexMetric
  let := d.vertexMetric
  obtain ⟨A, _, ha⟩ := QuasiIsometricEmbedding.nat_bounds hf
  refine ⟨A, fun x y ↦ ?_⟩
  have he : (E.dist (f x) (f y) : ℝ) ≤ A * (D.dist x y : ℝ) + A ∧
      (D.dist x y : ℝ) ≤ A * (E.dist (f x) (f y) : ℝ) + A := ha x y
  exact_mod_cast he

/-- The image of any shortest walk and any shortest walk joining its images
are at uniformly bounded Hausdorff distance in the target. -/
theorem exists_near_image (h : E.HasThinTriangles C)
    (hf : let := c.vertexMetric; let := d.vertexMetric; QuasiIsometricEmbedding f) :
    ∃ M : ℕ, ∀ {x y : V} {w : D.Walk x y}, w.length = D.dist x y →
      ∀ {p : E.Walk (f x) (f y)}, p.length = E.dist (f x) (f y) →
        (∀ v ∈ p.support, ∃ u ∈ w.support, E.dist v (f u) ≤ M) ∧
        ∀ u ∈ w.support, ∃ v ∈ p.support, E.dist (f u) v ≤ M := by
  obtain ⟨A, ha⟩ := c.embedding_dist_bounds d hf
  obtain ⟨M, hm⟩ := d.morse h (2 * A)
  refine ⟨M, ?_⟩
  intro x y w hw p hp
  have he := hm (c.map_shortest_isQuasiGeodesic ha hw)
  simp only [Function.comp_apply] at he
  rw [Walk.getVert_zero, Walk.getVert_length] at he
  constructor
  · intro v hv
    obtain ⟨i, _, hi⟩ := (he p hp).1 v hv
    exact ⟨_, w.getVert_mem_support i, hi⟩
  · intro u hu
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    exact (he p hp).2 i hi

/-- Thin triangles pull back along a quasi-isometric embedding. -/
theorem thin_of_embedding (h : E.HasThinTriangles C)
    (hf : let := c.vertexMetric; let := d.vertexMetric; QuasiIsometricEmbedding f) :
    ∃ B, D.HasThinTriangles B := by
  obtain ⟨A, ha⟩ := c.embedding_dist_bounds d hf
  obtain ⟨M, hm⟩ := c.exists_near_image d h hf
  refine ⟨A * (M + C + M) + A, ?_⟩
  intro x y z o hz p q hp hq
  obtain ⟨w, hw, hwz⟩ := c.exists_shortest_through hz
  obtain ⟨w', hw'⟩ := d.exists_walk_length_eq_dist (f x) (f y)
  obtain ⟨p', hp'⟩ := d.exists_walk_length_eq_dist (f x) (f o)
  obtain ⟨q', hq'⟩ := d.exists_walk_length_eq_dist (f y) (f o)
  obtain ⟨v, hv, hd⟩ := (hm hw hw').2 z hwz
  obtain ⟨u, hu, hdu⟩ := h (d.mem_vertexInterval_of_shortest hw' hv) hp' hq'
  have hnear : ∃ t, (t ∈ p.support ∨ t ∈ q.support) ∧ E.dist u (f t) ≤ M := by
    rcases hu with hu | hu
    · obtain ⟨t, ht, he⟩ := (hm hp hp').1 u hu
      exact ⟨t, Or.inl ht, he⟩
    · obtain ⟨t, ht, he⟩ := (hm hq hq').1 u hu
      exact ⟨t, Or.inr ht, he⟩
  obtain ⟨t, ht, he⟩ := hnear
  have hb : E.dist (f z) (f t) ≤ M + C + M :=
    d.dist_triangle.trans (Nat.add_le_add (d.dist_triangle.trans (Nat.add_le_add hd hdu)) he)
  exact ⟨t, ht, (ha z t).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hb) _)⟩

theorem bound_of_embedding
    (hf : let := c.vertexMetric; let := d.vertexMetric; QuasiIsometricEmbedding f)
    (h : let := d.vertexMetric; ∃ δ, HasGromovProductBound W δ) :
    let := c.vertexMetric
    ∃ δ, HasGromovProductBound V δ := by
  obtain ⟨_, ht⟩ := d.exists_bound_iff_thin.mp h
  exact c.exists_bound_iff_thin.mpr (c.thin_of_embedding d ht hf)

/-- Hyperbolicity of connected graphs is a quasi-isometry invariant. -/
theorem bound_iff_of_quasiIsometry
    (hf : let := c.vertexMetric; let := d.vertexMetric; QuasiIsometry f) :
    (let := c.vertexMetric; ∃ δ, HasGromovProductBound V δ) ↔
      (let := d.vertexMetric; ∃ δ, HasGromovProductBound W δ) := by
  let := c.vertexMetric
  let := d.vertexMetric
  obtain ⟨u, hu, _⟩ := QuasiIsometry.exists_quasiInverse hf
  exact ⟨d.bound_of_embedding c hu.1, c.bound_of_embedding d hf.1⟩

end Connected

end SimpleGraph
