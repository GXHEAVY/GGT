/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductBoundary
public import GGT.Metric.Hyperbolicity

/-!
# Comparing product thresholds along quasi-isometric embeddings

**Source.** Gouëzel, [§16, pp. 105–106](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105),
compares products using geodesic stability. We use an integer threshold
in the graph and allow unrelated basepoints.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {C : ℕ}
    {o : V} {p : W} {r s : ℕ → V} {f : V → W}

namespace Connected

variable (c : D.Connected)
include c

theorem high_product {x y z : V} {k : ℕ} (hz : z ∈ D.vertexInterval x y)
    (h : 2 * k + D.dist x y < D.dist o x + D.dist o y) : k < D.dist o z := by
  have he := c.mem_vertexInterval.mp hz
  have ha := c.dist_triangle (u := o) (v := z) (w := x)
  have hb := c.dist_triangle (u := o) (v := z) (w := y)
  rw [dist_comm (u := z) (v := x)] at ha
  omega

theorem near_of_low_product (h : D.HasThinTriangles C) {x y : V} {k : ℕ}
    (hl : D.dist o x + D.dist o y ≤ 2 * k + D.dist x y)
    {w : D.Walk x y} (hw : w.length = D.dist x y) :
    ∃ z ∈ w.support, D.dist o z ≤ k + 2 * C := by
  by_cases hy : D.dist o y ≤ k
  · exact ⟨_, w.end_mem_support, by omega⟩
  by_cases hx : D.dist o x ≤ k
  · exact ⟨_, w.start_mem_support, by omega⟩
  let n := D.dist o x - k
  have hn : n ≤ D.dist x y := by unfold n; omega
  let z := w.getVert n
  have hz : D.dist x z = n := c.dist_getVert_of_shortest hw hn
  have hi : z ∈ D.vertexInterval x y :=
    c.mem_vertexInterval_of_shortest hw (w.getVert_mem_support n)
  obtain ⟨u, hu⟩ := c.exists_walk_length_eq_dist x o
  obtain ⟨v, hv⟩ := c.exists_walk_length_eq_dist y o
  obtain ⟨t, ht, he⟩ := h hi hu hv
  refine ⟨z, w.getVert_mem_support _, ?_⟩
  have hs := c.dist_triangle (u := o) (v := t) (w := z)
  rw [dist_comm (u := t) (v := z)] at hs
  unfold n at hz
  rcases ht with hx | hy'
  · have hp := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hu hx)
    rw [dist_comm (u := x) (v := o), dist_comm (u := t) (v := o)] at hp
    have h₁ := c.dist_triangle (u := x) (v := t) (w := z)
    rw [dist_comm (u := t) (v := z)] at h₁
    omega
  · have hp := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hv hy')
    rw [dist_comm (u := y) (v := o), dist_comm (u := t) (v := o)] at hp
    have h₁ := c.dist_triangle (u := z) (v := t) (w := y)
    rw [dist_comm (u := t) (v := y)] at h₁
    have h₂ := c.mem_vertexInterval.mp hi
    omega

variable (d : E.Connected)
include d

theorem sharesProducts_iff_of_embedding (h : E.HasThinTriangles C)
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f) :
    D.SharesProducts o r s ↔ E.SharesProducts p (f ∘ r) (f ∘ s) := by
  obtain ⟨A, ha⟩ := c.embedding_dist_bounds d hf
  obtain ⟨M, hm⟩ := c.exists_near_image d h hf
  constructor
  · intro hr k
    obtain ⟨N, hN⟩ := hr (A * (E.dist (f o) p + (k + 2 * C + M)) + A)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    by_contra! hn
    obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist (r i) (s j)
    obtain ⟨v, hv⟩ := d.exists_walk_length_eq_dist (f (r i)) (f (s j))
    obtain ⟨z, hz, he⟩ := d.near_of_low_product h hn hv
    obtain ⟨u, hu, hd⟩ := (hm hw hv).1 z hz
    have hs : E.dist (f o) (f u) ≤ E.dist (f o) p + (k + 2 * C + M) :=
      d.dist_triangle.trans (Nat.add_le_add_left
        (d.dist_triangle.trans (Nat.add_le_add he hd)) _)
    exact (c.high_product (c.mem_vertexInterval_of_shortest hw hu) (hN i hi j hj)).not_ge
      ((ha o u).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hs) A))
  · intro hr k
    obtain ⟨B, hb⟩ := c.thin_of_embedding d h hf
    obtain ⟨N, hN⟩ := hr (E.dist p (f o) + (A * (k + 2 * B) + A + M))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    by_contra! hn
    obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist (r i) (s j)
    obtain ⟨v, hv⟩ := d.exists_walk_length_eq_dist (f (r i)) (f (s j))
    obtain ⟨u, hu, he⟩ := c.near_of_low_product hb hn hw
    obtain ⟨z, hz, hd⟩ := (hm hw hv).2 u hu
    have hs := (ha o u).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A he) A)
    exact (d.high_product (d.mem_vertexInterval_of_shortest hv hz) (hN i hi j hj)).not_ge
      (d.dist_triangle.trans (Nat.add_le_add_left
        (d.dist_triangle.trans (Nat.add_le_add hs hd)) _))

end Connected
end SimpleGraph
