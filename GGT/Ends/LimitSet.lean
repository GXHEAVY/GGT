/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BoundaryMap
public import GGT.Ends.CoarseProjection

/-!
# Transporting classes with representatives in a subset

**Source.** Compare the accumulation set of Dey and Kapovich,
[§2.5, pp. 10–11](https://arxiv.org/pdf/2301.02354v3#page=10).
We use ambient sequence classes, allowing arbitrary subsets, and
the embedding comparison of Gouëzel,
[§16, pp. 105–109](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105).
-/

@[expose] public section

open Set

namespace SimpleGraph.GromovBoundary

variable {V U : Type*} {D : SimpleGraph V} {E : SimpleGraph U}
    {o : V} {S T : Set V} {x : D.GromovBoundary o} {C K : ℕ}

theorem Represented.of_near (hx : x.Represented S) (c : D.Connected)
    (h : ∀ a ∈ S, ∃ b ∈ T, D.dist b a ≤ K) : x.Represented T := by
  obtain ⟨r, rfl, hr⟩ := hx
  choose t ht he using fun i ↦ h _ (hr i)
  have hm : D.IsGromovSequence o t := by
    intro k
    obtain ⟨N, hN⟩ := r.property (k + K + K)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have ha := hN i hi j hj
    have h₁ := he i
    have h₂ := he j
    have h₃ := c.dist_triangle (u := o) (v := t i) (w := r.val i)
    have h₄ := c.dist_triangle (u := o) (v := t j) (w := r.val j)
    have h₅ := c.dist_triangle (u := t i) (v := r.val i) (w := t j)
    have h₆ := c.dist_triangle (u := r.val i) (v := r.val j) (w := t j)
    rw [dist_comm (u := r.val j)] at h₆
    omega
  exact ⟨⟨t, hm⟩, sound (SharesProducts.of_close c r.property he), ht⟩

theorem represented_image_iff (c : D.Connected) (d : E.Connected)
    (ht : E.HasThinTriangles C) {f : V → U}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f)
    (p : U) (x : D.GromovBoundary o) :
    (map c d ht hf p x).Represented (f '' S) ↔ x.Represented S := by
  constructor
  · rintro ⟨s, hs, ha⟩
    choose r hr he using ha
    have hm : f ∘ r = s.val := funext he
    have hg : D.IsGromovSequence o r :=
      (c.sharesProducts_iff_of_embedding d ht hf (p := p)).mpr (by rw [hm]; exact s.property)
    refine ⟨⟨r, hg⟩, map_injective c d ht hf p ?_, hr⟩
    rw [map_mk, ← hs]
    exact congrArg mk (Subtype.ext hm)
  · rintro ⟨r, rfl, hr⟩
    rw [map_mk]
    exact ⟨_, rfl, fun i ↦ mem_image_of_mem _ (hr i)⟩

theorem projected_image_iff (c : D.Connected) (d : E.Connected)
    (ht : E.HasThinTriangles C) {f : V → U}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f)
    {Q A : ℕ} (hq : D.IsQuasiconvex Q S) (p : U) (r : D.GromovSeq o) {v : ℕ → U}
    (hv : ∀ n, E.IsNearMinimizer A (f '' S) (f (r.val n)) (v n)) :
    (∀ k : ℕ, ∃ i, k < E.dist p (v i)) ↔ (mk r).Represented S := by
  obtain ⟨Q', he⟩ := hq.image c d ht hf
  rw [← represented_image_iff c d ht hf p, map_mk]
  exact (he.represented_iff_unbounded d ht hv).symm

end SimpleGraph.GromovBoundary
