/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallClass

/-!
# Fibres of the wall map to the Gromov boundary

**Source.** Oyakawa, [Lemma 5.3](https://arxiv.org/pdf/2509.04613v2#page=21),
compares the Roller distance with his hyperbolicity parameter. Here
we bound the number of disagreements by the vertex thin-triangle
constant using a gate to the opposite sector.
-/

@[expose] public section

open Filter Set
open scoped symmDiff

namespace SimpleGraph.WallDual.Boundary

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}
    {b d : Boundary W} {C : ℕ}

theorem card_le_of_toGromov_eq (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (ht : D.HasThinTriangles C) (he : b.toGromov h g o = d.toGromov h g o)
    {F : Finset ι} (hf : (F : Set ι) ⊆ b.val ∆ d.val) : F.card ≤ C := by
  have c := g.connected
  obtain ⟨p, hp⟩ := b.sector_nonempty h g F
  obtain ⟨q, hq, _⟩ := g.existsUnique_gate (d.sector_nonempty h g F)
    (d.sector_convex h c F) p
  obtain ⟨r, hr, hu⟩ := b.exists_samples h g o F
  obtain ⟨s, hs, hv⟩ := d.exists_samples h g o F
  rw [toGromov_eq h g hr, toGromov_eq h g hs, GromovBoundary.exact_iff c ht] at he
  obtain ⟨N, hN⟩ := he (D.dist o p + D.dist p q + C)
  obtain ⟨i, hi, hx, hy⟩ := ((eventually_ge_atTop N).and (hu.and hv)).exists
  have hd (x : V) (ha : x ∈ b.sector F) : (F : Set ι) ⊆ W x ∆ W q := by
    intro a ha'
    have h₁ : a ∈ W x ↔ a ∈ b.val := ha a ha'
    have h₂ : a ∈ W q ↔ a ∈ d.val := hq.1 a ha'
    have h₃ := hf ha'
    rw [mem_symmDiff] at h₃ ⊢
    tauto
  have lower := h.common_bound g (hd p hp) (hd _ hx)
  rw [dist_comm (u := q) (v := p)] at lower
  let := c.vertexMetric
  have high : Dist.dist p q + C < Metric.gromovProduct p (s.val i) (r.val i) := by
    rw [Metric.gromovProduct_eq, _root_.dist_comm (s.val i) (r.val i)]
    change (D.dist p q : ℝ) + C <
      ((D.dist p (s.val i) : ℝ) + D.dist p (r.val i) - D.dist (r.val i) (s.val i)) / 2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_sub_iff_add_lt]
    have ha := c.dist_triangle (u := o) (v := p) (w := r.val i)
    have hb := c.dist_triangle (u := o) (v := p) (w := s.val i)
    have hc := hN i hi i hi
    exact_mod_cast (show (D.dist p q + C) * 2 + D.dist (r.val i) (s.val i) <
      D.dist p (s.val i) + D.dist p (r.val i) by omega)
  have upper := c.detour_le_of_thin (x := r.val i) ht (hq.2 _ hy) high
  have ub : D.dist p q + D.dist q (r.val i) ≤ D.dist p (r.val i) + 2 * C := by
    change (D.dist p q : ℝ) + D.dist q (r.val i) ≤ D.dist p (r.val i) + 2 * C at upper
    exact_mod_cast upper
  omega

theorem toGromov_eq_iff (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (ht : D.HasThinTriangles C) :
    b.toGromov h g o = d.toGromov h g o ↔ (b.val ∆ d.val).Finite := by
  refine ⟨fun he ↦ ?_, fun hf ↦ toGromov_eq_of_finite h g hf o⟩
  by_contra hi
  obtain ⟨F, hf, hk⟩ := Set.Infinite.exists_subset_card_eq hi (C + 1)
  have := card_le_of_toGromov_eq h g ht he hf
  omega

theorem ncard_le_of_toGromov_eq (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (ht : D.HasThinTriangles C) (he : b.toGromov h g o = d.toGromov h g o) :
    (b.val ∆ d.val).ncard ≤ C := by
  have ha := (toGromov_eq_iff h g ht).mp he
  have hc := card_le_of_toGromov_eq h g ht he (F := ha.toFinset) (by simp)
  rwa [← ncard_coe_finset, ha.coe_toFinset] at hc

end SimpleGraph.WallDual.Boundary
