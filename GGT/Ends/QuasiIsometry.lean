/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Map
public import GGT.Metric.QuasiIsometry

/-!
# Quasi-isometries induce bijections of graph ends

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=309).
We work with connected locally finite graphs and exhibit a bijection compatible
with the given map on vertices.
-/

public section

namespace SimpleGraph.Connected

open Set Opposite

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {f : V → W}
    (c : D.Connected) (d : E.Connected)

private theorem exists_cut (r : ℕ)
    (h : ∀ z, {x | E.dist z (f x) ≤ r}.Finite) (K : Finset W) :
    ∃ L : Finset V, ∀ x ∉ L, ∀ z ∈ K, r < E.dist z (f x) := by
  classical
  have fin := K.finite_toSet.biUnion (t := fun z ↦ {x | E.dist z (f x) ≤ r}) fun z _ ↦ h z
  exact ⟨fin.toFinset, fun x hx z hz ↦ lt_of_not_ge fun he ↦
    hx (fin.mem_toFinset.mpr (mem_biUnion hz he))⟩

variable [D.LocallyFinite]
include c

/-- A bounded displacement fixes all ends. -/
theorem mapsEnd_of_bounded {u : V → V} {r : ℕ} (h : ∀ x, D.dist (u x) x ≤ r)
    (e : D.end) : MapsEnd u e e := by
  classical
  intro K
  obtain ⟨L, hl⟩ := exists_cut (E := D) (f := id) r (fun z ↦ by
    simpa only [id_eq, dist_comm (u := z)] using c.finite_closedBall z r) K
  refine ⟨K ∪ L, fun x hx ↦ ?_⟩
  have hK := end_subset e (K := K) (L := K ∪ L) Finset.subset_union_left hx
  have hL := end_subset e (K := L) (L := K ∪ L) Finset.subset_union_right hx
  exact c.mem_of_dist_le hK (h x) (hl x hL.choose)

include d

/-- A quasi-isometric embedding induces a function on ends. -/
theorem exists_mapsEnd_of_embedding
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f)
    (e : D.end) : ∃ a : E.end, MapsEnd f e a := by
  let := c.vertexMetric
  let := d.vertexMetric
  obtain ⟨C, _, h⟩ := Metric.QuasiIsometricEmbedding.nat_bounds hf
  have bound (x y : V) : E.dist (f x) (f y) ≤ C * D.dist x y + C ∧
      D.dist x y ≤ C * E.dist (f x) (f y) + C := by
    have hx : (E.dist (f x) (f y) : ℝ) ≤ C * (D.dist x y : ℝ) + C ∧
        (D.dist x y : ℝ) ≤ C * (E.dist (f x) (f y) : ℝ) + C := h x y
    exact_mod_cast hx
  apply d.exists_mapsEnd (r := C + C) _ _ e
  · intro x y ha
    simpa [dist_eq_one_iff_adj.mpr ha.symm] using (bound y x).1
  · apply exists_cut
    intro z
    by_cases he : ∃ x, E.dist z (f x) ≤ C + C
    · obtain ⟨x, hx⟩ := he
      refine (c.finite_closedBall x (C * (C + C + (C + C)) + C)).subset fun y hy ↦ ?_
      have hy' : E.dist (f y) z ≤ C + C := by rwa [dist_comm]
      have hxy := (d.dist_triangle (u := f y) (v := z) (w := f x)).trans (Nat.add_le_add hy' hx)
      exact (bound y x).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hxy) _)
    · push Not at he
      exact Set.finite_empty.subset fun x hx ↦ (he x).not_ge hx

/-- The quasi-inverse supplies the inverse on ends. No topology on ends is required. -/
theorem exists_ends_equiv [E.LocallyFinite]
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometry f) :
    ∃ F : D.end ≃ E.end, ∀ e, MapsEnd f e (F e) := by
  let := c.vertexMetric
  let := d.vertexMetric
  obtain ⟨u, hu, R, h⟩ := Metric.QuasiIsometry.exists_quasiInverse hf
  obtain ⟨r, hr⟩ := exists_nat_gt R
  choose F hF using c.exists_mapsEnd_of_embedding d hf.1
  choose U hU using d.exists_mapsEnd_of_embedding c hu.1
  obtain ⟨x⟩ := c.nonempty
  obtain ⟨y⟩ := d.nonempty
  have h₁ (v : V) : D.dist (u (f v)) v ≤ r := by
    have he : (D.dist (u (f v)) v : ℝ) ≤ r := (h v y).1.trans hr.le
    exact_mod_cast he
  have h₂ (w : W) : E.dist (f (u w)) w ≤ r := by
    have he : (E.dist (f (u w)) w : ℝ) ≤ r := (h x w).2.trans hr.le
    exact_mod_cast he
  exact ⟨⟨F, U,
    fun e ↦ ((hU (F e)).comp (hF e)).unique (c.mapsEnd_of_bounded h₁ e),
    fun a ↦ ((hF (U a)).comp (hU a)).unique (d.mapsEnd_of_bounded h₂ a)⟩, hF⟩

end SimpleGraph.Connected
