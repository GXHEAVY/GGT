/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductBoundary
public import GGT.Metric.WallMedian

/-!
# Counting common walls and sampling a boundary choice

**Source.** Beyrer and Fioravanti, [§2.4, p. 18](https://arxiv.org/pdf/1810.08087#page=18),
count common hyperplanes to compute the product. Here a sequence need
only follow arbitrarily many fixed labels of a nonprincipal choice.
-/

@[expose] public section

open Filter Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o x y : V}

theorem IsWallMap.common_count (h : D.IsWallMap W) (g : D.IsMedianGraph) (o x y : V) :
    2 * ((W x ∆ W o) ∩ (W y ∆ W o)).ncard + D.dist x y =
      D.dist o x + D.dist o y := by
  have c := g.connected
  obtain ⟨m, hm, _⟩ := g.median x y o
  have eq : (W x ∆ W o) ∩ (W y ∆ W o) = W o ∆ W m := by
    rw [(h.isMedianVertex_iff c).mp hm]
    ext i
    simp only [mem_symmDiff, mem_inter_iff, wallMajority, mem_union]
    tauto
  rw [eq, (h.count (c o m)).2]
  have h₁ := c.mem_vertexInterval.mp hm.1
  have h₂ := c.mem_vertexInterval.mp hm.2.1
  have h₃ := c.mem_vertexInterval.mp hm.2.2
  rw [dist_comm (u := x) (v := m)] at h₁
  omega

theorem IsWallMap.common_bound (h : D.IsWallMap W) (g : D.IsMedianGraph)
    {F : Finset ι} (hx : (F : Set ι) ⊆ W x ∆ W o) (hy : (F : Set ι) ⊆ W y ∆ W o) :
    2 * F.card + D.dist x y ≤ D.dist o x + D.dist o y := by
  have hf := (h.count (g.connected x o)).1.inter_of_left (W y ∆ W o)
  have hl := ncard_le_ncard (subset_inter hx hy) hf
  rw [ncard_coe_finset] at hl
  have := h.common_count g o x y
  omega

namespace WallDual.Boundary

variable {b : Boundary W} {r : ℕ → V}

/-- For each threshold, a fixed finite set of more than that many
disagreements with the basepoint persists along the whole tail. -/
def Samples (b : Boundary W) (o : V) (r : ℕ → V) : Prop :=
  ∀ k : ℕ, ∃ F : Finset ι, k < F.card ∧ (F : Set ι) ⊆ b.val ∆ W o ∧
    ∀ᶠ n in atTop, r n ∈ b.sector F

theorem sector_diff {F : Finset ι} (hf : (F : Set ι) ⊆ b.val ∆ W o)
    (hx : x ∈ b.sector F) : (F : Set ι) ⊆ W x ∆ W o := by
  intro i hi
  have he := hf hi
  have hh : i ∈ W x ↔ i ∈ b.val := hx i hi
  rw [mem_symmDiff] at he ⊢
  tauto

theorem Samples.gromov (hr : b.Samples o r) (h : D.IsWallMap W) (g : D.IsMedianGraph) :
    D.IsGromovSequence o r := by
  intro k
  obtain ⟨F, hk, hf, ht⟩ := hr k
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have := h.common_bound g (sector_diff hf (hN i hi)) (sector_diff hf (hN j hj))
  omega

/-- Finitely many extra requirements can be imposed at each stage. -/
theorem realize (b : Boundary W) (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (F : ℕ → Finset ι) : ∃ r : ℕ → V, ∀ k, ∀ᶠ n in atTop, r n ∈ b.sector (F k) := by
  classical
  choose r hr using fun n ↦ b.sector_nonempty h g ((Finset.range (n + 1)).biUnion F)
  refine ⟨r, fun k ↦ (eventually_ge_atTop k).mono fun n hn i hi ↦ hr n i ?_⟩
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hi⟩

theorem exists_samples (b : Boundary W) (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (o : V) (G : Finset ι) :
    ∃ r : D.GromovSeq o, b.Samples o r.val ∧ ∀ᶠ n in atTop, r.val n ∈ b.sector G := by
  classical
  choose F hf hk using fun k ↦ (b.infinite_diff h g o).exists_subset_card_eq (k + 1)
  obtain ⟨r, hr⟩ := b.realize h g fun k ↦ F k ∪ G
  have hs : b.Samples o r := fun k ↦
    ⟨F k, by rw [hk]; omega, hf k, (hr k).mono fun _ hx i hi ↦ hx i (Finset.mem_union_left _ hi)⟩
  exact ⟨⟨r, hs.gromov h g⟩, hs,
    (hr 0).mono fun _ hx i hi ↦ hx i (Finset.mem_union_right _ hi)⟩

end WallDual.Boundary
end SimpleGraph
