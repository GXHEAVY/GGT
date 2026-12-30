/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.GateEnd
public import GGT.Metric.MedianProduct

/-!
# Two sets of wall coordinates on a Cartesian product

**Source.** Ovchinnikov,
[Example 6.1 and Corollary 6.1, p. 17](https://arxiv.org/pdf/0704.0010#page=17),
uses a disjoint sum of label sets for a product of partial cubes. Here rows may be
infinite and we also calculate the effect of projecting towards a product.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V U ι κ : Type*} {D : SimpleGraph V} {E : SimpleGraph U}
  {W : V → Set ι} {T : U → Set κ} {r : Set ι} {t : Set κ}

def sumRow (r : Set ι) (t : Set κ) : Set (ι ⊕ κ) :=
  {i | Sum.elim (· ∈ r) (· ∈ t) i}

def productWalls (W : V → Set ι) (T : U → Set κ) (x : V × U) : Set (ι ⊕ κ) :=
  sumRow (W x.1) (T x.2)

theorem IsWallMap.boxProd (h : D.IsWallMap W) (k : E.IsWallMap T)
    (c : D.Connected) (d : E.Connected) : (D □ E).IsWallMap (productWalls W T) := by
  intro x y a
  rcases boxProd_adj.mp a with ⟨ha, he⟩ | ⟨ha, he⟩
  · obtain ⟨i, hi, hs⟩ := h ha
    refine ⟨Sum.inl i, ?_, fun z hz ↦ ?_⟩
    · ext (j | j)
      · change (j ∈ W x.1 ∆ W y.1) ↔ _
        simp [hi]
      · change (j ∈ T x.2 ∆ T y.2) ↔ _
        simp [he]
    · rw [c.dist_boxProd d, c.dist_boxProd d, he] at hz
      exact hs z.1 (by omega)
  · obtain ⟨i, hi, hs⟩ := k ha
    refine ⟨Sum.inr i, ?_, fun z hz ↦ ?_⟩
    · ext (j | j)
      · change (j ∈ W x.1 ∆ W y.1) ↔ _
        simp [he]
      · change (j ∈ T x.2 ∆ T y.2) ↔ _
        simp [hi]
    · rw [c.dist_boxProd d, c.dist_boxProd d, he] at hz
      exact hs z.2 (by omega)

theorem sumRow_mem_range :
    sumRow r t ∈ range (productWalls W T) ↔ r ∈ range W ∧ t ∈ range T := by
  constructor
  · rintro ⟨⟨x, y⟩, he⟩
    exact ⟨⟨x, Set.ext fun i ↦ Set.ext_iff.mp he (.inl i)⟩,
      ⟨y, Set.ext fun j ↦ Set.ext_iff.mp he (.inr j)⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact ⟨(x, y), rfl⟩

namespace WallDual

theorem Consistent.boxProd [Nonempty V] [Nonempty U] (h : Consistent W r)
    (k : Consistent T t) : Consistent (productWalls W T) (sumRow r t) := by
  rintro (i | i) (j | j)
  · obtain ⟨x, hx, hy⟩ := h i j
    exact ⟨(x, Classical.ofNonempty), hx, hy⟩
  · obtain ⟨x, hx, _⟩ := h i i
    obtain ⟨y, hy, _⟩ := k j j
    exact ⟨(x, y), hx, hy⟩
  · obtain ⟨y, hy, _⟩ := k i i
    obtain ⟨x, hx, _⟩ := h j j
    exact ⟨(x, y), hy, hx⟩
  · obtain ⟨y, hx, hy⟩ := k i j
    exact ⟨(Classical.ofNonempty, y), hx, hy⟩

theorem gateRow_product {s : Set V} {u : Set U} (hs : s.Nonempty) (hu : u.Nonempty) :
    gateRow (productWalls W T) (s ×ˢ u) (sumRow r t) =
      sumRow (gateRow W s r) (gateRow T u t) := by
  ext (i | i)
  · change (i ∈ r ↔ ∃ x ∈ s ×ˢ u, x.1 ∈ side W r i) ↔
      (i ∈ r ↔ ∃ x ∈ s, x ∈ side W r i)
    exact iff_congr Iff.rfl ⟨fun ⟨x, hx, he⟩ ↦ ⟨x.1, hx.1, he⟩,
      fun ⟨x, hx, he⟩ ↦ ⟨(x, hu.choose), ⟨hx, hu.choose_spec⟩, he⟩⟩
  · change (i ∈ t ↔ ∃ x ∈ s ×ˢ u, x.2 ∈ side T t i) ↔
      (i ∈ t ↔ ∃ x ∈ u, x ∈ side T t i)
    exact iff_congr Iff.rfl ⟨fun ⟨x, hx, he⟩ ↦ ⟨x.2, hx.2, he⟩,
      fun ⟨x, hx, he⟩ ↦ ⟨(hs.choose, x), ⟨hs.choose_spec, hx⟩, he⟩⟩

end WallDual
end SimpleGraph
