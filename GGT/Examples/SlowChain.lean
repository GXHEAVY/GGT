/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Overlap
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

/-!
# The simplex graph of consecutive finite layers

**Sources.** Krön and Möller,
[Example 3.12, p. 1005](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=12),
give a graph with a metric end but no quasi-geodesic. For a median example we use
[Bandelt and van de Vel, §2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6).
Here large cliques have to change many labels to move past a layer.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace SlowChain

/-- Join valid labels within and between consecutive layers.
Unused labels are isolated. -/
def base : SimpleGraph (ℕ × ℕ) where
  Adj i j := i ≠ j ∧ i.2 ≤ i.1 ∧ j.2 ≤ j.1 ∧ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

noncomputable instance : base.LocallyFinite := fun i ↦ by
  have h : (base.neighborSet i).Finite := by
    refine ((Set.finite_Iic (i.1 + 1)).prod (Set.finite_Iic (i.1 + 1))).subset ?_
    exact fun _ hx ↦ ⟨hx.2.2.2.2, hx.2.2.1.trans hx.2.2.2.2⟩
  exact h.fintype

abbrev Vertex := Simplex.Vertex base
abbrev graph := Simplex.graph base
abbrev root := Simplex.origin base

def layer (n : ℕ) : Finset (ℕ × ℕ) := ({n} : Finset ℕ) ×ˢ Finset.range (n + 1)

theorem layer_card (n : ℕ) : (layer n).card = n + 1 := by simp [layer]

def level (n : ℕ) : Vertex := by
  refine ⟨layer n ∪ layer (n + 1), ?_⟩
  intro i hi j hj hn
  simp only [Finset.mem_coe, Finset.mem_union, layer, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range] at hi hj
  exact ⟨hn, by omega, by omega, by omega, by omega⟩

theorem overlap (n : ℕ) : n < ((level n).val ∩ (level (n + 1)).val).card := by
  have hs : layer (n + 1) ⊆ (level n).val ∩ (level (n + 1)).val :=
    fun _ hi ↦ Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inr hi),
      Finset.mem_union.mpr (.inl hi)⟩
  apply lt_of_lt_of_le _ (Finset.card_le_card hs)
  rw [layer_card]
  omega

def direction : graph.BallEnd root := Simplex.ofOverlap level overlap

/-- The maximum layer index, zero for the empty clique. -/
def height (x : Vertex) : ℕ := x.val.sup Prod.fst

theorem height_step {x y : Vertex} {i : ℕ × ℕ} (hx : i ∈ x.val) (hy : i ∈ y.val) :
    height y ≤ height x + 1 := by
  have hi : i.1 ≤ height x := Finset.le_sup (f := Prod.fst) hx
  refine Finset.sup_le fun j hj ↦ ?_
  by_cases h : i = j
  · subst j
    exact Nat.le_succ_of_le hi
  exact (y.property hy hj h).2.2.2.2.trans (Nat.succ_le_succ hi)

theorem size_bound (x : Vertex) : x.val.card ≤ 3 * (height x + 2) + 1 := by
  by_cases h : x.val.Nonempty
  · obtain ⟨i, hi⟩ := h
    let box := Finset.Icc (i.1 - 1) (i.1 + 1) ×ˢ Finset.range (i.1 + 2)
    have hs : x.val ⊆ insert i box := by
      intro j hj
      by_cases he : i = j
      · exact Finset.mem_insert.mpr (.inl he.symm)
      obtain ⟨_, _, hv, ha, hb⟩ := x.property hi hj he
      exact Finset.mem_insert.mpr (.inr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hb⟩, Finset.mem_range.mpr (by omega)⟩))
    have ht : i.1 ≤ height x := Finset.le_sup (f := Prod.fst) hi
    apply (Finset.card_le_card hs).trans
    apply (Finset.card_insert_le _ _).trans
    unfold box
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

end SlowChain
