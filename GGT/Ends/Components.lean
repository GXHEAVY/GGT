/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Ray

/-!
# One end from finite cuts

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§21](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=245).
We use the component description of ends and prove a sufficient condition
without local finiteness or a topology on ends.
-/

public section

namespace SimpleGraph

open Opposite

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {K : Set V}

/-- A connected family of vertices disjoint from the cut stays in one component. -/
theorem ComponentCompl.mem_of_map (c : E.Connected) (f : W → V)
    (ha : ∀ ⦃x y⦄, E.Adj x y → D.Adj (f x) (f y)) (hk : ∀ x, f x ∉ K)
    {C : D.ComponentCompl K} {x : W} (hx : f x ∈ C) (y : W) : f y ∈ C := by
  obtain ⟨p⟩ := c x y
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (mem_of_adj _ _ hx (hk _) (ha h))

/-- All other components are finite if one component has finite complement. -/
theorem ComponentCompl.unique_infinite [Infinite V] {C : D.ComponentCompl K}
    (h : C.suppᶜ.Finite) : ∃! U : D.ComponentCompl K, U.supp.Infinite := by
  refine ⟨C, Set.infinite_of_finite_compl h, ?_⟩
  intro U hU
  by_contra hne
  exact hU (h.subset (Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hne)))

/-- The unique infinite components automatically agree under enlargement of the cut. -/
theorem card_ends_of_unique_infinite
    (h : ∀ K : Finset V, ∃! C : D.ComponentCompl K, C.supp.Infinite) :
    Nat.card D.end = 1 := by
  have hc (K : Finset V) : ∃ C : D.ComponentCompl K,
      C.supp.Infinite ∧ ∀ U : D.ComponentCompl K, U.supp.Infinite → U = C := h K
  choose C hi hu using hc
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro e f
    apply Subtype.ext
    funext K
    exact (hu K.unop _ (end_component_infinite e K.unop)).trans
      (hu K.unop _ (end_component_infinite f K.unop)).symm
  · refine ⟨⟨fun K ↦ C K.unop, ?_⟩⟩
    intro K L f
    exact hu L.unop _ ((C K.unop).hom_infinite (CategoryTheory.le_of_op_hom f) (hi K.unop))

theorem card_ends_of_cofinite_component [Infinite V]
    (h : ∀ K : Finset V, ∃ C : D.ComponentCompl K, C.suppᶜ.Finite) :
    Nat.card D.end = 1 := by
  apply card_ends_of_unique_infinite
  intro K
  obtain ⟨_, hC⟩ := h K
  exact ComponentCompl.unique_infinite hC

end SimpleGraph
