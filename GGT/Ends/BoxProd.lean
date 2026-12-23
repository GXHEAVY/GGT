/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Components
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Ends of a Cartesian product of graphs

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§21](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=245).
The book treats infinite locally finite connected factors. The rectangle
argument below uses only connectedness and infinitude of both factors.
-/

public section

namespace SimpleGraph

variable {V W : Type*} [Infinite V] [Infinite W] {D : SimpleGraph V} {E : SimpleGraph W}

/-- The complement of the rectangle spanned by a cut is in a single component. -/
theorem Connected.boxProd_exterior (c : D.Connected) (d : E.Connected)
    (K : Finset (V × W)) :
    ∃ C : (D □ E).ComponentCompl K,
      C.suppᶜ ⊆ (Prod.fst '' (K : Set (V × W))) ×ˢ (Prod.snd '' (K : Set (V × W))) := by
  obtain ⟨a, ha⟩ := (K.finite_toSet.image Prod.fst).exists_notMem
  obtain ⟨b, hb⟩ := (K.finite_toSet.image Prod.snd).exists_notMem
  have hk : (a, b) ∉ (K : Set (V × W)) := fun h ↦ ha ⟨_, h, rfl⟩
  let C := (D □ E).componentComplMk hk
  have hC : (a, b) ∈ C := componentComplMk_mem _ hk
  have row (y : W) (hy : y ∉ Prod.snd '' (K : Set (V × W))) {x : V}
      (hx : (x, y) ∈ C) (z : V) : (z, y) ∈ C :=
    ComponentCompl.mem_of_map c (fun v ↦ (v, y)) (fun _ _ ↦ boxProd_adj_left.mpr)
      (fun _ h ↦ hy ⟨_, h, rfl⟩) hx z
  have col (x : V) (hx : x ∉ Prod.fst '' (K : Set (V × W))) {y : W}
      (hy : (x, y) ∈ C) (z : W) : (x, z) ∈ C :=
    ComponentCompl.mem_of_map d (fun w ↦ (x, w)) (fun _ _ ↦ boxProd_adj_right.mpr)
      (fun _ h ↦ hx ⟨_, h, rfl⟩) hy z
  refine ⟨C, ?_⟩
  rintro ⟨x, y⟩ hxy
  constructor
  · by_contra hx
    exact hxy (col x hx (row b hb hC x) y)
  · by_contra hy
    exact hxy (row y hy (col a ha hC y) x)

/-- Two infinite connected factors give exactly one end. -/
theorem Connected.card_ends_boxProd (c : D.Connected) (d : E.Connected) :
    Nat.card (D □ E).end = 1 := by
  apply card_ends_of_cofinite_component
  intro K
  obtain ⟨C, hC⟩ := c.boxProd_exterior d K
  exact ⟨C, ((K.finite_toSet.image _).prod (K.finite_toSet.image _)).subset hC⟩

end SimpleGraph
