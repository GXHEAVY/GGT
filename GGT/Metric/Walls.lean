/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.SymmDiff

/-!
# Counting walls between vertices

**Source.** Cashen, *Notes on Coxeter Groups*,
[Definition 1.3.37 and Corollary 1.3.39, p. 191](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
describes the wall metric of median graphs. We give a local criterion for any
connected simple graph with a given family of cuts. The family can be infinite.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {x y z : V}

/-- A label belongs to W x if x lies on its chosen side. Each edge changes one label.
If the edge leads closer to z, its label must separate the starting vertex from z. -/
def IsWallMap (D : SimpleGraph V) (W : V → Set ι) : Prop :=
  ∀ ⦃x y⦄, D.Adj x y → ∃ i, W x ∆ W y = {i} ∧
    ∀ z, D.dist y z < D.dist x z → i ∈ W x ∆ W z

private theorem split_walls (W : V → Set ι) (x y z : V) :
    W x ∆ W z = (W x ∆ W y) ∆ (W y ∆ W z) := by
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- A shortest walk crosses each separating wall once, even when the whole
family of labels is infinite. -/
theorem IsWallMap.count (h : D.IsWallMap W) (hr : D.Reachable x z) :
    (W x ∆ W z).Finite ∧ (W x ∆ W z).ncard = D.dist x z := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  clear hr
  induction p with
  | nil => simp
  | @cons x y z a p ih =>
    rw [Walk.length_cons] at hp
    have e := a.reachable.dist_triangle_left z
    rw [dist_eq_one_iff_adj.mpr a] at e
    have := dist_le p
    obtain ⟨hf, hn⟩ := ih (by omega)
    obtain ⟨i, hi, hz⟩ := h a
    have hd : Disjoint (W x ∆ W y) (W y ∆ W z) := by
      rw [hi, disjoint_singleton_left]
      have hxy : i ∈ W x ∆ W y := hi.symm ▸ mem_singleton i
      have hxz := hz z (by omega)
      simp only [mem_symmDiff] at hxy hxz ⊢
      tauto
    rw [split_walls W x y z, hd.symmDiff_eq_sup]
    change ((W x ∆ W y) ∪ (W y ∆ W z)).Finite ∧
      ((W x ∆ W y) ∪ (W y ∆ W z)).ncard = _
    have hfin : (W x ∆ W y).Finite := hi.symm ▸ finite_singleton i
    refine ⟨hfin.union hf, ?_⟩
    rw [ncard_union_eq hd hfin hf, hn, hi, ncard_singleton]
    omega

theorem IsWallMap.dist_eq (h : D.IsWallMap W) (c : D.Connected) (x z : V) :
    D.dist x z = (W x ∆ W z).ncard :=
  (h.count (c x z)).2.symm

/-- The local test is also necessary. It suffices to know the cardinality
identity because distinct vertices have strictly positive distance. -/
theorem Connected.isWallMap_iff (c : D.Connected) :
    D.IsWallMap W ↔ ∀ x z, D.dist x z = (W x ∆ W z).ncard := by
  refine ⟨fun h ↦ h.dist_eq c, ?_⟩
  intro count x y a
  obtain ⟨i, hi⟩ := ncard_eq_one.mp ((count x y).symm.trans (dist_eq_one_iff_adj.mpr a))
  refine ⟨i, hi, fun z hz ↦ ?_⟩
  by_contra h
  have hd : Disjoint (W y ∆ W x) (W x ∆ W z) := by
    rwa [symmDiff_comm, hi, disjoint_singleton_left]
  have he : W y ∆ W z = insert i (W x ∆ W z) := by
    rw [split_walls W y x z, hd.symmDiff_eq_sup, symmDiff_comm, hi]
    exact singleton_union
  have hf : (W x ∆ W z).Finite :=
    finite_of_ncard_pos (by rw [← count]; omega)
  rw [count, count, he, ncard_insert_of_notMem h hf] at hz
  omega

/-- A vertex lies between the endpoints exactly when the two legs
have no separating wall in common. -/
theorem IsWallMap.mem_vertexInterval_iff (h : D.IsWallMap W) (c : D.Connected) :
    y ∈ D.vertexInterval x z ↔ Disjoint (W x ∆ W y) (W y ∆ W z) := by
  have hf := (h.count (c x y)).1
  have hg := (h.count (c y z)).1
  rw [c.mem_vertexInterval, h.dist_eq c, h.dist_eq c, h.dist_eq c, split_walls W x y z]
  constructor
  · intro he
    apply (ncard_union_eq_iff hf hg).mp
    exact le_antisymm (ncard_union_le _ _) (he.symm ▸
      ncard_le_ncard symmDiff_subset_union (hf.union hg))
  · intro hd
    rw [hd.symmDiff_eq_sup]
    exact (ncard_union_eq hd hf hg).symm

theorem IsWallMap.injective (h : D.IsWallMap W) (c : D.Connected) :
    Function.Injective W := by
  intro x y he
  apply c.dist_eq_zero_iff.mp
  rw [h.dist_eq c, Set.symmDiff_eq_empty.mpr he, ncard_empty]

/-- With the basepoint on every negative side, lying on a shortest
path from that basepoint amounts to inclusion of labels. -/
theorem IsWallMap.mem_vertexInterval_of_empty_iff (h : D.IsWallMap W) (c : D.Connected)
    (hx : W x = ∅) : y ∈ D.vertexInterval x z ↔ W y ⊆ W z := by
  rw [h.mem_vertexInterval_iff c, hx, Set.disjoint_left]
  simp only [Set.symmDiff_def, empty_sdiff, sdiff_empty, empty_union, mem_union, mem_sdiff]
  constructor
  · intro hd i hy
    by_contra hz
    exact hd hy (Or.inl ⟨hy, hz⟩)
  · rintro hs i hy (⟨_, hn⟩ | ⟨_, hn⟩)
    · exact hn (hs hy)
    · exact hn hy

end SimpleGraph
