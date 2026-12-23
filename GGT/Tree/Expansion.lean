/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Interval
public import Mathlib.Data.Set.Card

/-!
# External vertex boundaries in trees

**Source.** Riley, *What is amenability?*,
[pages 5–7](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=5).
We count distinct outside vertices. Rooting the tree gives a quantitative
bound in terms of a lower bound on the degree. For a forest, extend it to
a tree just to choose directions, as needed for the reverse implication of
[Schneider, Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5).
-/

@[expose] public section

namespace SimpleGraph

open Set

variable {V : Type*} {D : SimpleGraph V} {s : Set V}

/-- Vertices outside the set adjacent to at least one vertex of the set. -/
def externalBoundary (D : SimpleGraph V) (s : Set V) : Set V :=
  (⋃ x ∈ s, D.neighborSet x) \ s

theorem mem_externalBoundary {y : V} :
    y ∈ D.externalBoundary s ↔ (∃ x ∈ s, D.Adj x y) ∧ y ∉ s := by
  simp [externalBoundary]

theorem finite_externalBoundary (hf : ∀ x, (D.neighborSet x).Finite) (hs : s.Finite) :
    (D.externalBoundary s).Finite :=
  (hs.biUnion fun x _ ↦ hf x).sdiff

/-- Neighbours farther from a chosen root. -/
def outwardNeighbors (D : SimpleGraph V) (o x : V) : Set V :=
  {y ∈ D.neighborSet x | D.dist o x < D.dist o y}

/-- At most one neighbour is lost when we only count steps away from the root. -/
theorem IsTree.ncard_le_outwardNeighbors_add_one_of_le {T : SimpleGraph V}
    (t : T.IsTree) (hle : D ≤ T) (o x : V)
    (hf : (D.neighborSet x).Finite) :
    (D.neighborSet x).ncard ≤ {y ∈ D.neighborSet x | T.dist o x < T.dist o y}.ncard + 1 := by
  let C := {y ∈ D.neighborSet x | T.dist o x < T.dist o y}
  have fin : C.Finite := hf.subset fun _ h ↦ h.1
  let P := {y ∈ D.neighborSet x | T.dist o y < T.dist o x}
  have fp : P.Finite := hf.subset fun _ h ↦ h.1
  have one : P.ncard ≤ 1 := (ncard_le_one fp).mpr fun _ hy _ hz ↦
    t.parent_unique o (hle hy.1) (hle hz.1) hy.2 hz.2
  have cover : D.neighborSet x ⊆ C ∪ P := by
    intro y hy
    rcases (t.dist_ne_of_adj o (hle hy)).lt_or_gt with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  exact (ncard_le_ncard cover (fin.union fp)).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_left one _))

/-- At most one neighbour is lost when we only count steps away from the root. -/
theorem IsTree.ncard_le_outwardNeighbors_add_one (t : D.IsTree) (o x : V)
    (hf : (D.neighborSet x).Finite) :
    (D.neighborSet x).ncard ≤ (D.outwardNeighbors o x).ncard + 1 :=
  t.ncard_le_outwardNeighbors_add_one_of_le le_rfl o x hf

/-- If every degree is at least `k + 2`, each finite set has at least `k` times
as many outside neighbours, even when the forest is disconnected. -/
theorem IsAcyclic.mul_ncard_le_externalBoundary (h : D.IsAcyclic)
    (hf : ∀ x, (D.neighborSet x).Finite) {k : ℕ}
    (hd : ∀ x, k + 2 ≤ (D.neighborSet x).ncard) (hs : s.Finite) :
    k * s.ncard ≤ (D.externalBoundary s).ncard := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Set.eq_empty_of_isEmpty s]
  obtain ⟨T, hle, _, t⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show D ≤ ⊤ from le_top) h
  obtain ⟨o⟩ := t.connected.nonempty
  let C (x : V) := {y ∈ D.neighborSet x | T.dist o x < T.dist o y}
  have fin (x : V) : (C x).Finite := (hf x).subset fun _ h ↦ h.1
  have lower (x : V) : k + 1 ≤ (C x).ncard := by
    have h : k + 2 ≤ (C x).ncard + 1 :=
      (hd x).trans (t.ncard_le_outwardNeighbors_add_one_of_le hle o x (hf x))
    omega
  have count : (k + 1) * s.ncard ≤ (⋃ x ∈ s, C x).ncard := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simp
    | @insert x s hx hs ih =>
      have dis : Disjoint (C x) (⋃ y ∈ s, C y) := by
        refine Set.disjoint_left.mpr fun z hz h ↦ ?_
        obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp h
        exact hx ((t.parent_unique o (hle (Adj.symm hz.1))
          (hle (Adj.symm hyz.1)) hz.2 hyz.2).symm ▸ hy)
      rw [biUnion_insert, ncard_union_eq dis (fin x) (hs.biUnion fun y _ ↦ fin y),
        ncard_insert_of_notMem hx hs, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      exact Nat.add_le_add (lower x) ih
  have sub : (⋃ x ∈ s, C x) ⊆ s ∪ D.externalBoundary s := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    exact or_iff_not_imp_left.mpr fun h ↦ mem_externalBoundary.mpr ⟨⟨x, hx, hxy.1⟩, h⟩
  have := count.trans ((ncard_le_ncard sub (hs.union (finite_externalBoundary hf hs))).trans
    (ncard_union_le _ _))
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- If every degree is at least `k + 2`, each finite set has at least `k` times
as many outside neighbours, even when the set is disconnected. -/
theorem IsTree.mul_ncard_le_externalBoundary (t : D.IsTree)
    (hf : ∀ x, (D.neighborSet x).Finite) {k : ℕ}
    (hd : ∀ x, k + 2 ≤ (D.neighborSet x).ncard) (hs : s.Finite) :
    k * s.ncard ≤ (D.externalBoundary s).ncard :=
  t.isAcyclic.mul_ncard_le_externalBoundary hf hd hs

end SimpleGraph
