/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallLabels
public import GGT.Metric.WallDual

/-!
# Changing the coordinates of a consistent choice

**Source.** Ovchinnikov, [Lemmas 5.1 and 5.2, pp. 14–15](https://arxiv.org/pdf/0704.0010#page=14),
identifies the unordered cuts of active coordinates with opposite semicubes.
We retain constants, allow infinite rows and transfer choices of sides
between any two exact labellings on the same connected graph.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι κ : Type*} {D : SimpleGraph V} {W : V → Set ι} {U : V → Set κ}

/-- An active label changes on some edge. -/
theorem IsWallMap.exists_crossing (h : D.IsWallMap W) (c : D.Connected)
    {i : ι} {x y : V} (hx : i ∈ W x) (hy : i ∉ W y) :
    ∃ u v, D.Adj u v ∧ W u ∆ W v = {i} ∧ i ∈ W u := by
  obtain ⟨p⟩ := c x y
  induction p with
  | nil => contradiction
  | @cons a b z e p ih =>
    by_cases hb : i ∈ W b
    · exact ih hb hy
    obtain ⟨j, hj, _⟩ := h e
    have he : i = j := by
      rw [← mem_singleton_iff, ← hj, mem_symmDiff]
      exact Or.inl ⟨hx, hb⟩
    exact ⟨a, b, e, he.symm ▸ hj, hx⟩

namespace WallDual

variable {s : Set ι}

/-- Include the full vertex set even if there are no constant labels. -/
def chosen (W : V → Set ι) (s : Set ι) : Set (Set V) := insert univ (range (side W s))

def relabel (W : V → Set ι) (U : V → Set κ) (s : Set ι) : Set κ :=
  {j | labelSide U j ∈ chosen W s}

theorem side_mem_chosen (W : V → Set ι) (s : Set ι) (i : ι) :
    side W s i ∈ chosen W s := .inr ⟨i, rfl⟩

theorem Consistent.meet_chosen (hs : Consistent W s) (v : Nonempty V)
    {A B : Set V} (ha : A ∈ chosen W s) (hb : B ∈ chosen W s) : (A ∩ B).Nonempty := by
  rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
  · exact ⟨v.some, trivial, trivial⟩
  · obtain ⟨x, h, _⟩ := hs j j
    exact ⟨x, trivial, h⟩
  · obtain ⟨x, h, _⟩ := hs i i
    exact ⟨x, h, trivial⟩
  · exact hs i j

private theorem compare_cut (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (s : Set ι) (j : κ) :
    labelSide U j ∈ chosen W s ∨ (labelSide U j)ᶜ ∈ chosen W s := by
  by_cases hj : ∃ x, j ∈ U x
  · by_cases hn : ∃ y, j ∉ U y
    · obtain ⟨u, v, e, hj', hu⟩ := k.exists_crossing c hj.choose_spec hn.choose_spec
      obtain ⟨i, hi, _⟩ := h e
      have same (z : V) : (i ∈ W z ↔ i ∈ W u) ↔ j ∈ U z := by
        rw [← h.mem_semicube_iff c e hi, k.mem_semicube_iff c e hj', iff_true_intro hu, iff_true]
      by_cases hs : i ∈ W u ↔ i ∈ s
      · left
        refine .inr ⟨i, ?_⟩
        ext z
        change (i ∈ W z ↔ i ∈ s) ↔ j ∈ U z
        rw [← hs, same]
      · right
        refine .inr ⟨i, ?_⟩
        ext z
        change (i ∈ W z ↔ i ∈ s) ↔ j ∉ U z
        have := same z
        tauto
    · exact .inl (.inl (eq_univ_of_forall fun y ↦ Classical.byContradiction fun hy ↦ hn ⟨y, hy⟩))
  · exact .inr (.inl (eq_univ_of_forall fun x hx ↦ hj ⟨x, hx⟩))

theorem chosen_relabel_subset (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (s : Set ι) : chosen U (relabel W U s) ⊆ chosen W s := by
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact .inl rfl
  by_cases hj : j ∈ relabel W U s
  · have he : side U (relabel W U s) j = labelSide U j := by
      ext x
      simp [side, labelSide, hj]
    rw [he]
    exact hj
  · have he : side U (relabel W U s) j = (labelSide U j)ᶜ := by
      ext x
      simp [side, labelSide, hj]
    rw [he]
    exact (compare_cut h k c s j).resolve_left hj

theorem Consistent.eq_of_chosen_subset (hs : Consistent W s) (v : Nonempty V)
    {s' : Set ι} (ht : chosen W s' ⊆ chosen W s) : s' = s := by
  ext i
  obtain ⟨x, hx, hy⟩ := hs.meet_chosen v (ht (side_mem_chosen W s' i)) (side_mem_chosen W s i)
  exact Iff.trans (Iff.symm hx) hy

theorem Consistent.relabel (hs : Consistent W s) (h : D.IsWallMap W)
    (k : D.IsWallMap U) (c : D.Connected) : Consistent U (WallDual.relabel W U s) := by
  have sub := chosen_relabel_subset h k c s
  exact fun i j ↦ hs.meet_chosen c.nonempty (sub (side_mem_chosen _ _ i))
    (sub (side_mem_chosen _ _ j))

theorem relabel_relabel (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (hs : Consistent W s) : relabel U W (relabel W U s) = s :=
  hs.eq_of_chosen_subset c.nonempty
    ((chosen_relabel_subset k h c _).trans (chosen_relabel_subset h k c s))

theorem chosen_relabel (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (hs : Consistent W s) : chosen U (relabel W U s) = chosen W s := by
  have sub := chosen_relabel_subset k h c (relabel W U s)
  rw [relabel_relabel h k c hs] at sub
  exact Subset.antisymm (chosen_relabel_subset h k c s) sub

/-- A change of coordinates fixes the vertex represented by a principal choice. -/
theorem relabel_vertex (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (x : V) : relabel W U (W x) = U x := by
  ext j
  have hmem : ∀ A ∈ chosen W (W x), x ∈ A := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · trivial
    · exact Iff.rfl
  exact Iff.symm (hmem _ (chosen_relabel_subset h k c _ (side_mem_chosen _ _ j)))

theorem relabel_trans {μ : Type*} (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (hs : Consistent W s) (R : V → Set μ) :
    relabel U R (relabel W U s) = relabel W R s := by
  ext i
  change labelSide R i ∈ chosen U (relabel W U s) ↔ labelSide R i ∈ chosen W s
  rw [chosen_relabel h k c hs]

end WallDual
end SimpleGraph
