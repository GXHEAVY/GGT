/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Gates
public import GGT.Metric.WallMedian

/-!
# Halfspaces of a wall map

**Source.** [Cashen, Definition 1.3.37, p. 191](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191).
We allow the empty and full sides. We work with supplied coordinates and
prove convexity on both sides, without assuming the median property.
-/

@[expose] public section

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}

def IsHalfspace (D : SimpleGraph V) (s : Set V) : Prop :=
  D.IsIntervalConvex s ∧ D.IsIntervalConvex sᶜ

theorem IsWallMap.isHalfspace (h : D.IsWallMap W) (c : D.Connected) (i : ι) :
    D.IsHalfspace {x | i ∈ W x} := by
  constructor <;> intro x hx y hy z hz <;>
    have hd := (Set.disjoint_left.mp ((h.mem_vertexInterval_iff c).mp hz)) (a := i) <;>
    simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx hy hd ⊢ <;>
    tauto

namespace WallDual

/-- The side selected at label i by the set of positive choices s. -/
def side (W : V → Set ι) (s : Set ι) (i : ι) : Set V := {x | i ∈ W x ↔ i ∈ s}

theorem side_halfspace (h : D.IsWallMap W) (c : D.Connected) (s : Set ι) (i : ι) :
    D.IsHalfspace (side W s i) := by
  by_cases hi : i ∈ s
  · simpa [side, hi] using h.isHalfspace c i
  · have he : side W s i = {x | i ∈ W x}ᶜ := by ext; simp [side, hi]
    rw [he, IsHalfspace, compl_compl]
    exact (h.isHalfspace c i).symm

/-- A nonconstant cut cannot be repeated, even with its sides interchanged. -/
theorem eq_of_side_eq (h : D.IsWallMap W) (c : D.Connected)
    {s : Set ι} {i j : ι} (he : side W s i = side W s j)
    (hx : (side W s i).Nonempty) (hy : (side W s i)ᶜ.Nonempty) : i = j := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  obtain ⟨p⟩ := c x y
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y a p ih =>
    by_cases hz : z ∈ side W s i
    · exact ih hz hy
    obtain ⟨k, hk, _⟩ := h a
    have hl (l : ι) (ha : x ∈ side W s l) (hb : z ∉ side W s l) : l = k := by
      rw [← Set.mem_singleton_iff, ← hk]
      simp only [side, Set.mem_ofPred_eq, Set.mem_symmDiff] at ha hb ⊢
      tauto
    exact (hl i hx hz).trans (hl j (he ▸ hx) (he ▸ hz)).symm

end WallDual
end SimpleGraph
