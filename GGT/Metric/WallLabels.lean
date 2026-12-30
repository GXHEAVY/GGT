/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Semicube

/-!
# Reading existing labels from semicubes

**Source.** [Ovchinnikov, Theorem 3.4, pp. 9–10](https://arxiv.org/pdf/0704.0010#page=9)
uses a chosen side of each cut as a coordinate. We compare these sides
with any exact labelling whose row at the base vertex is empty.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o x y : V}

/-- The vertices displaying a given label. -/
def labelSide (W : V → Set ι) (i : ι) : Set V := {x | i ∈ W x}

namespace IsWallMap

variable (h : D.IsWallMap W) (c : D.Connected) (ho : W o = ∅)
include h c ho

/-- An active label comes from the cut of an edge where it disappears. -/
theorem labelSide_mem_iff (i : ι) (x : V) : labelSide W i ∈ D.edgeSides o x ↔ i ∈ W x := by
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ?_⟩
  have no : i ∉ W o := by simp [ho]
  refine ⟨hx, no, ?_⟩
  obtain ⟨p⟩ := c x o
  induction p with
  | nil => exact (no hx).elim
  | @cons a b z e p ih =>
    by_cases hb : i ∈ W b
    · exact ih ho hb no
    obtain ⟨j, hj, _⟩ := h e
    have he : i = j := by
      rw [← mem_singleton_iff, ← hj, mem_symmDiff]
      exact Or.inl ⟨hx, hb⟩
    subst j
    refine ⟨a, b, e, ?_⟩
    ext t
    rw [h.mem_semicube_iff c e hj]
    simp [labelSide, hx]

/-- The recovered row is the image of the original row, even for infinite label types. -/
theorem edgeSides_eq_image (x : V) : D.edgeSides o x = labelSide W '' W x := by
  ext s
  constructor
  · rintro ⟨hx, hn, u, v, e, rfl⟩
    obtain ⟨i, hi, _⟩ := h e
    rw [h.mem_semicube_iff c e hi] at hx hn
    have hu : i ∈ W u := by
      rw [ho] at hn
      simpa using hn
    refine ⟨i, hx.mpr hu, ?_⟩
    ext t
    rw [h.mem_semicube_iff c e hi]
    simp [labelSide, hu]
  · rintro ⟨i, hi, rfl⟩
    exact (h.labelSide_mem_iff c ho i x).mpr hi

/-- Testing whether a pair has an intersection row is independent of the label names. -/
theorem edgeSides_inter_iff (x y m : V) :
    D.edgeSides o m = D.edgeSides o x ∩ D.edgeSides o y ↔ W m = W x ∩ W y := by
  constructor
  · intro he
    ext i
    rw [← h.labelSide_mem_iff c ho, he, mem_inter_iff, mem_inter_iff,
      h.labelSide_mem_iff c ho, h.labelSide_mem_iff c ho]
  · intro he
    ext s
    constructor
    · intro hs
      rw [h.edgeSides_eq_image c ho m] at hs
      obtain ⟨i, hi, rfl⟩ := hs
      rwa [mem_inter_iff, h.labelSide_mem_iff c ho, h.labelSide_mem_iff c ho,
        ← mem_inter_iff, ← he]
    · rintro ⟨hx, hy⟩
      rw [h.edgeSides_eq_image c ho x] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [h.labelSide_mem_iff c ho] at hy ⊢
      exact he.symm ▸ And.intro hi hy

end IsWallMap
end SimpleGraph
