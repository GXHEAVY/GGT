/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting with bounded fibres

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 5.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139).
The multiplicity bound only concerns preimages inside the finite set being counted.
-/

public section

/-- A map with at most `M` preimages per value on `s` loses at most this factor
when counting in a finite target set `t`. -/
theorem Set.MapsTo.ncard_le_mul_of_fibres {X Y : Type*} {s : Set X} {t : Set Y}
    {f : X → Y} (h : Set.MapsTo f s t) (hs : s.Finite) (ht : t.Finite) {M : ℕ}
    (hf : ∀ y ∈ t, {x ∈ s | f x = y}.ncard ≤ M) : s.ncard ≤ M * t.ncard := by
  classical
  rw [ncard_eq_toFinset_card _ hs, ncard_eq_toFinset_card _ ht, Nat.mul_comm]
  have hm : Set.MapsTo f (↑hs.toFinset) (↑ht.toFinset) := by simpa using h
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine (Finset.sum_le_card_nsmul _ _ M ?_).trans_eq (by simp)
  intro y hy
  rw [← Set.ncard_coe_finset]
  simpa using hf y (ht.mem_toFinset.mp hy)

/-- If each value has exactly `M` preimages the comparison is an equality. -/
theorem Set.MapsTo.ncard_eq_mul_of_fibres {X Y : Type*} {s : Set X} {t : Set Y}
    {f : X → Y} (h : Set.MapsTo f s t) (hs : s.Finite) (ht : t.Finite) {M : ℕ}
    (hf : ∀ y ∈ t, {x ∈ s | f x = y}.ncard = M) : s.ncard = M * t.ncard := by
  classical
  rw [ncard_eq_toFinset_card _ hs, ncard_eq_toFinset_card _ ht, Nat.mul_comm]
  have hm : Set.MapsTo f (↑hs.toFinset) (↑ht.toFinset) := by simpa using h
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _y ∈ ht.toFinset, M := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [← Set.ncard_coe_finset]
      simpa using hf y (ht.mem_toFinset.mp hy)
    _ = _ := by simp
