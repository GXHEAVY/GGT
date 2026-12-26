/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.ShiftSwap
public import Mathlib.Geometry.Group.WordMetric

/-!
# Recording the adjacent swaps in a word

**Source.** J. O. Button,
[proof of Theorem 2.9](https://arxiv.org/pdf/2603.06139#page=11),
describes the shift and swap generating set. With the shift oriented towards
positive integers we record where each adjacent swap acts after moving all
translations to the right of the product.
-/

@[expose] public section

namespace ShiftSwap

/-- The net translation of a signed word. -/
def displacement : List (Bool × Bool) → ℤ
  | [] => 0
  | (false, true) :: w => displacement w + 1
  | (false, false) :: w => displacement w - 1
  | (true, _) :: w => displacement w

/-- The successive left endpoints of the adjacent swaps. -/
def cuts : List (Bool × Bool) → List ℤ
  | [] => []
  | (false, true) :: w => (cuts w).map (· + 1)
  | (false, false) :: w => (cuts w).map (· - 1)
  | (true, _) :: w => 0 :: cuts w

variable (w : List (Bool × Bool))

theorem displacement_le :
    (cuts w).length + (displacement w).natAbs ≤ w.length := by
  induction w with
  | nil => simp [displacement, cuts]
  | cons a w ih =>
    obtain ⟨b, c⟩ := a
    cases b <;> cases c <;> simp [cuts, displacement] <;> omega

/-- A swap at `j` entails travel to `j` and from `j` to the final cursor position. -/
theorem length_via_cut {j : ℤ} (hj : j ∈ cuts w) :
    (cuts w).length + j.natAbs + (displacement w - j).natAbs ≤ w.length := by
  induction w generalizing j with
  | nil => simp [cuts] at hj
  | cons a w ih =>
    obtain ⟨b, c⟩ := a
    cases b
    · cases c <;> simp only [cuts, displacement, List.length_map, List.length_cons,
        List.mem_map] at hj ⊢ <;>
        obtain ⟨k, hk, rfl⟩ := hj <;> have := ih hk <;> omega
    · simp only [cuts, displacement, List.mem_cons, List.length_cons] at hj ⊢
      rcases hj with rfl | h
      · have := displacement_le w
        omega
      · have := ih h
        omega

private theorem head_shift (i : ℤ) :
    (generators.wordProd ((false, true) :: w)).val i =
      (generators.wordProd w).val i + 1 := by
  rw [Group.Generators.wordProd_cons]
  rfl

private theorem head_reverse (i : ℤ) :
    (generators.wordProd ((false, false) :: w)).val i =
      (generators.wordProd w).val i - 1 := by
  rw [Group.Generators.wordProd_cons]
  rfl

private theorem head_swap (i : ℤ) (b : Bool) :
    (generators.wordProd ((true, b) :: w)).val i =
      Equiv.swap 0 1 ((generators.wordProd w).val i) := by
  cases b <;> simp [Group.Generators.wordProd_cons, generators, letter]

/-- Missing the cut between `j` and `j+1` preserves that cut after the final translation. -/
theorem preserves_cut {j : ℤ} (hj : j ∉ cuts w) (i : ℤ) :
    (generators.wordProd w).val i ≤ j ↔ i + displacement w ≤ j := by
  induction w generalizing j with
  | nil => simp [displacement]
  | cons a w ih =>
    obtain ⟨b, c⟩ := a
    cases b
    · cases c
      · have h : j + 1 ∉ cuts w :=
          fun he ↦ hj (List.mem_map.mpr ⟨j + 1, he, by omega⟩)
        have := ih h
        rw [head_reverse, displacement]
        omega
      · have h : j - 1 ∉ cuts w :=
          fun he ↦ hj (List.mem_map.mpr ⟨j - 1, he, by omega⟩)
        have := ih h
        rw [head_shift, displacement]
        omega
    · have h : j ≠ 0 := fun he ↦ hj (List.mem_cons.mpr (Or.inl he))
      have := ih (fun he ↦ hj (List.mem_cons.mpr (Or.inr he)))
      rw [head_swap, displacement, Equiv.swap_apply_def]
      split_ifs <;> omega

/-- Fixing even one sufficiently far point forces zero displacement. -/
theorem displacement_eq_zero {i : ℤ} (hi : (w.length : ℤ) + 1 < i)
    (h : (generators.wordProd w).val i = i) : displacement w = 0 := by
  have h₁ : i ∉ cuts w := by
    intro hj
    have := length_via_cut w hj
    omega
  have h₂ : i - 1 ∉ cuts w := by
    intro hj
    have := length_via_cut w hj
    omega
  have ha := preserves_cut w h₁ i
  have hb := preserves_cut w h₂ i
  omega

end ShiftSwap
