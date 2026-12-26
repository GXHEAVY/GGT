/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.PeriodicWindow
public import Mathlib.Data.List.Rotate

/-!
# One period and one further letter

**Source.** Antolín and Ciobanu,
[Notation 4.7, p. 8](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
use cyclic permutations to study powers. We identify the window of one period
with a rotation and describe the effect of extending it by one letter.
-/

@[expose] public section

namespace List

variable {α : Type*} (w : List α) {i : ℕ}

private theorem window_two_copies (hi : i < w.length) {k : ℕ} (hk : k ≤ w.length + 1) :
    w.periodicWindow k i = ((w.drop i) ++ w).take k := by
  have h : (replicate 2 w).flatten = w ++ w := by
    simp [replicate_succ]
  rw [periodicWindow, take_drop, w.take_repeatedWord_eq (n := 2)
    (w.periodicWindow_bound k hi) (by omega), h, ← take_drop, drop_append_of_le_length hi.le]

theorem periodicWindow_length (hi : i < w.length) :
    w.periodicWindow w.length i = w.rotate i := by
  rw [w.window_two_copies hi (by omega), rotate_eq_drop_append_take hi.le, take_append,
    take_of_length_le (by rw [length_drop]; omega), length_drop,
    Nat.sub_sub_self hi.le]

theorem periodicWindow_succ_length (hi : i < w.length) :
    w.periodicWindow (w.length + 1) i = w.rotate i ++ [w[i]] := by
  rw [w.window_two_copies hi le_rfl, rotate_eq_drop_append_take hi.le, take_append,
    take_of_length_le (by rw [length_drop]; omega), length_drop,
    show w.length + 1 - (w.length - i) = i + 1 by omega, take_succ_eq_append_getElem hi,
    append_assoc]

end List

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) (w : List (ι × Bool))

/-- The full-period test is equivalent to geodesicity of every cyclic rotation. -/
theorem hasLocalPowers_length_iff :
    P.HasLocalPowers w.length w ↔ ∀ i < w.length, P.IsGeodesic (w.rotate i) := by
  rw [hasLocalPowers_iff_windows]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [w.periodicWindow_length hi, IsGeodesic, List.length_rotate]

/-- Cutting off a prefix and moving it to the back conjugates the product. -/
theorem wordProd_rotate {i : ℕ} (hi : i ≤ w.length) :
    P.wordProd (w.rotate i) =
      (P.wordProd (w.take i))⁻¹ * P.wordProd w * P.wordProd (w.take i) := by
  rw [List.rotate_eq_drop_append_take hi, wordProd_append]
  have h : P.wordProd w = P.wordProd (w.take i) * P.wordProd (w.drop i) := by
    rw [← wordProd_append, List.take_append_drop]
  rw [h, inv_mul_cancel_left]

theorem mem_geodesicOffsets_succ_length {i : ℕ} (hi : i < w.length) :
    i ∈ P.geodesicOffsets (w.length + 1) w ↔ P.IsGeodesic (w.rotate i ++ [w[i]]) := by
  rw [mem_geodesicOffsets, and_iff_right hi, w.periodicWindow_succ_length hi, IsGeodesic,
    List.length_append, List.length_rotate, List.length_singleton]

end Group.Generators
