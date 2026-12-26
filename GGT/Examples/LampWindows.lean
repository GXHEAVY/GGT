/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampExtension
public import GGT.Growth.LampSpeed
public import GGT.Presentation.StablePowers

/-!
# Reading stable length from windows in an integer wreath product

**Source.** Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate travel and adjustment costs. We compare the stable cost with the number
of shortest windows of one period plus one letter. The cursor must return to
the starting point, and every rotation of the period must be shortest.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)
  {w : List ((Unit ⊕ κ) × Bool)}

local notation "P" => generators Int.unitStep B

/-- Reading a stationary period from a different starting position preserves stationarity. -/
theorem position_rotate_eq_one (hp : ((P).wordProd w).val.right = 1)
    {i : ℕ} (hi : i ≤ w.length) :
    ((P).wordProd (w.rotate i)).val.right = 1 := by
  rw [(P).wordProd_rotate w hi]
  simp [hp]

/-- The full pattern of successful offsets recovers which letters adjust a lamp. -/
theorem mem_geodesicOffsets_iff_isLeft (hw : (P).HasLocalPowers w.length w)
    (hp : ((P).wordProd w).val.right = 1) {i : ℕ} (hi : i < w.length) :
    i ∈ (P).geodesicOffsets (w.length + 1) w ↔ w[i].1.isLeft = true := by
  have hg := ((P).hasLocalPowers_length_iff w).mp hw i hi
  have hs := position_rotate_eq_one B hp hi.le
  have ht := List.head?_rotate hi
  rw [List.getElem?_eq_getElem hi] at ht
  rw [(P).mem_geodesicOffsets_succ_length w hi]
  cases he : w.rotate i with
  | nil => simp [he] at ht
  | cons a u =>
    rw [he] at hg hs ht
    have ha : a = w[i] := Option.some.inj ht
    rw [← ha]
    exact isGeodesic_extend_iff B hg hs

private theorem lampCount_eq_sum (u : List ((Unit ⊕ κ) × Bool)) :
    lampCount u = ∑ i ∈ Finset.range u.length,
      if (u[i]?.map fun a ↦ a.1.isLeft) = some true then 1 else 0 := by
  induction u with
  | nil => simp [lampCount]
  | cons a u ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    obtain ⟨i | i, b⟩ := a <;> simp [lampCount, ih]

/-- Each offset is counted separately, even when different rotations coincide. -/
theorem card_geodesicOffsets_eq_lampCount (hw : (P).HasLocalPowers w.length w)
    (hp : ((P).wordProd w).val.right = 1) :
    ((P).geodesicOffsets (w.length + 1) w).card = lampCount w := by
  rw [lampCount_eq_sum, Group.Generators.geodesicOffsets, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := mem_geodesicOffsets_iff_isLeft B hw hp hi'
  rw [(P).mem_geodesicOffsets, and_iff_right hi'] at h
  simp [List.getElem?_eq_getElem hi', h]

/-- Read the stable length off one extra letter at each cyclic starting position.
No finiteness or geometric hypothesis on the cursor group is needed. -/
theorem stableWordLength_eq_card_geodesicOffsets (hw : (P).HasLocalPowers w.length w)
    (hp : ((P).wordProd w).val.right = 1) :
    (P).stableWordLength ((P).wordProd w) =
      ((P).geodesicOffsets (w.length + 1) w).card := by
  rw [card_geodesicOffsets_eq_lampCount B hw hp]
  apply stableWordLength_eq_lampCount B _ hp
  by_cases h : 0 < w.length
  · simpa using ((P).hasLocalPowers_length_iff w).mp hw 0 h
  · have : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, Group.Generators.IsGeodesic]

/-- For a period that returns the cursor to its starting position, one letter
past a period suffices to force all repetitions to be shortest. -/
theorem stationary_local_iff_all (hp : ((P).wordProd w).val.right = 1) :
    (P).HasLocalPowers (w.length + 1) w ↔ ∀ k, (P).HasLocalPowers k w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h _⟩
  have hw : (P).HasLocalPowers w.length w :=
    fun m i j hij hj hk ↦ h m i j hij hj (hk.trans (Nat.le_succ _))
  rw [← (P).stableWordLength_eq_length_iff_all_windows w,
    stableWordLength_eq_card_geodesicOffsets B hw hp,
    ((P).geodesicOffsets_eq_range_iff _ _).mpr h, Finset.card_range]

end RestrictedWreath
