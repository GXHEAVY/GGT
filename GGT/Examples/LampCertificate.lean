/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampWindows
public import GGT.Growth.LampConjugacy

/-!
# Recognising stationary conjugacy geodesics at a single adjustment

**Source.** Mercier, [Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9),
minimises travel and lamp costs up to conjugacy. We extract a local criterion
for the split generators on integer lamps. At any adjustment it suffices to
read one cyclic shift. One successful extension also identifies such a shift.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)
  {w : List ((Unit ⊕ κ) × Bool)}

local notation "P" => generators Int.unitStep B

/-- A shortest word beginning with an adjustment cannot extinguish that lamp. -/
theorem lit_of_geodesic_head {a : (Unit ⊕ κ) × Bool} (ha : a.1.isLeft = true)
    (hw : (P).IsGeodesic (a :: w)) : ((P).wordProd (a :: w)).val.left 1 ≠ 1 := by
  obtain ⟨i | i, b⟩ := a
  · cases i
    have hs := isGeodesic_head_lamp_sign B b hw
    intro he
    have hz := congrArg Multiplicative.toAdd he
    rw [← List.singleton_append, (P).wordProd_append] at hz
    cases b <;> simp [generators, Int.unitStep] at hs hz <;> omega
  · cases ha

/-- Any chosen adjustment is a sufficient starting point for the conjugacy test. -/
theorem isGeodesic_rotate_iff_conjugacy (hp : ((P).wordProd w).val.right = 1)
    {i : ℕ} (hi : i < w.length) (ha : w[i].1.isLeft = true) :
    (P).IsGeodesic (w.rotate i) ↔ (P).IsConjugacyGeodesic w := by
  refine ⟨fun hg ↦ ?_, fun h ↦ ((P).hasLocalPowers_length_iff w).mp h.hasLocalPowers i hi⟩
  apply ((P).isConjugacyGeodesic_rotate_iff hi.le).mp
  apply isConjugacyGeodesic_of_lit Int.unitStep B hg (position_rotate_eq_one B hp hi.le)
  have ht := List.head?_rotate hi
  rw [List.getElem?_eq_getElem hi] at ht
  cases he : w.rotate i with
  | nil => simp [he] at ht
  | cons a u =>
    rw [he] at hg ht
    have hh : a = w[i] := Option.some.inj ht
    exact lit_of_geodesic_head B (hh.symm ▸ ha) hg

/-- Without any prior geodesicity check, a successful extension certifies minimal
length in the conjugacy class, and all the successes are exactly the adjustments. -/
theorem mem_geodesicOffsets_iff_conjugacy (hp : ((P).wordProd w).val.right = 1)
    {i : ℕ} (hi : i < w.length) :
    i ∈ (P).geodesicOffsets (w.length + 1) w ↔
      (P).IsConjugacyGeodesic w ∧ w[i].1.isLeft = true := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, ha⟩ ↦ (mem_geodesicOffsets_iff_isLeft B
    hc.hasLocalPowers hp hi).mpr ha⟩
  rw [(P).mem_geodesicOffsets_succ_length w hi] at h
  have hg : (P).IsGeodesic (w.rotate i) := by
    simpa using h.take (w.rotate i).length
  have ha : w[i].1.isLeft = true := by
    have ht := List.head?_rotate hi
    rw [List.getElem?_eq_getElem hi] at ht
    have hs := position_rotate_eq_one B hp hi.le
    cases he : w.rotate i with
    | nil => simp [he] at ht
    | cons a u =>
      rw [he] at hg ht hs h
      have hh : a = w[i] := Option.some.inj ht
      rw [← hh] at h ⊢
      exact (isGeodesic_extend_iff B hg hs).mp h
  exact ⟨(isGeodesic_rotate_iff_conjugacy B hp hi ha).mp hg, ha⟩

private theorem unlit_of_no_adjustment
    (ha : ∀ i, ∀ hi : i < w.length, w[i].1.isLeft ≠ true) (q : Q) :
    ((P).wordProd w).val.left q = 1 := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have ht := ha 0 (by simp)
    have h : ∀ i, ∀ hi : i < w.length, w[i].1.isLeft ≠ true :=
      fun i hi ↦ ha (i + 1) (by simpa using hi)
    obtain ⟨i | i, b⟩ := a
    · exact (ht rfl).elim
    · rw [← List.singleton_append, (P).wordProd_append]
      simp only [Subgroup.coe_mul, RegularWreathProduct.mul_left, Pi.mul_apply, ih h, mul_one]
      cases b <;> simp [generators]

/-- For a nonempty stationary word, one successful offset is necessary and
sufficient for minimality among all conjugates. -/
theorem geodesicOffsets_nonempty_iff_conjugacy (hp : ((P).wordProd w).val.right = 1)
    (hne : 0 < w.length) :
    ((P).geodesicOffsets (w.length + 1) w).Nonempty ↔ (P).IsConjugacyGeodesic w := by
  constructor
  · rintro ⟨i, hi⟩
    exact ((mem_geodesicOffsets_iff_conjugacy B hp
      (((P).mem_geodesicOffsets.mp hi).1)).mp hi).1
  · intro h
    obtain ⟨q, hq⟩ := exists_lit_of_stationary Int.unitStep B h.isGeodesic hne hp
    by_contra he
    apply hq
    apply unlit_of_no_adjustment B
    exact fun i hi ha ↦ he ⟨i, (mem_geodesicOffsets_iff_conjugacy B hp hi).mpr ⟨h, ha⟩⟩

/-- A single success certifies the entire count, including repeated offsets. -/
theorem stableWordLength_eq_card_of_success (hp : ((P).wordProd w).val.right = 1)
    (hs : ((P).geodesicOffsets (w.length + 1) w).Nonempty) :
    (P).stableWordLength ((P).wordProd w) =
      ((P).geodesicOffsets (w.length + 1) w).card := by
  obtain ⟨i, hi⟩ := hs
  have ht := ((P).mem_geodesicOffsets.mp hi).1
  have hc := ((mem_geodesicOffsets_iff_conjugacy B hp ht).mp hi).1
  exact stableWordLength_eq_card_geodesicOffsets B hc.hasLocalPowers hp

end RestrictedWreath
