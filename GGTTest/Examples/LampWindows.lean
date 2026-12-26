/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.LampCertificate
import GGT.Growth.UnitStepLength
import GGT.Examples.TwoLamps

/-!
# One extension, all rotations and a failed test

**Source.** Mercier, [Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9),
minimises the travel cost among conjugates. Here a single trip to a lamp
is shortest for its endpoint configuration but longer than a conjugate.
-/

open Multiplicative RestrictedWreath

example {A Q ι κ : Type*} [CommGroup A] [Group Q]
    (S : Group.Generators A ι) (B : Group.Generators Q κ)
    (u : List ((ι ⊕ κ) × Bool)) (i : κ) (b : Bool) :
    let P := generators S B
    let w := (Sum.inr i, b) :: u
    (P.wordProd w).val.right = 1 → P.HasLocalPowers w.length w →
      P.IsConjugacyGeodesic w ∧ P.wordLength (P.wordProd (w ++ [(.inr i, b)])) = u.length := by
  intro P w hp hw
  have hc := (stationary_cyclic_iff_conjugacy S B hp).mp hw
  exact ⟨hc, length_extend_move B S hc.isGeodesic hp⟩

example {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)
    (w : List ((Unit ⊕ κ) × Bool)) (i : ℕ) (hi : i < w.length) :
    let P := generators Int.unitStep B
    (P.wordProd w).val.right = 1 → i ∈ P.geodesicOffsets (w.length + 1) w →
      w[i].1.isLeft = true ∧ P.IsConjugacyGeodesic w ∧
        P.stableWordLength (P.wordProd w) = (P.geodesicOffsets (w.length + 1) w).card := by
  intro P hp h
  obtain ⟨hc, ha⟩ := (mem_geodesicOffsets_iff_conjugacy B hp hi).mp h
  exact ⟨ha, hc, stableWordLength_eq_card_of_success B hp ⟨i, h⟩⟩

example :
    let P := generators Int.unitStep Int.unitStep
    let w := TwoLamps.line 0
    P.geodesicOffsets (w.length + 1) w = Finset.range 2 := by
  intro P w
  have h : ∀ k, P.HasLocalPowers k w := by
    rw [← P.stableWordLength_eq_length_iff_all_windows]
    simp [w, P, TwoLamps.line]
  exact (P.geodesicOffsets_eq_range_iff _ _).mpr (h _)

example :
    let P := generators Int.unitStep Int.unitStep
    let w := [(Sum.inr (), true), (Sum.inl (), true), (Sum.inr (), false)]
    P.IsGeodesic w ∧ ¬(P.geodesicOffsets 4 w).Nonempty ∧
      P.stableWordLength (P.wordProd w) = 1 := by
  intro P w
  let q := ofAdd (1 : ℤ)
  have he : P.wordProd w = lamp _ _ q q := by
    change P.wordProd ([(.inr (), true)] ++ [(.inl (), true)] ++ [(.inr (), false)]) = _
    rw [P.wordProd_append, P.wordProd_append]
    simp [P, generators, Int.unitStep, q, move_lamp]
  have hp : (P.wordProd w).val.right = 1 := by rw [he, lamp_right]
  have hm : lampMass (P.wordProd w) = 1 := by
    rw [he, lampMass, finsum_eq_single _ q (by intro i hi; simp [hi])]
    simp [q]
  refine ⟨?_, ?_, ?_⟩
  · have hl : (P.wordProd w).val.left q ≠ 1 := by simp [he, q]
    have h := lampMass_add_roundTrip_le_wordLength Int.unitStep _ hp hl
    rw [hm, Int.unitStep_length] at h
    exact le_antisymm (P.wordLength_wordProd_le _) h
  · intro h
    have hc := (geodesicOffsets_nonempty_iff_conjugacy Int.unitStep hp
      (by decide : 0 < w.length)).mp h
    have hu := hc (move _ _ q⁻¹)
    rw [he, move_lamp, inv_mul_cancel] at hu
    have hl := hu.trans (length_lamp Int.unitStep Int.unitStep _)
    rw [Int.unitStep_length] at hl
    exact absurd hl (by decide)
  · rw [stableWordLength_eq_lampMass Int.unitStep _ hp, hm, Nat.cast_one]
