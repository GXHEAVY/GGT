/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.TwoLamps
meta import GGT.Examples.TwoLamps

/-!
# Two lamps on the line and diameter equality

**Source.** Mercier,
[Proposition 2.5](https://arxiv.org/pdf/1610.07868#page=6),
gives the distance formula. The examples test coincidence and distinct sites.
-/

open RestrictedWreath RestrictedWreath.TwoLamps

set_option linter.hashCommand false

#guard line 2 == [(.inl (), true), (.inr (), true), (.inr (), true),
  (.inl (), true), (.inr (), false), (.inr (), false)]

example : ∀ k, (generators Int.unitStep Int.unitStep).HasLocalPowers k (line 0) := by
  rw [← (generators Int.unitStep Int.unitStep).stableWordLength_eq_length_iff_all_windows]
  simp [line]

example : (generators Int.unitStep Int.unitStep).HasLocalPowers 6 (line 2) ∧
    ¬ (generators Int.unitStep Int.unitStep).HasLocalPowers 7 (line 2) := by
  rw [line_windows (by decide), line_windows (by decide)]
  decide

example : (generators Int.unitStep Int.unitStep).wordLength
    ((generators Int.unitStep Int.unitStep).wordProd (line 2) ^ 3) = 10 :=
  wordLength_pow_period Int.unitStep (isGeodesic_steps 2) 2

example : ((generators Int.unitStep Int.unitStep).geodesicOffsets 7 (line 2)).card = 2 :=
  card_geodesicOffsets_period Int.unitStep (isGeodesic_steps 2)

example : (generators Int.unitStep Int.unitStep).stableWordLength
    ((generators Int.unitStep Int.unitStep).wordProd (line 2)) / (line 2).length = 1 / 3 := by
  rw [line_ratio]
  norm_num

example {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)
    (u : List (κ × Bool)) (hu : B.IsGeodesic u) (h : 0 < u.length) :
    ∀ q ∈ lampSites ((generators Int.unitStep B).wordProd (period u)),
      (((generators Int.unitStep B).wordProd (period u)).val.left q).toAdd.natAbs = 1 := by
  classical
  have hne : B.wordProd u ≠ 1 := by
    intro he
    have hx := hu.eq
    rw [he, B.wordLength_one] at hx
    omega
  have hc : 2 ≤ (lampSites ((generators Int.unitStep B).wordProd (period u))).card := by
    simp [lampSites_period, hne.symm]
  exact ((length_eq_stableWordLength_mul_iff B (hasLocalPowers_period B hu)
    (position_period B u) hc h (diameter_period B hu)).mp (diameter_equality B u)).1
