/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.LampLine

/-!
# Lamp sums, cancellations and moving cyclic geodesics

**Source.** Mercier, [Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
uses one product per cursor coset. Here positive and negative lamps can cancel
within each class, even when the cursor moves to the left.
-/

-- The only declarations here are local notation and examples.
set_option linter.privateModule false

open Multiplicative RestrictedWreath

local notation "D" => Multiplicative ℤ
local notation "P" => RestrictedWreath.generators Int.unitStep Int.unitStep
local notation "L" => lamp D D
local notation "T" => move D D

example :
    (P).stableWordLength
      (L (ofAdd (-1)) (ofAdd 2) * (L (ofAdd 1) (ofAdd (-1)) *
        (L (ofAdd 2) (ofAdd (-3)) * T (ofAdd (-2))))) = 6 := by
  rw [stableWordLength_eq_residueSum _ (d := -2) (by simp) (by decide)]
  have he : Finset.Ico (0 : ℤ) 2 = {0, 1} := by decide
  simp only [residueSum_lamp_mul]
  norm_num [he, residueSum]

example :
    (P).stableWordLength (L (ofAdd 7) (ofAdd 3) * (L 1 (ofAdd (-3)) * T (ofAdd 1))) = 1 := by
  rw [stableWordLength_eq_residueSum _ (d := 1) (by simp) (by decide)]
  simp only [residueSum_lamp_mul]
  norm_num [show Finset.Ico (0 : ℤ) 1 = {0} by decide, residueSum]

example : ∀ k, (P).HasLocalPowers k [(.inl (), true), (.inr (), false)] := by
  rw [← (P).stableWordLength_eq_length_iff_all_windows]
  have he : (P).wordProd [(.inl (), true), (.inr (), false)] =
      L 1 (ofAdd 1) * T (ofAdd (-1)) := by
    simp [Group.Generators.wordProd_cons, RestrictedWreath.generators, Int.unitStep, ofAdd_neg]
  rw [he, stableWordLength_eq_residueSum _ (d := -1) (by simp) (by decide)]
  simp only [residueSum_lamp_mul]
  norm_num [show Finset.Ico (0 : ℤ) 1 = {0} by decide, residueSum]

example : ∀ k, (P).HasLocalPowers k [(.inr (), true)] := by
  rw [← (P).stableWordLength_eq_length_iff_all_windows]
  have he : (P).wordProd [(.inr (), true)] = T (ofAdd 1) := by
    simp [RestrictedWreath.generators, Int.unitStep]
  rw [he, stableWordLength_eq_residueSum _ (d := 1) (by simp) (by decide)]
  norm_num [residueSum]

example (w : List ((Unit ⊕ Unit) × Bool)) (h : (P).IsConjugacyGeodesic w) :
    (P).stableWordLength ((P).wordProd w) = ((P).geodesicOffsets (w.length + 1) w).card :=
  line_stableWordLength_eq_card ((line_cyclic_iff_conjugacy w).mpr h)

example : ∀ k, (P).HasLocalPowers k [] := by
  rw [← line_local_iff_all]
  simp [Group.Generators.hasLocalPowers_iff_windows]
