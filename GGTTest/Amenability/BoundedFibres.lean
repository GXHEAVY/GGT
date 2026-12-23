/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.BoundedFibres
import GGT.Examples.BaumslagSolitarAmenability

/-!
# Bounded three-to-one maps on Baumslag–Solitar groups

**Source.** F. M. Schneider, [proof of Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5).
Apply the criterion with three preimages, the multiplicity used for valence four.
-/

open BaumslagSolitar

example {ι : Type*} [Finite ι] (P : Group.Generators (BS 2 3) ι) :
    ∃ (r : ℕ) (f : BS 2 3 → BS 2 3), ∀ x, f x ≠ x ∧
      P.wordLength (x⁻¹ * f x) ≤ r ∧ Nat.card {y // f y = x} = 3 := by
  rw [← P.not_amenable_iff_card_fibre (by decide : 2 ≤ 3), amenable_iff]
  decide

example {ι : Type*} [Finite ι] (P : Group.Generators (BS 1 2) ι) :
    ¬ ∃ (r : ℕ) (f : BS 1 2 → BS 1 2), ∀ x, f x ≠ x ∧
      P.wordLength (x⁻¹ * f x) ≤ r ∧ Nat.card {y // f y = x} = 3 := by
  rw [← P.not_amenable_iff_card_fibre (by decide : 2 ≤ 3), amenable_iff]
  decide
