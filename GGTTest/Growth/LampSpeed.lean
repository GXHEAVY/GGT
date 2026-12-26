/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Growth.LampPowers

/-!
# Reading off lamp speed

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate adjustment and travel costs. Here one lamp at any site gives the same speed.
-/

open Multiplicative Group RestrictedWreath

variable {Q κ : Type*} [Group Q] (B : Generators Q κ)

example {w : List ((Unit ⊕ κ) × Bool)} (n : ℕ) :
    let P := RestrictedWreath.generators Int.unitStep B
    P.IsGeodesic w → (P.wordProd w).val.right = 1 →
    P.stableWordLength (P.wordProd w) = lampCount w ∧
    P.wordLength (P.wordProd w ^ (n + 1)) = w.length + n * lampCount w := by
  intro P hw hx
  refine ⟨stableWordLength_eq_lampCount B hw hx, ?_⟩
  rw [wordLength_pow_succ B _ hx, hw.eq, lampMass_wordProd B hw]

example (q : Q) (n : ℕ) :
    let P := RestrictedWreath.generators Int.unitStep B
    let x := lamp (Multiplicative ℤ) Q q (ofAdd (-3 : ℤ))
    P.stableWordLength x = 3 ∧
      (P.wordLength (x ^ (n + 2)) : ℝ) - P.wordLength (x ^ (n + 1)) = 3 := by
  dsimp only
  rw [← stableWordLength_eq_difference B _ (lamp_right _ _),
    stableWordLength_eq_lampMass B _ (lamp_right _ _)]
  unfold lampMass
  rw [finsum_eq_single _ q (by intro j hj; simp [hj])]
  norm_num
