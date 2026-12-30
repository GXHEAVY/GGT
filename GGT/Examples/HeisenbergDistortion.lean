/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.WordDistortion
public import GGT.Growth.UnitStepLength
public import GGT.Examples.HeisenbergCentre

/-!
# Exact distortion of the Heisenberg centre

**Sources.** For the maximum use
[Davis and Olshanskii, Definition 1.2, p. 238](https://ems.press/content/serial-article-files/29732#page=2).
Compare [Blachère, Theorem 2.2](https://www.impan.pl/shop/en/publication/transaction/download/product/87092)
for word distance. We use the central length computation from rectangle areas.
-/

@[expose] public section

open Multiplicative

namespace IntegralHeisenberg

theorem central_wordDistortion (r : ℕ) :
    Int.unitStep.wordDistortion generators central central_injective r =
      r / 4 * ((r + 2) / 4) := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := Int.unitStep.wordDistortion_max generators central central_injective r
    obtain ⟨k, rfl⟩ := ofAdd.surjective x
    rw [← he, Int.unitStep_length]
    rw [← c_zpow] at hx
    exact (central_length_iff k r).mp hx
  · let m := r / 4 * ((r + 2) / 4)
    have hx : generators.wordLength (central (ofAdd (m : ℤ))) ≤ r := by
      rw [← c_zpow, central_length_iff]
      exact le_rfl
    simpa only [Int.unitStep_length, toAdd_ofAdd, Int.natAbs_natCast] using
      Int.unitStep.le_wordDistortion generators central central_injective hx

end IntegralHeisenberg
