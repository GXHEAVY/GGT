/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.BaumslagSolitar
public import GGT.Growth.PowerConjugation

/-!
# Exponential growth and distortion in BS(1,q)

**Source.** Cyr, Franks, Kra and Petite,
[Examples 3.7](https://sites.math.northwestern.edu/~kra/papers/distortion.pdf#page=6).
Counting the short powers also gives an exponential lower bound on ball sizes.
-/

public section

namespace BaumslagSolitar

open HNNExtension

variable (q : ℕ) [NeZero q] (hq : 1 < q)

theorem conjugates : t * a 1 q * t⁻¹ = a 1 q ^ q := by
  simpa only [zpow_one, zpow_natCast] using relation 1 (q : ℤ)

include hq

/-- With the standard pair, at most q + 1 letters suffice per base-q digit. -/
theorem pow_le_wordGrowth (r : ℕ) :
    q ^ r ≤ (generators 1 q).wordGrowth ((q + 1) * r) := by
  let P := generators 1 q
  have ha : P.wordLength (a 1 q) ≤ 1 := by
    simpa [P, generators] using P.wordLength_wordProd_le [(false, true)]
  have ht : P.wordLength t ≤ 1 := by
    simpa [P, generators] using P.wordLength_wordProd_le [(true, true)]
  apply (P.pow_le_wordGrowth_of_conjugation (conjugates q) hq (a_infinite 1 q) r).trans
  apply P.wordGrowth_mono
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul_left (q - 1) ha
  rw [Nat.mul_one] at this
  omega

variable {ι κ : Type*} (P : Group.Generators (BS 1 q) ι)

theorem not_subexponential [Finite ι] : ¬ HasSubexponentialGrowth P.wordGrowth :=
  P.not_subexponential_of_conjugation (conjugates q) hq (a_infinite 1 q)

/-- The map is injective by Mathlib's base embedding theorem. -/
theorem distorted [Finite κ] (Q : Group.Generators Z κ) :
    ¬ Q.IsQuasiIsometricEmbedding P (of : Z →* BS 1 q) := by
  have he : (of : Z →* BS 1 q) = zpowersHom (BS 1 q) (a 1 q) := by
    apply MonoidHom.ext_mint
    exact (zpow_one (a 1 q)).symm
  rw [he]
  exact P.not_quasiIsometricEmbedding_of_conjugation (conjugates q) hq Q

end BaumslagSolitar
