/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.ShiftSwapLamps
meta import GGT.Examples.ShiftSwapTrace
meta import GGT.Examples.ShiftSwapLength
meta import GGT.Examples.ShiftSwapLamps

/-!
# Delayed shortcuts at orbit lengths two and four

**Source.** Button,
[proof of Theorem 2.9](https://arxiv.org/pdf/2603.06139#page=11),
gives the shift and swap. Test the short orbit and a composite orbit length.
-/

open ShiftSwap

set_option linter.hashCommand false

#guard cycleWord 0 == [(true, true)]
#guard cuts (cycleWord 2) == [0, 1, 2]
#guard displacement (cycleWord 2) == 0
#guard (lampPeriod 2).length == 8

example : lamps.HasLocalPowers 4 (lampPeriod 0) ∧
    ¬ lamps.HasLocalPowers 5 (lampPeriod 0) := by
  rw [lampPeriod_hasLocalPowers_iff, lampPeriod_hasLocalPowers_iff, length_lampPeriod]
  decide

example : lamps.HasLocalPowers 32 (lampPeriod 2) ∧
    ¬ lamps.HasLocalPowers 33 (lampPeriod 2) := by
  rw [lampPeriod_quadratic, lampPeriod_quadratic, length_lampPeriod]
  decide

example : 7 ≤ generators.wordLength (generators.wordProd (cycleWord 2) ^ 2) :=
  length_cycle_pow_ge 2 (by decide) (by decide)

example : lamps.stableWordLength (lamps.wordProd (lampPeriod 2)) = 1 :=
  stableWordLength_lampPeriod 2

example (y : RestrictedWreath (Multiplicative ℤ) ShiftSwap.group) :
    y ^ 2 ≠ lamps.wordProd (lampPeriod 2) :=
  pow_ne_lampPeriod 2 (by decide) y

example (c : ℕ) : ∃ n : ℕ,
    lamps.HasLocalPowers (c * (lampPeriod n).length) (lampPeriod n) ∧
      lamps.stableWordLength (lamps.wordProd (lampPeriod n)) / (lampPeriod n).length < 1 / 100 :=
  exists_small_ratio c (by norm_num)
