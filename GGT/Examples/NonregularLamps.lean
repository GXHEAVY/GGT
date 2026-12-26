/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.NoWindowBound
public import GGT.Examples.ShiftSwapLamps
public import GGT.Presentation.RegularPowers

/-!
# Nonregular geodesic languages for two lamp groups

**Source.** Hermiller, Holt and Rees,
[§1](https://www.math.unl.edu/~shermiller2/webppr/starfreegeodesic.pdf#page=1),
ask about the language of all geodesics. The two obstructions here use a
shortest word whose repeated copies acquire shortcuts only after many periods.
-/

@[expose] public section

theorem ShiftSwap.not_regular : ¬ lamps.geodesicLanguage.IsRegular := by
  intro h
  obtain ⟨n, hn⟩ := lamps.exists_period_bound_of_regular h
  have hu := hn (lampPeriod n) ((lampPeriod_hasLocalPowers_iff _ _).mpr
    (Nat.mul_le_mul_right _ (by omega)))
  have he := (lamps.stableWordLength_eq_length_iff _).mpr hu
  rw [stableWordLength_lampPeriod, length_lampPeriod] at he
  norm_cast at he
  omega

theorem DelayedCursor.not_regular : ¬ lamps.geodesicLanguage.IsRegular := by
  intro h
  obtain ⟨n, hn⟩ := lamps.exists_period_bound_of_regular h
  obtain ⟨w, _, _, hp, hbad⟩ := no_window_bound (fun _ ↦ n) (Computable.const n) 0
  exact hbad (hn w hp)
