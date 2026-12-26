/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.UndecidablePowers

/-!
# Two decision problems on the same four generators

**Source.** [Elder and Rechnitzer, §2](https://arxiv.org/pdf/0907.3258#page=2)
distinguish geodesic decisions on individual words. Compare recognising one
shortest input with recognising all shortest powers.
-/

open DelayedCursor

example : (∃ T : LampWord → Bool, Computable T ∧ ∀ w, T w = true ↔ lamps.IsGeodesic w) ∧
    ¬∃ T : LampWord → Bool, Computable T ∧
      ∀ w, T w = true ↔ ∀ m, lamps.IsGeodesic (List.replicate m w).flatten := by
  let A := (Finset.univ : Finset ((Unit ⊕ Fin 3) × Bool)).toList
  exact ⟨⟨Group.Generators.shortestTest A wordTest,
    Group.Generators.computable_shortestTest A wordTest computable_wordTest,
    lamps.shortestTest_iff A (by simp [A]) wordTest wordTest_iff⟩, no_decider⟩

example : ¬∃ T : LampWord → Bool, Computable T ∧ ∀ w, lamps.IsGeodesic w →
    (T w = true ↔ 1 < lamps.stableWordLength (lamps.wordProd w)) :=
  no_speed_threshold

example : ¬∃ f : LampWord → ℕ, Computable f ∧ ∀ w, lamps.IsGeodesic w →
    (f w : ℝ) ≤ 2 * lamps.stableWordLength (lamps.wordProd w) + 3 ∧
    lamps.stableWordLength (lamps.wordProd w) ≤ (2 : ℝ) * f w + 3 := by
  simpa using no_coarse_estimate 2 3
