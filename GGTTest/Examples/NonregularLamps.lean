/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.NonregularLamps

/-!
# Testing the bound from a regular geodesic language

**Source.** Hermiller, Holt and Rees,
[§1](https://www.math.unl.edu/~shermiller2/webppr/starfreegeodesic.pdf#page=1),
study regularity of the language of all geodesics. We test the consequence
for stable speed and both fixed generating families.
-/

example {G ι σ : Type*} [Group G] [Fintype σ] (P : Group.Generators G ι)
    (M : DFA (ι × Bool) σ) (hM : M.accepts = P.geodesicLanguage) (w : List (ι × Bool))
    (hw : P.IsGeodesic (List.replicate (Fintype.card σ) w).flatten) :
    P.stableWordLength (P.wordProd w) = w.length :=
  (P.stableWordLength_eq_length_iff w).mpr (P.all_powers_of_dfa M hM hw)

example : ¬ ShiftSwap.lamps.geodesicLanguage.IsRegular := ShiftSwap.not_regular

example : ¬ DelayedCursor.lamps.geodesicLanguage.IsRegular := DelayedCursor.not_regular
