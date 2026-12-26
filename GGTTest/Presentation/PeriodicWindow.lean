/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Presentation.StablePowers
meta import GGT.Presentation.PeriodicWindow
meta import GGT.Growth.Integers

/-!
# Testing the cyclic offsets

**Source.** Antolín and Ciobanu,
[Notation 4.7, p. 8](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
consider cyclic shifts and local geodesicity. Test the empty period, repeated
rotations, a window longer than the period and a cancellation across the seam.
-/

set_option linter.hashCommand false

#guard Int.unitStep.windowOffsets 0 [] == ∅
#guard Int.unitStep.windowOffsets 0 [((), false), ((), false)] == {0, 1}
#guard Int.unitStep.windowOffsets 7 [((), false)] == {0}
#guard Int.unitStep.windowOffsets 2 [((), true), ((), true), ((), false)] == {0}
#guard Int.unitStep.windowOffsets 2 [((), true), ((), false), ((), true)] == {2}

example {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι]
    (P : Group.Generators G ι) (w : List (ι × Bool)) {δ : ℝ} {r : ℕ}
    (h : let := P.normedGroup; Metric.HasGromovProductBound G δ) (hr : 4 * δ < r)
    (hw : P.windowOffsets (2 * r) w = Finset.range w.length) :
    (w.length : ℝ) / 2 ≤ P.stableWordLength (P.wordProd w) :=
  P.half_length_le_stableWordLength w h hr ((P.windowOffsets_eq_range_iff _ _).mp hw)
