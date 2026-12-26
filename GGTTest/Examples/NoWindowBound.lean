/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.NoWindowBound
meta import GGT.Examples.NoWindowBound

/-!
# A word problem algorithm without a computable periodic window bound

**Source.** [Brieussel and Zheng, §2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
use two switches at varying separations. At separation zero the two reflections
below give a rotation of order fourteen. At positive separation they commute.
-/

open DelayedCursor

set_option linter.hashCommand false

#guard wordTest []
#guard !wordTest [(.inl (), true)]
#guard wordTest [(.inl (), true), (.inl (), false)]
#guard !wordTest [(.inl (), true), (.inr 0, true), (.inl (), false), (.inr 0, false)]
#guard wordTest [(.inr 0, false), (.inr 1, true), (.inr 1, true), (.inr 0, true)]
#guard !test SparseOrders.approx (List.replicate 2 [(2, true), (1, true)]).flatten
#guard !test SparseOrders.approx (List.replicate 7 [(2, true), (1, true)]).flatten
#guard test SparseOrders.approx (List.replicate 14 [(2, true), (1, true)]).flatten

example (w : LampWord) : wordTest w = true ↔ lamps.wordProd w = 1 :=
  wordTest_iff w

/-- Arbitrarily long periods pass a quadratic test and still shorten later. -/
example (r : ℕ) :
    ∃ w : LampWord, r < w.length ∧ lamps.stableWordLength (lamps.wordProd w) = 1 ∧
      lamps.HasLocalPowers (w.length * w.length) w ∧
      ¬ ∀ m, lamps.IsGeodesic (List.replicate m w).flatten :=
  no_window_bound id Computable.id r
