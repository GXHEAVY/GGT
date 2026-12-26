/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.BaumslagSolitarGrowth
import GGT.Growth.StableWordLength

/-!
# Infinite order at zero speed

**Source.** Cyr, Franks, Kra and Petite,
[Examples 3.7](https://sites.math.northwestern.edu/~kra/papers/distortion.pdf#page=6)
discuss distortion in Baumslag–Solitar groups. The defining relation alone
forces zero stable length for every generating family.
-/

open BaumslagSolitar

example (q : ℕ) [NeZero q] (hq : 1 < q) {ι : Type*} (P : Group.Generators (BS 1 q) ι) :
    ¬IsOfFinOrder (a 1 q) ∧ P.stableWordLength (a 1 q) = 0 :=
  ⟨a_infinite 1 q, P.stableWordLength_eq_zero_of_conjugation (conjugates q) hq⟩
