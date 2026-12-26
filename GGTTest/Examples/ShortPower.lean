/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.ShortPower
meta import GGT.Examples.ShortPower

/-!
# Testing a periodic shortcut

**Source.** Aubrun and Bitar, [Proposition 37, pp. 23–24][prop].
Our example compares two paths to 20 and checks the first failed repetition.

[prop]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23
-/

set_option linter.hashCommand false
set_option linter.privateModule false

open ShortPower

#guard (steps.wordProd (List.replicate 5 four).flatten).toAdd == 20
#guard (steps.wordProd (List.replicate 4 (2, true))).toAdd == 20

example (n : ℕ) (hn : 0 < n) (hne : n ≠ 2) :
    steps.wordLength (g ^ 2) < steps.wordLength (g ^ n) := by
  rw [(length_eq_one_iff (by decide : 0 < 2)).mpr rfl]
  have := power_length_pos hn
  have := mt (length_eq_one_iff hn).mp hne
  omega

example : steps.IsGeodesic (List.replicate 4 four).flatten :=
  first_four_copies le_rfl

example : ¬ steps.IsGeodesic (List.replicate 5 four).flatten :=
  five_copies_fail four_geodesic.1

example : ∀ k, steps.HasLocalPowers k [(2, true)] := five_periodic
