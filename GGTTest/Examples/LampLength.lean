/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampLength
meta import GGT.Examples.LampLength

/-!
# Computing switch and travel costs

**Source.** Cleary and Taback,
[Proposition 3.2](https://arxiv.org/pdf/math/0309344#page=5).
-/

open Lamplighter

set_option linter.hashCommand false

#guard cost ∅ 0 == 0
#guard cost ∅ (-7) == 7
#guard cost {0} 0 == 1
#guard cost {-2, 3} 0 == 12
#guard cost {-2, 3} 1 == 11
#guard cost {-2, 3} (-6) == 14
#guard cost {1, 2, 3} 4 == 7

example (x : L) (hs : lit x = {-2, 3}) (hp : cursor x = 1) :
    generators.wordLength x = 11 := by
  rw [wordLength_eq, hs, hp]
  decide

example (x : L) (h : cursor x ∈ lit x) : lit (toggle x) = (lit x).erase (cursor x) :=
  toggle_lit x h
