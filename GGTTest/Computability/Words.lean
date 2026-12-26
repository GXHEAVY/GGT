/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Computability.Words
meta import GGT.Computability.Words

/-!
# Testing the computable word operations

**Source.** Mathlib's [`FreeGroup.invRev`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/FreeGroup/Basic.lean#L523)
reverses the word and changes each sign.
-/

open Computable

set_option linter.hashCommand false

#guard words ([] : List Bool) 3 == [[]]
#guard words [true, false] 0 == [[]]
#guard (words [true, false] 4).length == 31
#guard FreeGroup.invRev [('a', true), ('b', false)] == [('b', true), ('a', false)]

example (n : ℕ) (w : List Bool) :
    w ∈ words [true, false] n ↔ w.length ≤ n :=
  words_mem_iff (by decide) n w

example {α : Type*} [Primcodable α] :
    Computable₂ fun (w : List (α × Bool)) (n : ℕ) =>
      (List.replicate n (FreeGroup.invRev w)).flatten :=
  (list_repeat.comp (invRev.comp fst) snd).to₂
