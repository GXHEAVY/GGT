/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.ComputableWreath
meta import GGT.Growth.LampWordProblem

/-!
# Testing words in iterated wreath products

**Source.** Miasnikov, Vassileva and Weiß,
[Lemma 3.1 and Theorem 3.2](https://arxiv.org/pdf/1612.05954#page=7)
use the factor word problems to distinguish sites and test their lamp values.
-/

open RestrictedWreath

set_option linter.hashCommand false

#guard wordTest integerWordTest []
#guard !wordTest integerWordTest [(.inr (), true)]
#guard !wordTest integerWordTest [(.inl (), false)]

-- The cursor returns but the two opposing adjustments occur at distinct sites.
#guard !wordTest integerWordTest
  [(.inr (), true), (.inl (), true), (.inr (), false), (.inl (), false)]

-- Both adjustments are at the same nonidentity site.
#guard wordTest integerWordTest
  [(.inr (), true), (.inl (), true), (.inr (), true), (.inr (), false),
    (.inl (), false), (.inr (), false)]

-- The cursor group itself has a lamp and a cursor.
#guard wordTest (wordTest integerWordTest)
  [(.inr (.inl ()), true), (.inl (), false), (.inr (.inr ()), true),
    (.inr (.inr ()), false), (.inl (), true), (.inr (.inl ()), false)]

example {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)
    (test : List (κ × Bool) → Bool) (ht : ∀ w, test w = true ↔ B.wordProd w = 1)
    (w : List ((Unit ⊕ (Unit ⊕ κ)) × Bool)) :
    wordTest (wordTest test) w = true ↔
      (generators Int.unitStep (generators Int.unitStep B)).wordProd w = 1 :=
  wordTest_iff _ _ (wordTest_iff B test ht) w

example : Computable (wordTest (wordTest integerWordTest)) :=
  computable_wordTest (computable_wordTest primrec_integerWordTest.to_comp)
