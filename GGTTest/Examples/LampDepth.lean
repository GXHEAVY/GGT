/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampDepth

/-!
# A lamplighter dead end and a shortest way out

**Source.** Cleary and Taback,
[Theorem 4.3 and Figure 2](https://arxiv.org/pdf/math/0309344#page=10).
-/

open Lamplighter

example : generators.wordLength (full 5) = 31 := length_full 5

example : generators.IsDeadEnd (full 5) := deadEnd_full (by decide)

example : generators.HasEscapeDepth (full 5) 11 := escapeDepth_full 5

example : ¬generators.HasEscapeDepth (full 5) 6 := by
  intro h
  have := h.unique (escapeDepth_full 5)
  omega

example : lit (shift (full 5) 11) = lit (full 5) ∧
    generators.wordLength (shift (full 5) 11) = 32 :=
  ⟨lit_shift _ _, length_escape 5⟩

example : ¬generators.IsDeadEnd (full 0) := by
  intro h
  obtain ⟨g, hg, he⟩ := (escapeDepth_full 0).2
  exact he.not_ge (h g hg.le)
