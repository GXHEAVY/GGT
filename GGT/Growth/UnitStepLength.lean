/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Integers
import GGT.Ends.VirtuallyCyclic

/-!
# Word length for the unit step on the integers

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 4.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
identifies the unit-step word metric with the usual distance on the integers.
We take one endpoint to be zero.
-/

public section

open Multiplicative

theorem Int.unitStep_length (a : Multiplicative ℤ) :
    Int.unitStep.wordLength a = a.toAdd.natAbs := by
  have hu (n : ℕ) : Int.unitStep.wordLength (ofAdd (n : ℤ)) = n := by
    have he := Int.unitStep_geodesic 0 n
    rw [Int.unitStep.mulCayley_dist] at he
    simpa using he
  obtain ⟨z, rfl⟩ := ofAdd.surjective a
  cases z with
  | ofNat n => exact hu n
  | negSucc n =>
    change Int.unitStep.wordLength (ofAdd (-((n + 1 : ℕ) : ℤ))) = n + 1
    rw [ofAdd_neg, Group.Generators.wordLength_inv, hu]
