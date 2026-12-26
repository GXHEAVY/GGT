/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampCalculator
meta import GGT.Examples.LampCalculator

/-!
# Computing conjugacy length and speed in ℤ ≀ ℤ

**Source.** Mercier, [Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
uses one product for each cursor coset. We check both directions of travel,
cancellation, empty support and the two-lamp obstruction to shortest powers.
-/

open RestrictedWreath.LampCalculator

set_option linter.hashCommand false

#guard speed [] == 0 && cyclic [] && straight []

#guard straight [(.inr (), true)] && straight [(.inr (), false)]

#guard
  let w := [(Sum.inl (), true), (Sum.inl (), false)]
  speed w == 0 && conjugacyLength w == 0 && !cyclic w && !straight w

#guard
  let w := [(Sum.inl (), true), (Sum.inr (), true), (Sum.inl (), true), (Sum.inr (), false)]
  speed w == 2 && conjugacyLength w == 4 && cyclic w && !straight w

#guard
  let w := [(Sum.inr (), true), (Sum.inl (), true), (Sum.inr (), false)]
  speed w == 1 && conjugacyLength w == 1 && !cyclic w

#guard
  let w := [(Sum.inl (), true), (Sum.inr (), true), (Sum.inl (), true)]
  drift w == 1 && speed w == 3 && cyclic w && straight w

#guard
  let w := [(Sum.inl (), true), (Sum.inr (), true), (Sum.inl (), false)]
  drift w == 1 && speed w == 1 && !cyclic w && !straight w

#guard
  let w := [(Sum.inl (), true), (Sum.inr (), false), (Sum.inl (), true),
    (Sum.inr (), false), (Sum.inl (), false)]
  drift w == -2 && speed w == 3 && conjugacyLength w == 3 && !cyclic w

#guard
  let w := [(Sum.inl (), true)] ++ List.replicate 100 (Sum.inr (), false) ++
    [(Sum.inl (), true)] ++ List.replicate 100 (Sum.inr (), true)
  speed w == 2 && conjugacyLength w == 202 && cyclic w && !straight w

example (w : List ((Unit ⊕ Unit) × Bool)) (hw : cyclic w = true) :
    let P := RestrictedWreath.generators Int.unitStep Int.unitStep
    speed w = (P.geodesicOffsets (w.length + 1) w).card := by
  have h := RestrictedWreath.line_stableWordLength_eq_card ((cyclic_iff w).mp hw)
  rw [← speed_eq] at h
  exact Nat.cast_injective (R := ℝ) h
