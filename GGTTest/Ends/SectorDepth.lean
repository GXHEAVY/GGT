/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Metric.MedianDepth
import GGT.Ends.CubeEnd
import Mathlib.Order.Interval.Set.Infinite

/-!
# A capacity and two distinct notions of approach

**Source.** ten Cate,
[proof of Proposition 3.1](https://arxiv.org/pdf/2609.08961#page=9).
Check the ternary recurrence and its sharpness for the cube of finite subsets.
-/

open SimpleGraph FiniteSupportCube

set_option linter.hashCommand false in
#guard (List.range 8).map medianCapacity == [2, 3, 4, 6, 9, 13, 19, 28]

example : ¬ ∃ x ∈ (graph ℕ).medianRound (sparse ℕ) 2,
    x ∈ (allPositive ℕ).sector (Finset.range 5) := by
  rw [sector_round_iff, Finset.card_range]
  decide +kernel

example : ∃ x ∈ (graph ℕ).medianRound (sparse ℕ) 3,
    x ∈ (allPositive ℕ).sector (Finset.range 5) := by
  rw [sector_round_iff, Finset.card_range]
  decide +kernel

example : ∃ x ∈ (graph ℕ).medianRound (sparse ℕ) 0,
    x ∈ (allPositive ℕ).sector ∅ :=
  (allPositive ℕ).sector_round (walls ℕ) (median ℕ) ⟨∅, by simp [sparse]⟩
    (pair_witnesses (allPositive ℕ)) 0 ∅ (by simp)

example : ¬ ∃ x ∈ (allPositive ℕ).sector {0, 1}, (graph ℕ).MedianClosure (singletons ℕ) x :=
  missing_sector (allPositive ℕ) (Set.mem_univ _) (Set.mem_univ _) (by decide)

example : Nat.card (graph ℕ).end = 1 := one_end ℕ

example (K : Finset (Finset ℕ)) :
    ∃ x ∈ singletons ℕ, x ∈ (((allPositive ℕ).toEnd (walls ℕ) (median ℕ)).val
      (Opposite.op K)).supp :=
  singleton_in_component _ K

example : ∃ x ∈ (graph ℕ).medianRound (sparse ℕ) 0,
    x ∈ ((boundaryEquiv ℕ).symm ⟨Set.Ici 3, Set.Ici_infinite _⟩).sector (Finset.range 5) := by
  refine ⟨{3, 4}, Finset.card_le_two, fun i hi ↦ ?_⟩
  change i ∈ ({3, 4} : Finset ℕ) ↔ 3 ≤ i
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
  omega
