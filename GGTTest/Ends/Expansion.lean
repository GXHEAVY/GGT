/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Expansion
public import GGT.FreeGroup.Ends
public import GGT.BassSerre.FiniteEdge

/-!
# Expansion without a tree assumption on the Cayley graph

**Source.** Lyons and Peres, *Probability on Trees and Networks*,
[Exercise 7.24](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf).
The deterministic full graph is the case relevant here.
-/

public section

open SimpleGraph Monoid.Coprod

variable {ι : Type*} [Finite ι]

example {α : Type*} [Finite α] (h : 2 ≤ Nat.card α) (P : Group.Generators (FreeGroup α) ι) :
    ∃ k : ℕ, 0 < k ∧ ∀ s : Finset (FreeGroup α),
      s.card ≤ ((mulCayley (Set.range P.val)).externalBoundary s).ncard * k := by
  have := FreeGroup.uncountable_ends_of_generators h P
  exact P.expansion_of_infinite_ends

example {A B : Type*} [Group A] [Group B] [Infinite A] [Nontrivial B]
    (P : Group.Generators (A ∗ B) ι) :
    ∃ k : ℕ, 0 < k ∧ ∀ s : Finset (A ∗ B),
      s.card ≤ ((mulCayley (Set.range P.val)).externalBoundary s).ncard * k := by
  have := (BassSerre.FreeProduct.uncountable_ends_iff P).mpr
    (.inl (by rw [Nat.card_eq_zero_of_infinite]; decide))
  exact P.expansion_of_infinite_ends
