/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.FreeGroup.Expansion
public import GGT.Tree.Ends
public import GGT.Ends.Cayley

/-!
# Ends of a nonabelian free group

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 9.4(3)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
-/

public section

/-- The free Cayley tree in finite rank at least two has uncountably many ends. -/
theorem FreeGroup.uncountable_ends {α : Type*} [Finite α] (h : 2 ≤ Nat.card α) :
    Uncountable (SimpleGraph.mulCayley (Set.range (of (α := α)))).end := by
  apply (isTree_mulCayley α).uncountable_ends
  intro x
  rw [ncard_mulCayley_neighborSet]
  omega

/-- The same conclusion holds for any finite generating family. -/
theorem FreeGroup.uncountable_ends_of_generators {α ι : Type*} [Finite α] [Finite ι]
    (h : 2 ≤ Nat.card α) (P : Group.Generators (FreeGroup α) ι) :
    Uncountable (SimpleGraph.mulCayley (Set.range P.val)).end := by
  obtain ⟨F, _⟩ := (standardGenerators α).changeGenerators_ends P
  have : Uncountable (SimpleGraph.mulCayley (Set.range (standardGenerators α).val)).end :=
    uncountable_ends h
  exact F.injective.uncountable
