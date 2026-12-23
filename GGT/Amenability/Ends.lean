/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.TwoEnded
public import GGT.Amenability.Doubling
public import GGT.Ends.Expansion
public import GGT.Amenability.InvariantProbability
public import GGT.Amenability.VirtuallyAbelian

/-!
# Amenability and the number of ends

**Sources.** Löh, *Geometric Group Theory*,
[Theorem 8.2.14][loh]
and Riley, [Amenability and growth][riley].
A finite-index cyclic subgroup supplies the abelian subgroup for the growth argument.
For the converse with multiple ends we use expansion and the matching
argument of [Ceccherini-Silberstein, Grigorchuk and de la Harpe, Theorem 32][cgh].

[cgh]: https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19

[loh]: https://www.math.uni.wroc.pl/~swiatkow/_dydaktyka/ggt/ggt_book_draft_clara_loh.pdf#page=278
[riley]: https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8
-/

public section

namespace Group.Generators

open MulAction SimpleGraph

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

include P in
theorem amenable_of_virtuallyCyclic [IsVirtuallyCyclic G] : HasInvariantProbability G G := by
  obtain ⟨H, hc, hf⟩ := IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  exact P.amenable_of_abelian_subgroup H

theorem amenable_of_two_ends (h : Nat.card (mulCayley (Set.range P.val)).end = 2) :
    HasInvariantProbability G G := by
  have := (P.card_ends_eq_two_iff.mp h).2
  exact P.amenable_of_virtuallyCyclic

theorem uncountable_ends_of_nonamenable (h : Nontrivial (mulCayley (Set.range P.val)).end)
    (hna : ¬ HasInvariantProbability G G) : Uncountable (mulCayley (Set.range P.val)).end :=
  (P.two_or_uncountable_ends h).resolve_left (mt P.amenable_of_two_ends hna)

/-- A group with infinitely many ends is nonamenable. -/
theorem not_amenable_of_infinite_ends [Infinite (mulCayley (Set.range P.val)).end] :
    ¬ HasInvariantProbability G G := by
  obtain ⟨_, hk, h⟩ := P.expansion_of_infinite_ends
  exact P.not_amenable_of_expansion hk h

/-- For groups with more than one end, amenability is equivalent to two ends. -/
theorem amenable_iff_two_ends (h : Nontrivial (mulCayley (Set.range P.val)).end) :
    HasInvariantProbability G G ↔ Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  refine ⟨fun ha ↦ ?_, P.amenable_of_two_ends⟩
  rcases P.two_or_uncountable_ends h with he | he
  · exact he
  exact (P.not_amenable_of_infinite_ends ha).elim

/-- The one-ended case is essential to exclude here. -/
theorem nonamenable_iff_uncountable_ends (h : Nontrivial (mulCayley (Set.range P.val)).end) :
    ¬ HasInvariantProbability G G ↔ Uncountable (mulCayley (Set.range P.val)).end := by
  rw [P.amenable_iff_two_ends h, P.uncountable_ends_iff_of_nontrivial h]

end Group.Generators
