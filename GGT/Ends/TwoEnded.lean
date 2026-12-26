/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Commensurated
public import GGT.Ends.Hopf
public import GGT.Ends.Nested
public import GGT.Ends.TwoComponents
public import GGT.Ends.VirtuallyCyclic

/-!
# Two-ended groups

**Source.** Behrstock, *Geometric Group Theory: An Introduction*,
[Theorems 4.8 and 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8).
A finite gap between two translates meets every right coset of a cyclic subgroup.
-/

public section

namespace Group.Generators

open SimpleGraph Set Filter Opposite

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

/-- Some group element generates a subgroup of finite index. -/
theorem exists_finiteIndex_zpowers_of_two_ends
    (h : Nat.card (mulCayley (range P.val)).end = 2) :
    ∃ g : G, (Subgroup.zpowers g).FiniteIndex := by
  let D := mulCayley (range P.val)
  let := P.mulCayley_locallyFinite
  have ha : D.InvariantUnder G := fun _ _ _ ↦ mulCayley_adj_mul_iff_right
  have := (MulAction.pretransitive_iff_subsingleton_quotient G G).mp inferInstance
  obtain ⟨a, b, hab, hall⟩ := Nat.card_eq_two_iff.mp h
  obtain ⟨K, g, e, d, hd, hs, hne⟩ := ha.exists_nested_end P.mulCayley_connected hab
  have hpair (u : D.end) : u = a ∨ u = b := Set.eq_univ_iff_forall.mp hall u
  have hed : e ≠ d := fun he ↦ hd (by rw [he])
  have he (u : D.end) : u = e ∨ u = d := by
    grind [hpair u, hpair e, hpair d]
  have hf := ha.finite_gap P.mulCayley_connected he hd hs
  refine ⟨g, Subgroup.finiteIndex_zpowers_of_nested hs (fun u ↦ ?_) hne hf⟩
  filter_upwards [P.eventually_component_eq K u] with x hx
  exact Set.ext_iff.mp hx (e.val (op K))

/-- An infinite group has two ends precisely when it is virtually cyclic.
The explicit infinitude condition excludes finite groups. -/
theorem card_ends_eq_two_iff :
    Nat.card (mulCayley (range P.val)).end = 2 ↔ Infinite G ∧ IsVirtuallyCyclic G := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := P.exists_finiteIndex_zpowers_of_two_ends h
    obtain ⟨a, _, _, _⟩ := Nat.card_eq_two_iff.mp h
    exact ⟨Set.infinite_univ_iff.mp ((end_component_infinite a ∅).mono (subset_univ _)),
      ⟨Subgroup.zpowers g, inferInstance, hg⟩⟩
  · rintro ⟨hi, hv⟩
    exact P.card_ends_of_virtuallyCyclic

/-- For a group with multiple ends, failure of virtual cyclicity forces
uncountably many ends. -/
theorem uncountable_ends_of_not_virtuallyCyclic
    (h : Nontrivial (mulCayley (range P.val)).end) (hv : ¬ IsVirtuallyCyclic G) :
    Uncountable (mulCayley (range P.val)).end :=
  (P.two_or_uncountable_ends h).resolve_left fun he ↦ hv (P.card_ends_eq_two_iff.mp he).2

end Group.Generators
