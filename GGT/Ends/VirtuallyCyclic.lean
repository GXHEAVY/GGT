/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Prod
public import GGT.Ends.Line
public import GGT.Growth.Integers
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-!
# Infinite virtually cyclic groups have two ends

**Source.** Behrstock, *Geometric Group Theory: An Introduction*,
[Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=9).
Apply finite-index invariance to the Cayley graph of the integers.
-/

public section

open SimpleGraph Multiplicative Set

/-- The unit-step Cayley graph on the integers is a geodesic line. -/
theorem Int.unitStep_geodesic :
    (mulCayley (range Int.unitStep.val)).IsGeodesicLine ofAdd := by
  intro i n
  rw [Int.unitStep.mulCayley_dist]
  change Int.unitStep.wordLength (ofAdd (-i + (i + n))) = n
  rw [neg_add_cancel_left]
  have iff (r : ℕ) : Int.unitStep.wordLength (ofAdd (n : ℤ)) ≤ r ↔ n ≤ r := by
    have he : (n : ℤ) ∈ Int.unitStep.schreierBall 0 r ↔ n ≤ r := by
      rw [Int.unitStep_schreierBall, mem_Icc]
      omega
    rw [Group.Generators.mem_schreierBall_iff] at he
    rw [← he]
    constructor
    · exact fun h ↦ ⟨_, h, show (n : ℤ) + 0 = n by omega⟩
    · rintro ⟨g, h, hg⟩
      change g.toAdd + 0 = (n : ℤ) at hg
      rw [add_zero] at hg
      rw [← hg]
      exact h
  exact le_antisymm ((iff n).mpr le_rfl) ((iff _).mp le_rfl)

variable {G ι : Type*} [Group G]

/-- An explicit finite-index embedding of the additive integers, written
multiplicatively, into any infinite virtually cyclic group. -/
theorem Group.IsVirtuallyCyclic.exists_int_embedding [Infinite G] [Group.IsVirtuallyCyclic G] :
    ∃ f : Multiplicative ℤ →* G, Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨H, hc, hf⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  have : Infinite H := by
    rw [← not_finite_iff_infinite]
    intro h
    have := (Subgroup.finite_iff_finite_and_finiteIndex H).mpr ⟨h, hf⟩
    exact _root_.not_finite G
  obtain ⟨x, hx⟩ := hc
  have ho := Infinite.orderOf_eq_zero_of_forall_mem_zpowers (g := x) hx
  let f := H.subtype.comp (zpowersHom H x)
  refine ⟨f, H.subtype_injective.comp ?_, ?_⟩
  · exact (injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp ho)).comp
      toAdd.injective
  · have he : f.range = H := by
      apply le_antisymm
      · rintro _ ⟨z, rfl⟩
        exact ((zpowersHom H x) z).property
      · intro g hg
        obtain ⟨n, hn⟩ := hx ⟨g, hg⟩
        exact ⟨ofAdd n, congrArg Subtype.val hn⟩
    rwa [he]

theorem Group.Generators.card_ends_of_virtuallyCyclic [Infinite G] [Group.IsVirtuallyCyclic G]
    (P : Group.Generators G ι) [Finite ι] :
    Nat.card (mulCayley (range P.val)).end = 2 := by
  obtain ⟨f, hi, hf⟩ := Group.IsVirtuallyCyclic.exists_int_embedding (G := G)
  rw [Int.unitStep.card_ends_of_finiteIndex P f hi]
  exact Int.unitStep_geodesic.card_ends ofAdd.surjective
