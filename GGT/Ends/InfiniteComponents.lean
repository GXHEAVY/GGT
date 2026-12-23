/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Components

/-!
# Infinite components and ends

**Source.** Lyons and Peres, *Probability on Trees and Networks*,
[p. 264](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/lyons_peres.pdf#page=275).
For connected locally finite graphs we compare the finite-cut criterion
with Mathlib's compatible families of components.
-/

public section

namespace SimpleGraph

open Opposite CategoryTheory

variable {V : Type*} {D : SimpleGraph V} [D.LocallyFinite] (c : D.Connected)

include c

/-- Mathlib's inverse-limit existence argument, with arbitrary vertex universe. -/
theorem Connected.exists_end [Infinite V] : Nonempty D.end := by
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  let F := D.componentComplFunctor
  have : ∀ j, Finite (F.obj j) := fun j ↦ componentCompl_finite (G := D) j.unop
  have : ∀ j, Nonempty (F.obj j) := fun j ↦ D.componentCompl_nonempty_of_infinite j.unop
  exact Set.nonempty_coe_sort.mpr (nonempty_sections_of_finite_inverse_system F)

/-- An infinite component of a finite complement occurs as the choice of an end. -/
theorem Connected.exists_end_of_infinite_component {K : Finset V}
    {C : D.ComponentCompl K} (hi : C.supp.Infinite) :
    ∃ e : D.end, e.val (op K) = C := by
  have : Infinite V := Set.infinite_univ_iff.mp (hi.mono (Set.subset_univ _))
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  let F := D.componentComplFunctor
  have : ∀ j, Finite (F.obj j) := fun j ↦ componentCompl_finite (G := D) j.unop
  have : ∀ j, Nonempty (F.obj j) := fun j ↦ D.componentCompl_nonempty_of_infinite j.unop
  have h := F.isMittagLeffler_of_exists_finite_range fun j ↦
    ⟨j, 𝟙 j, Set.finite_range _⟩
  have := F.toEventualRanges_nonempty h
  let x : F.toEventualRanges.obj (op K) := ⟨C, (D.infinite_iff_in_eventualRange C).mp hi⟩
  obtain ⟨u, hu⟩ := F.toEventualRanges.eval_section_surjective_of_surjective
    (F.surjective_toEventualRanges h) (op K) x
  exact ⟨F.toEventualRangesSectionsEquiv u, congrArg Subtype.val hu⟩

/-- Characterise one end by the infinite components of each finite complement. -/
theorem Connected.card_ends_eq_one_iff :
    Nat.card D.end = 1 ↔ ∀ K : Finset V, ∃! C : D.ComponentCompl K, C.supp.Infinite := by
  refine ⟨fun h K ↦ ?_, card_ends_of_unique_infinite⟩
  obtain ⟨hs, ⟨e⟩⟩ := Nat.card_eq_one_iff_unique.mp h
  refine ⟨e.val (op K), end_component_infinite e K, fun C hC ↦ ?_⟩
  obtain ⟨f, rfl⟩ := c.exists_end_of_infinite_component hC
  rw [hs.allEq f e]

/-- Local finiteness ensures that the union of the remaining components is finite. -/
theorem Connected.cofinite_component_of_one_end (h : Nat.card D.end = 1) (K : Finset V) :
    ∃ C : D.ComponentCompl K, C.suppᶜ.Finite := by
  classical
  obtain ⟨C, _, hu⟩ := c.card_ends_eq_one_iff.mp h K
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  let S := {U : D.ComponentCompl K | U ≠ C}
  have hf : (⋃ U ∈ S, U.supp).Finite := by
    apply (Set.toFinite S).biUnion
    intro U hU
    by_contra hU'
    exact hU (hu U hU')
  refine ⟨C, (K.finite_toSet.union hf).subset ?_⟩
  intro x hx
  by_cases hk : x ∈ (K : Set V)
  · exact .inl hk
  refine .inr (Set.mem_iUnion₂.mpr ⟨D.componentComplMk hk, ?_, D.componentComplMk_mem hk⟩)
  change D.componentComplMk hk ≠ C
  intro he
  exact hx (he ▸ D.componentComplMk_mem hk)

end SimpleGraph
