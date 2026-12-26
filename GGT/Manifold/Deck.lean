/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# The fundamental group and the deck group of a universal cover

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
uses the deck action. We derive its orbit description from the lifting theorem
in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Topology/Homotopy/Lifting.lean).
Inverting the deck transformation accounts for the opposite multiplication
in Mathlib's monodromy equivalence.
-/

@[expose] public section

noncomputable section

open Function Set

namespace IsCoveringMap

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}
  (hp : IsCoveringMap p)

include hp in
theorem deck_free [PreconnectedSpace E] : IsCancelSMul (deck p) E where
  right_cancel' g h x he := by
    apply Subtype.ext
    exact Homeomorph.ext fun y ↦ congrFun (hp.eq_of_comp_eq g.val.continuous h.val.continuous
      (g.property.trans h.property.symm) x he) y

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

include hp in
/-- The lift of the projection to itself with the specified initial value
has an inverse obtained by interchanging the two lifts of the basepoint. -/
theorem exists_deck {x y : E} (he : p y = p x) : ∃ g : deck p, g • x = y := by
  let f : C(E, M) := ⟨p, hp.continuous⟩
  obtain ⟨u, ⟨hu, pu⟩, _⟩ := hp.existsUnique_continuousMap_lifts f x y he
  obtain ⟨v, ⟨hv, pv⟩, _⟩ := hp.existsUnique_continuousMap_lifts f y x he.symm
  change p ∘ u = p at pu
  change p ∘ v = p at pv
  have left : (v : E → E) ∘ u = id :=
    hp.eq_of_comp_eq (v.continuous.comp u.continuous) continuous_id
      (by rw [← comp_assoc, pv, pu, comp_id]) x (by simp [hu, hv])
  have right : (u : E → E) ∘ v = id :=
    hp.eq_of_comp_eq (u.continuous.comp v.continuous) continuous_id
      (by rw [← comp_assoc, pu, pv, comp_id]) y (by simp [hu, hv])
  let g : E ≃ₜ E := ⟨⟨u, v, congrFun left, congrFun right⟩, u.continuous, v.continuous⟩
  exact ⟨⟨g, pu⟩, hu⟩

include hp in
theorem deck_quotient (hs : Surjective p) : IsQuotientCoveringMap p (deck p) := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).mpr
    ⟨hp, hs, inferInstance, hp.deck_free, fun {x y} ↦ ⟨hp.exists_deck, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact deck.proj_smul g y

/-- Choosing a point in the fibre fixes the fundamental group identification. -/
def fundamentalDeckEquiv (hs : Surjective p) {b : M} (e : p ⁻¹' {b}) :
    FundamentalGroup M b ≃* deck p :=
  ((hp.deck_quotient hs).fundamentalGroupEquiv e).trans (MulEquiv.inv' _).symm

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E M G H : Type*} [TopologicalSpace E] [TopologicalSpace M] [Group G] [Group H]
  [MulAction G E] {p : E → M}

/-- Change the acting group through an isomorphism. -/
theorem reindex (hp : IsQuotientCoveringMap p G) (e : H ≃* G) :
    let := MulAction.compHom E e.toMonoidHom
    IsQuotientCoveringMap p H := by
  let := MulAction.compHom E e.toMonoidHom
  refine ⟨hp.toIsQuotientMap, ⟨fun h ↦ hp.continuous_const_smul (e h)⟩, ?_, ?_⟩
  · intro x y
    rw [hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨h, rfl⟩ := e.surjective g
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨e h, rfl⟩
  · intro x
    obtain ⟨U, hu, hd⟩ := hp.disjoint x
    exact ⟨U, hu, fun h hh ↦ e.injective ((hd (e h) hh).trans (map_one e).symm)⟩

end IsQuotientCoveringMap
