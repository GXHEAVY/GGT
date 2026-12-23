/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Amalgam
public import GGT.Ends.Gluing

/-!
# Amalgamating one-ended groups

**Source.** Koberda, *Geometry and Combinatorics via Right-Angled Artin Groups*,
[sketch of Theorem 15.3.2, pp. 488–489](https://par.nsf.gov/servlets/purl/10421578#page=15).
We treat two one-ended factors. The common subgroup may have infinite index.
-/

public section

namespace BassSerre.Amalgam

open Monoid Monoid.PushoutI

variable {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H] [Infinite H]
    (φ : ∀ i, H →* F i) (hi : ∀ i, Function.Injective (φ i))

include hi

theorem oneEnded_of_factors (h : ∀ i, Group.OneEnded (F i)) : Group.OneEnded (PushoutI φ) := by
  have ho (i : Bool) : Group.OneEnded (factor φ i) :=
    (h i).of_equiv (MonoidHom.ofInjective (of_injective hi i))
  have : Infinite ↥(factor φ false ⊓ factor φ true) := by
    rw [factor, factor, inf_of_range_eq_base_range hi (by decide : false ≠ true)]
    exact Infinite.of_injective _ (MonoidHom.ofInjective (base_injective hi)).injective
  exact (ho false).of_sup (ho true) (sup_eq_top φ)

end BassSerre.Amalgam
