/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.AmalgamOneEnd
public import GGT.BassSerre.HNNOneEnd
public import GGT.Ends.Prod
public import GGT.Growth.Integers

/-!
# Two planes glued along an axis

**Source.** Koberda,
[sketch of Theorem 15.3.2](https://par.nsf.gov/servlets/purl/10421578#page=15).
We use an infinite cyclic subgroup of infinite index in each vertex group.
The HNN example identifies the two coordinate axes in a single plane.
-/

public section

namespace GluingChecks

open Monoid

abbrev Z := Multiplicative ℤ
abbrev Plane := Z × Z
abbrev attach (_ : Bool) : Z →* Plane := MonoidHom.inl Z Z

theorem plane_oneEnded : Group.OneEnded Plane := by
  let P := Int.unitStep.prod Int.unitStep
  exact P.oneEnded_iff.mpr P.card_ends_prod

theorem faithful (i : Bool) : Function.Injective (attach i) :=
  fun _ _ he ↦ congrArg Prod.fst he

example (i : Bool) : Infinite (Plane ⧸ (attach i).range) := by
  apply Infinite.of_injective (fun z : Z ↦ (↑((1, z) : Plane) : Plane ⧸ (attach i).range))
  intro x y h
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp h
  have he : 1 = x⁻¹ * y := congrArg Prod.snd hz
  exact inv_mul_eq_one.mp he.symm

example : Group.OneEnded (PushoutI (G := fun _ ↦ Plane) attach) :=
  BassSerre.Amalgam.oneEnded_of_factors (F := fun _ ↦ Plane) attach faithful
    (fun _ ↦ plane_oneEnded)

abbrev horizontal := (MonoidHom.inl Z Z).range
abbrev vertical := (MonoidHom.inr Z Z).range

theorem first_inj : Function.Injective (MonoidHom.inl Z Z) :=
  fun _ _ h ↦ congrArg Prod.fst h

theorem second_inj : Function.Injective (MonoidHom.inr Z Z) :=
  fun _ _ h ↦ congrArg Prod.snd h

noncomputable def identify : horizontal ≃* vertical :=
  (MonoidHom.ofInjective first_inj).symm.trans (MonoidHom.ofInjective second_inj)

example : Infinite (Plane ⧸ vertical) := by
  apply Infinite.of_injective (fun z : Z ↦ (↑((z, 1) : Plane) : Plane ⧸ vertical))
  intro x y h
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp h
  have he : 1 = x⁻¹ * y := congrArg Prod.fst hz
  exact inv_mul_eq_one.mp he.symm

theorem extension_oneEnded : Group.OneEnded (HNNExtension Plane horizontal vertical identify) := by
  have : Infinite horizontal :=
    Infinite.of_injective _ (MonoidHom.ofInjective first_inj).injective
  exact BassSerre.HNN.oneEnded_of_base identify plane_oneEnded

example :
    let P := BassSerre.HNN.generators identify (Int.unitStep.prod Int.unitStep)
    Nat.card (SimpleGraph.mulCayley (Set.range P.val)).end = 1 :=
  (Group.Generators.oneEnded_iff _).mp extension_oneEnded

end GluingChecks
