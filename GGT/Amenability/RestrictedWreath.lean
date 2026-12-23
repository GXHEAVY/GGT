/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Extensions
public import GGT.Amenability.Local
public import GGT.GroupAction.LampSites

/-!
# Amenability of restricted wreath products

**Sources.** [*Amenability 2*, Exercise 0.2(c)](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1)
and Löh, [Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
Finite direct products, directed unions and extensions suffice for arbitrary
amenable factors, without a countability assumption.
-/

public section

open MulAction

namespace MulAction.HasInvariantProbability

variable {D : Type*} [Group D]

theorem finite_power (h : HasInvariantProbability D D) (ι : Type*) [Finite ι] :
    HasInvariantProbability (ι → D) (ι → D) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let f := MulEquiv.arrowCongr e.symm (MulEquiv.refl D)
    exact ih.of_injective f.toMonoidHom f.injective
  | h_empty => exact of_fixed 1 fun _ ↦ Subsingleton.elim _ _
  | @h_option ι _ ih =>
    let f : (Option ι → D) →* D × (ι → D) :=
      ⟨⟨fun g ↦ (g none, fun i ↦ g (some i)), rfl⟩, fun _ _ ↦ rfl⟩
    exact (prod_iff.mpr ⟨h, ih⟩).of_injective f
      (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ D)).injective

end MulAction.HasInvariantProbability

namespace RestrictedWreath

open MulAction.HasInvariantProbability

variable {D Q : Type*} [Group D] [Group Q]

theorem kernel_amenable (h : HasInvariantProbability D D) :
    HasInvariantProbability (position D Q).ker (position D Q).ker := by
  apply of_local
  intro K hk
  obtain ⟨s, hs, hK⟩ := exists_sites_of_finite hk
  have := hs.to_subtype
  let H := (sites D hs).range
  have he : H ≤ (position D Q).ker := fun x hx ↦ ((mem_sites_iff hs x).mp hx).1
  let e := Subgroup.subgroupOfEquivOfLe he
  have ha : HasInvariantProbability H H := (range_iff (sites_injective hs)).mpr (h.finite_power s)
  exact ⟨H.subgroupOf _, fun x hx ↦ hK x hx, ha.of_injective e.toMonoidHom e.injective⟩

/-- Amenability of the restricted wreath product detects both factors. -/
theorem amenable_iff :
    HasInvariantProbability (RestrictedWreath D Q) (RestrictedWreath D Q) ↔
      HasInvariantProbability D D ∧ HasInvariantProbability Q Q :=
  ⟨fun h ↦ ⟨h.of_injective (lamp D Q 1) (lamp_injective _),
      h.of_injective (move D Q) move_injective⟩,
    fun h ↦ h.2.of_ker (position D Q) (kernel_amenable h.1)⟩

end RestrictedWreath
