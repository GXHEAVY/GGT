/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.HeisenbergCentre
public import Mathlib.GroupTheory.Nilpotent

/-!
# The abelianisation and nilpotency class of the integral Heisenberg group

**Source.** Juschenko, [Theorem 0.0.2 and the following example](https://web.ma.utexas.edu/users/juschenko/files/Lecture3.pdf#page=2).
Use the coordinate commutator to compute the derived subgroup and the
first two terms of Mathlib's upper central series.
-/

public section

open Subgroup Multiplicative

namespace IntegralHeisenberg

theorem derived_eq_center :
    _root_.commutator IntegralHeisenberg = center IntegralHeisenberg := by
  rw [center_eq, ← ker_projection]
  refine le_antisymm (Group.Abelianization.commutator_le_ker projection) ?_
  rw [ker_projection]
  rintro _ ⟨k, rfl⟩
  have hc : c ∈ _root_.commutator IntegralHeisenberg := by
    rw [← commutator_ab, _root_.commutator_def]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  simpa only [c_zpow, ofAdd_toAdd] using (_root_.commutator IntegralHeisenberg).zpow_mem hc k.toAdd

theorem isAbelianization : Group.IsAbelianization projection :=
  Group.IsAbelianization.of_ker_le projection_surjective
    (by rw [derived_eq_center, center_eq, ker_projection])

theorem upperCentralSeries_two : upperCentralSeries IntegralHeisenberg 2 = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  rw [mem_upperCentralSeries_succ_iff, upperCentralSeries_one, ← derived_eq_center,
    _root_.commutator_def]
  exact fun h ↦ commutator_mem_commutator (mem_top _) (mem_top _)

instance : Group.IsNilpotent IntegralHeisenberg := ⟨⟨2, upperCentralSeries_two⟩⟩

theorem nilpotencyClass_eq : Group.nilpotencyClass IntegralHeisenberg = 2 := by
  have hu := upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp upperCentralSeries_two
  have hl : ¬Group.nilpotencyClass IntegralHeisenberg ≤ 1 := by
    intro h
    have he := upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h
    rw [upperCentralSeries_one, center_eq, ← ker_projection] at he
    have ha : a ∈ projection.ker := he.symm ▸ mem_top _
    have hz : a.x = 0 := congrArg (fun p ↦ p.1.toAdd) (MonoidHom.mem_ker.mp ha)
    simp [a, horizontal] at hz
  omega

end IntegralHeisenberg
