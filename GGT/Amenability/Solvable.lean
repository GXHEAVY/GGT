/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Extensions
public import GGT.Amenability.Local
public import GGT.Amenability.VirtuallyAbelian
public import Mathlib.GroupTheory.Nilpotent

/-!
# Solvable groups and finite extensions

**Sources.** Juschenko, *Elementary amenable groups*,
[Theorem 0.0.2](https://web.ma.utexas.edu/users/juschenko/files/Lecture3.pdf#page=2)
and Löh, [Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
We prove amenability using the derived series, without introducing a class
of elementary amenable groups. No finite generation is required.
-/

public section

open Set Subgroup
open scoped Pointwise

namespace MulAction.HasInvariantProbability

variable {G X : Type*} [Group G]

theorem of_finite [MulAction G X] [Finite X] [Nonempty X] : HasInvariantProbability G X := by
  apply FoelnerCondition.amenable
  intro K _ n
  refine ⟨univ, finite_univ, ?_⟩
  simp

theorem finiteIndex_iff (H : Subgroup G) [H.FiniteIndex] :
    HasInvariantProbability G G ↔ HasInvariantProbability H H := by
  refine ⟨fun h ↦ h.of_injective H.subtype H.subtype_injective, fun h ↦ ?_⟩
  exact (quotient_iff H.normalCore).mpr
    ⟨h.of_injective (Subgroup.inclusion H.normalCore_le) (Subgroup.inclusion_injective _),
      of_finite⟩

/-- Reduce to a finite generating family and apply the polynomial growth result. -/
theorem of_commutative [IsMulCommutative G] : HasInvariantProbability G G := by
  apply iff_fg_subgroups.mpr
  intro H hH
  obtain ⟨_, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp
    ((Group.fg_iff_subgroup_fg H).mpr hH)
  exact P.amenable_of_abelian_subgroup ⊤

theorem commutator_iff :
    HasInvariantProbability G G ↔ HasInvariantProbability (_root_.commutator G)
      (_root_.commutator G) := by
  refine ⟨fun h ↦ h.of_injective _ (_root_.commutator G).subtype_injective, fun h ↦ ?_⟩
  apply of_ker (of_commutative (G := Group.Abelianization G)) Group.Abelianization.of
  rw [Group.Abelianization.ker_of]
  exact h

/-- Amenability can be tested at any depth in the derived series. -/
theorem derivedSeries_iff (n : ℕ) :
    HasInvariantProbability G G ↔
      HasInvariantProbability (Subgroup.derivedSeries G n) (Subgroup.derivedSeries G n) := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    exact ⟨fun h ↦ h.of_injective _ (⊤ : Subgroup G).subtype_injective,
      fun h ↦ h.of_surjective (⊤ : Subgroup G).subtype fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩⟩
  | succ n ih =>
    let H := Subgroup.derivedSeries G n
    let f := H.subtype.comp (_root_.commutator H).subtype
    have hf : Function.Injective f := H.subtype_injective.comp
      (_root_.commutator H).subtype_injective
    have hr : f.range = Subgroup.derivedSeries G (n + 1) := by
      unfold f
      rw [MonoidHom.range_comp, range_subtype, map_subtype_commutator]
      rfl
    rw [← hr, range_iff hf]
    exact ih.trans commutator_iff

theorem of_solvable [h : Group.IsSolvable G] : HasInvariantProbability G G := by
  obtain ⟨n, hn⟩ := h.solvable
  rw [derivedSeries_iff n, hn]
  exact of_finite

theorem of_nilpotent [Group.IsNilpotent G] : HasInvariantProbability G G :=
  of_solvable

theorem of_virtually_solvable (H : Subgroup G) [H.FiniteIndex] [Group.IsSolvable H] :
    HasInvariantProbability G G :=
  (finiteIndex_iff H).mpr of_solvable

end MulAction.HasInvariantProbability
