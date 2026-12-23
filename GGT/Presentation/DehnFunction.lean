/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Commutator
public import Mathlib.Data.Set.Finite.List

/-!
# The Dehn function of a presentation

**Source.** Timothy Riley, *What is a Dehn function?*,
[§2, pp. 6–9](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=6).
We count conjugates in the free group. Finiteness of the alphabet suffices
for the maximum over words to exist, even with infinitely many relators.
-/

@[expose] public section

namespace Group

open Subgroup

theorem exists_area_iff {F : Type*} [Group F] {S : Set F} {x : F} :
    (∃ m, HasAreaLE S x m) ↔ x ∈ normalClosure S := by
  refine ⟨fun ⟨_, h⟩ ↦ h.mem_normalClosure, ?_⟩
  intro h
  change x ∈ closure (conjugatesOfSet S) at h
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, hr, he⟩ := mem_conjugatesOfSet_iff.mp hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp he
    exact ⟨1, HasAreaLE.conjugate_relator hr g⟩
  | one => exact ⟨0, HasAreaLE.one S⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, hm.mul hn⟩
  | inv _ _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, hm.inv⟩

namespace Presentation

variable {G ι : Type*} [Group G] (P : Presentation G ι)

theorem exists_area_iff_null (w : List (ι × Bool)) :
    (∃ m, HasAreaLE P.rel (FreeGroup.mk w) m) ↔ P.toGenerators.wordProd w = 1 := by
  rw [exists_area_iff, ← P.ker_lift, MonoidHom.mem_ker]
  rfl

variable [Finite ι]

theorem exists_filling_bound (n : ℕ) :
    ∃ m, ∀ w : List (ι × Bool), w.length ≤ n → P.toGenerators.wordProd w = 1 →
      HasAreaLE P.rel (FreeGroup.mk w) m := by
  classical
  let W := {w : List (ι × Bool) | w.length ≤ n ∧ P.toGenerators.wordProd w = 1}
  have : Finite W := ((List.finite_length_le (ι × Bool) n).subset
    (show W ⊆ _ from fun _ h ↦ h.1)).to_subtype
  choose k hk using fun w : W ↦ (P.exists_area_iff_null w.val).mpr w.property.2
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  exact ⟨m, fun w hw he ↦ (hk ⟨w, hw, he⟩).mono (hm (Set.mem_range_self _))⟩

/-- The least uniform filling bound for all null words of length at most n. -/
noncomputable def dehnFunction (n : ℕ) : ℕ :=
  sInf {m | ∀ w : List (ι × Bool), w.length ≤ n → P.toGenerators.wordProd w = 1 →
    HasAreaLE P.rel (FreeGroup.mk w) m}

theorem area_le_dehnFunction {w : List (ι × Bool)} {n : ℕ} (hw : w.length ≤ n)
    (he : P.toGenerators.wordProd w = 1) : HasAreaLE P.rel (FreeGroup.mk w) (P.dehnFunction n) :=
  Nat.sInf_mem (s := {m | ∀ v : List (ι × Bool), v.length ≤ n →
    P.toGenerators.wordProd v = 1 → HasAreaLE P.rel (FreeGroup.mk v) m})
    (P.exists_filling_bound n) w hw he

theorem dehnFunction_le_iff {n m : ℕ} :
    P.dehnFunction n ≤ m ↔ ∀ w : List (ι × Bool), w.length ≤ n →
      P.toGenerators.wordProd w = 1 → HasAreaLE P.rel (FreeGroup.mk w) m :=
  ⟨fun h _ hw he ↦ (P.area_le_dehnFunction hw he).mono h, fun h ↦ Nat.sInf_le h⟩

theorem dehnFunction_mono : Monotone P.dehnFunction :=
  fun _ _ h ↦ P.dehnFunction_le_iff.mpr fun _ hw he ↦ P.area_le_dehnFunction (hw.trans h) he

theorem hasLinearFilling_iff {C : ℕ} :
    P.HasLinearFilling C ↔ ∀ n, P.dehnFunction n ≤ C * n := by
  constructor
  · exact fun h _ ↦ P.dehnFunction_le_iff.mpr fun w hw he ↦
      (h w he).mono (Nat.mul_le_mul_left C hw)
  · exact fun h w he ↦ P.dehnFunction_le_iff.mp (h w.length) w le_rfl he

end Presentation

end Group
