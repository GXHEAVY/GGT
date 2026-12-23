/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Action
public import GGT.BassSerre.Cut
public import GGT.BassSerre.Incidence
public import Mathlib.GroupTheory.Coprod.Basic

/-!
# The Bass–Serre tree of a free product

**Source.** *Groups acting on trees*,
[Theorem 4.3](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
The binary coproduct's universal property extends the two labelling actions.
-/

@[expose] public section

namespace BassSerre.FreeProduct

open Monoid.Coprod SimpleGraph

variable (A B : Type*) [Group A] [Group B]

abbrev first := (inl : A →* A ∗ B).range
abbrev second := (inr : B →* A ∗ B).range
abbrev tree := graph (first A B) (second A B)

theorem inf_eq_bot : first A B ⊓ second A B = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨a, rfl⟩, ⟨b, he⟩⟩
  have h := congrArg (fst : A ∗ B →* A) he
  simp only [fst_apply_inr, fst_apply_inl] at h
  rw [← h, map_one]
  exact Subgroup.one_mem _

theorem isTree : (tree A B).IsTree := by
  let C := first A B ⊓ second A B
  let ρ := lift ((shift (A ∗ B)).comp inl) ((twistedShift C).comp inr)
  apply isTree_of_shift _ _ ρ range_inl_sup_range_inr
  · rintro _ ⟨a, rfl⟩
    exact lift_apply_inl _ _ _
  · rintro _ ⟨b, rfl⟩
    exact lift_apply_inr _ _ _

/-- Each element labels exactly one edge and no two labels coincide. -/
theorem edge_bijective :
    Function.Bijective (fun g : A ∗ B ↦
      (⟨edge (first A B) (second A B) g, adj _ _ g⟩ : (tree A B).edgeSet)) := by
  constructor
  · intro g h he
    have e := (edge_eq (first A B) (second A B) g h).mp (congrArg Subtype.val he)
    rwa [inf_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at e
  · rintro ⟨e, he⟩
    obtain ⟨g, hg⟩ := exists_edge (first A B) (second A B) he
    exact ⟨g, Subtype.ext hg⟩

theorem fixes_edge_iff_one (g h : A ∗ B) :
    edge (first A B) (second A B) (h * g) = edge (first A B) (second A B) g ↔ h = 1 := by
  rw [edge_eq, inf_eq_bot, Subgroup.mem_bot, inv_mul_eq_one, mul_eq_right]

/-- Each element of the first factor labels a distinct edge at a first-type vertex. -/
noncomputable def firstNeighbors (g : A ∗ B) :
    A ≃ (tree A B).neighborSet (left (first A B) (second A B) g) := by
  have h := leftNeighbors (first A B) (second A B) g
  have hd : Disjoint (first A B) (second A B) := disjoint_iff.mpr (inf_eq_bot A B)
  rw [Subgroup.subgroupOf_eq_bot.mpr hd.symm] at h
  let e : A ≃ first A B := Equiv.ofBijective (inl : A →* A ∗ B).rangeRestrict
    ⟨fun _ _ he ↦ inl_injective (congrArg Subtype.val he), MonoidHom.rangeRestrict_surjective _⟩
  exact (e.trans (QuotientGroup.quotientEquivSelf _).symm).trans h

/-- The other valence is the size of the second factor. -/
noncomputable def secondNeighbors (g : A ∗ B) :
    B ≃ (tree A B).neighborSet (right (first A B) (second A B) g) := by
  have h := rightNeighbors (first A B) (second A B) g
  have hd : Disjoint (first A B) (second A B) := disjoint_iff.mpr (inf_eq_bot A B)
  rw [Subgroup.subgroupOf_eq_bot.mpr hd] at h
  let e : B ≃ second A B := Equiv.ofBijective (inr : B →* A ∗ B).rangeRestrict
    ⟨fun _ _ he ↦ inr_injective (congrArg Subtype.val he), MonoidHom.rangeRestrict_surjective _⟩
  exact (e.trans (QuotientGroup.quotientEquivSelf _).symm).trans h

/-- The two-letter word formed from nonidentity elements of opposite factors
acts by translation of length two. -/
theorem inl_mul_inr_translates {a : A} {b : B} (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ l, TranslatesLine (act (first A B) (second A B) (inl a * inr b)) l 2 ∧
      l 0 = left (first A B) (second A B) 1 := by
  refine product_translates _ _ (isTree A B) (a := inl a) (b := inr b)
    (Set.mem_range_self a) ?_ (Set.mem_range_self b) ?_
  · rintro ⟨x, h⟩
    exact ha (by simpa using (congrArg (fst : A ∗ B →* A) h).symm)
  · rintro ⟨x, h⟩
    exact hb (by simpa using (congrArg (snd : A ∗ B →* B) h).symm)

/-- Corollary 4.15. Every finite subgroup is conjugate into a factor. -/
theorem finite_subgroup_le_factor (K : Subgroup (A ∗ B)) [Finite K] :
    ∃ g, K ≤ (first A B).map (MulAut.conj g).toMonoidHom ∨
      K ≤ (second A B).map (MulAut.conj g).toMonoidHom :=
  finite_subgroup _ _ (isTree A B) K

end BassSerre.FreeProduct
