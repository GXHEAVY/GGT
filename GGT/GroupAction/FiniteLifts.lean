/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.GroupAction.GraphOrbit
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index

/-!
# Stabilising finitely many lifts

**Source.** Compare Abbott and Martínez-Pedroza,
[Lemma 5.5](https://arxiv.org/pdf/2404.16628#page=22),
on the change of coset families under refinement. Here the map is
equivariant. The stabiliser of a finite family acts on finitely
many choices of lifts.
-/

@[expose] public section

open Set MulAction

namespace MulAction

variable {X Y : Type*}

theorem infinite_fixingSubgroup_image_iff (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (f : X → Y) (he : ∀ (g : G) x, f (g • x) = g • f x)
    {s : Set X} (hs : s.Finite) (hf : (f ⁻¹' (f '' s)).Finite) :
    Infinite (fixingSubgroup G (f '' s)) ↔ Infinite (fixingSubgroup G s) := by
  constructor
  · intro hi
    by_contra! h
    let j : s → X := Subtype.val
    have e : stabilizer G j = fixingSubgroup G s := by
      ext g
      rw [mem_stabilizer_iff, mem_fixingSubgroup_iff, funext_iff]
      exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x x.property⟩
    have : Finite (stabilizer G j) := e.symm ▸ h
    have := hs.to_subtype
    have := hf.to_subtype
    have hb : (↑(fixingSubgroup G (f '' s)) : Set G).Finite := by
      refine (finite_iUnion fun k : s → ↥(f ⁻¹' (f '' s)) ↦
        finite_smul_fiber G j (fun x ↦ (k x).val)).subset ?_
      intro g hg
      have hk (x : s) : g • x.val ∈ f ⁻¹' (f '' s) := by
        rw [mem_preimage, he, (mem_fixingSubgroup_iff G).mp hg _ (mem_image_of_mem _ x.property)]
        exact mem_image_of_mem _ x.property
      exact mem_iUnion.mpr ⟨fun x ↦ ⟨_, hk x⟩, rfl⟩
    exact @_root_.not_finite _ hi hb.to_subtype
  intro hi
  have hl : fixingSubgroup G s ≤ fixingSubgroup G (f '' s) := by
    intro g hg
    apply (mem_fixingSubgroup_iff G).mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← he, (mem_fixingSubgroup_iff G).mp hg x hx]
  exact Infinite.of_injective _ (Subgroup.inclusion_injective hl)

end MulAction

namespace Subgroup

variable {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B)

theorem quotientMapOfLE_smul (g : G) (x : G ⧸ A) :
    quotientMapOfLE h (g • x) = g • quotientMapOfLE h x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

theorem quotientMapOfLE_surjective : Function.Surjective (quotientMapOfLE h) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨↑g, rfl⟩

theorem quotientMapOfLE_preimage (s : Set (G ⧸ B)) :
    quotientMapOfLE h ⁻¹' s = quotientEquivProdOfLE h ⁻¹' (s ×ˢ univ) := by
  ext x
  exact ⟨fun hx ↦ ⟨hx, trivial⟩, fun hx ↦ hx.1⟩

theorem finite_quotientMapOfLE_preimage [A.IsFiniteRelIndex B] {s : Set (G ⧸ B)}
    (hs : s.Finite) : (quotientMapOfLE h ⁻¹' s).Finite := by
  have := (isFiniteRelIndex_iff_finiteIndex.mp (inferInstance : A.IsFiniteRelIndex B))
  rw [quotientMapOfLE_preimage]
  exact (hs.prod finite_univ).preimage (quotientEquivProdOfLE h).injective.injOn

theorem ncard_quotientMapOfLE_preimage (s : Set (G ⧸ B)) :
    (quotientMapOfLE h ⁻¹' s).ncard = s.ncard * A.relIndex B := by
  rw [quotientMapOfLE_preimage, ncard_preimage_of_injective_subset_range
    (quotientEquivProdOfLE h).injective (by simp), ncard_prod, ncard_univ]
  rfl

end Subgroup
