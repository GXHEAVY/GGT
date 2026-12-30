/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.GroupAction.FiniteLifts
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Height and width under finite index

**Sources.**
[Hruska and Wise, Definition 4.1](https://msp.org/gt/2009/13-4/gt-v13-n4-p03-s.pdf#page=16),
use left cosets and test every pair for width. Compare the counting argument
in Abbott and Martínez-Pedroza, [Lemma 5.5](https://arxiv.org/pdf/2404.16628#page=22).
For a nested pair in one ambient group we can count all lifts exactly.
-/

@[expose] public section

open Set MulAction
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] (A : Subgroup G)

/-- Every finite family of cosets with infinite common stabiliser has at most n members. -/
def HeightLE (n : ℕ) : Prop :=
  ∀ s : Set (G ⧸ A), s.Finite → Infinite (fixingSubgroup G s) → s.ncard ≤ n

/-- Test every pair, including the diagonal, so finite subgroups have width zero. -/
def WidthLE (n : ℕ) : Prop :=
  ∀ s : Set (G ⧸ A), s.Finite →
    (∀ x ∈ s, ∀ y ∈ s, Infinite (fixingSubgroup G ({x, y} : Set (G ⧸ A)))) → s.ncard ≤ n

variable {A} {B : Subgroup G} {n : ℕ}

theorem WidthLE.heightLE (h : A.WidthLE n) : A.HeightLE n := by
  intro s hs hi
  apply h s hs
  intro x hx y hy
  have hxy : ({x, y} : Set (G ⧸ A)) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  exact Infinite.of_injective _ (inclusion_injective (fixingSubgroup_antitone G (G ⧸ A) hxy))

theorem stabilizer_coset (A : Subgroup G) (x : G) :
    stabilizer G (x : G ⧸ A) = MulAut.conj x • A := by
  change stabilizer G (x : G ⧸ A) = A.map (MulAut.conj x).toMonoidHom
  simpa only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, stabilizer_quotient]
    using stabilizer_smul_eq_stabilizer_map_conj x ((1 : G) : G ⧸ A)

theorem widthLE_of_finite (A : Subgroup G) [Finite A] : A.WidthLE n := by
  intro s hs h
  rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hi := h _ hx _ hx
  have hl : fixingSubgroup G ({(g : G ⧸ A), ↑g} : Set (G ⧸ A)) ≤ stabilizer G (g : G ⧸ A) :=
    fun _ hk ↦ mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff G).mp hk _ (by simp))
  have he := Infinite.of_injective _ (inclusion_injective hl)
  rw [stabilizer_coset] at he
  have := (equivSMul (MulAut.conj g) A).toEquiv.infinite_iff.mpr he
  exact False.elim (_root_.not_finite A)

theorem heightLE_of_normal_iff (A : Subgroup G) [A.Normal] [Infinite A] :
    A.HeightLE n ↔ A.FiniteIndex ∧ A.index ≤ n := by
  have hi (s : Set (G ⧸ A)) : Infinite (fixingSubgroup G s) := by
    have hl : A ≤ fixingSubgroup G s := by
      intro g hg
      apply (mem_fixingSubgroup_iff G).mpr
      intro x _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← mem_stabilizer_iff, stabilizer_coset, Normal.conj_smul_eq_self]
      exact hg
    exact Infinite.of_injective _ (inclusion_injective hl)
  constructor
  · intro h
    have hf : (univ : Set (G ⧸ A)).Finite := by
      by_contra he
      obtain ⟨s, _, hs, e⟩ := Set.Infinite.exists_subset_ncard_eq he (n + 1)
      exact Nat.not_succ_le_self _ (e ▸ h s hs (hi s))
    exact ⟨finiteIndex_iff_finite_quotient.mpr (finite_univ_iff.mp hf), by
      simpa [index] using h _ hf (hi _)⟩
  rintro ⟨_, hn⟩ s hs _
  exact (ncard_le_card s).trans hn

theorem widthLE_of_normal_iff (A : Subgroup G) [A.Normal] [Infinite A] :
    A.WidthLE n ↔ A.FiniteIndex ∧ A.index ≤ n := by
  refine ⟨fun h ↦ (A.heightLE_of_normal_iff).mp h.heightLE, ?_⟩
  rintro ⟨_, hn⟩ s hs _
  exact (ncard_le_card s).trans hn

variable (h : A ≤ B) [A.IsFiniteRelIndex B]

theorem infinite_fixing_quotientMap_iff {s : Set (G ⧸ A)} (hs : s.Finite) :
    Infinite (fixingSubgroup G (quotientMapOfLE h '' s)) ↔ Infinite (fixingSubgroup G s) :=
  infinite_fixingSubgroup_image_iff G _ (quotientMapOfLE_smul h) hs
    (finite_quotientMapOfLE_preimage h (hs.image _))

theorem infinite_pairs_quotientMap_iff {s : Set (G ⧸ A)} :
    (∀ x ∈ quotientMapOfLE h '' s, ∀ y ∈ quotientMapOfLE h '' s,
      Infinite (fixingSubgroup G ({x, y} : Set (G ⧸ B)))) ↔
    (∀ x ∈ s, ∀ y ∈ s, Infinite (fixingSubgroup G ({x, y} : Set (G ⧸ A)))) := by
  have hp (x y : G ⧸ A) := infinite_fixing_quotientMap_iff h
    (show ({x, y} : Set (G ⧸ A)).Finite from (finite_singleton y).insert x)
  simp only [image_insert_eq, image_singleton] at hp
  constructor
  · exact fun H x hx y hy ↦ (hp x y).mp (H _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))
  intro H
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hp x y).mpr (H x hx y hy)

include h in
private theorem bound_quotientMap_iff (P : Set (G ⧸ A) → Prop) (Q : Set (G ⧸ B) → Prop)
    (he : ∀ s, s.Finite → (Q (quotientMapOfLE h '' s) ↔ P s)) :
    (∀ s, s.Finite → P s → s.ncard ≤ n) ↔ (∀ t, t.Finite → Q t → t.ncard ≤ n / A.relIndex B) := by
  have hd : 0 < A.relIndex B := relIndex_pos
  constructor
  · intro hp t ht hq
    have hs := finite_quotientMapOfLE_preimage h ht
    rw [Nat.le_div_iff_mul_le hd, ← ncard_quotientMapOfLE_preimage h]
    apply hp _ hs
    rw [← he _ hs, image_preimage_eq _ (quotientMapOfLE_surjective h)]
    exact hq
  intro hq s hs hp
  have hb := hq _ (hs.image _) ((he s hs).mpr hp)
  apply (ncard_le_ncard (subset_preimage_image (quotientMapOfLE h) s)
    (finite_quotientMapOfLE_preimage h (hs.image _))).trans
  rw [ncard_quotientMapOfLE_preimage]
  exact (Nat.le_div_iff_mul_le hd).mp hb

include h in
theorem heightLE_iff_div : A.HeightLE n ↔ B.HeightLE (n / A.relIndex B) :=
  bound_quotientMap_iff h _ _ (fun _ hs ↦ infinite_fixing_quotientMap_iff h hs)

include h in
theorem widthLE_iff_div : A.WidthLE n ↔ B.WidthLE (n / A.relIndex B) :=
  bound_quotientMap_iff h _ _ (fun _ _ ↦ infinite_pairs_quotientMap_iff h)

end Subgroup
