/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.HeightWidth
public import GGT.Ends.CosetMultiplicity

/-!
# Height bounds the index in the commensurator

**Source.** Abbott and Martínez-Pedroza,
[Lemma 5.4](https://arxiv.org/pdf/2404.16628#page=22).
For one infinite subgroup, every finite subset of its commensurability
class has infinite common stabiliser.
-/

@[expose] public section

open Set MulAction
open scoped Pointwise

namespace Subgroup

open Commensurable

variable {G : Type*} [Group G] {A : Subgroup G} {n : ℕ}

theorem infinite_fixing_of_commensurable [Infinite A] {s : Set (G ⧸ A)}
    (hs : s.Finite) (hc : s ⊆ A.commensurableCosets 1) :
    Infinite (fixingSubgroup G s) := by
  have h : (A ⊓ fixingSubgroup G s).Commensurable A := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa only [fixingSubgroup_empty, inf_top_eq] using Commensurable.refl A
    | @insert x s _ _ ih =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hg := (A.mem_commensurableCosets 1 g).mp (hc (mem_insert _ _))
      rw [inv_one, one_mul, commensurator_mem_iff] at hg
      have he : fixingSubgroup G (insert (↑g : G ⧸ A) s) =
          stabilizer G (g : G ⧸ A) ⊓ fixingSubgroup G s := by
        ext
        simp only [mem_fixingSubgroup_iff, forall_mem_insert, mem_inf, mem_stabilizer_iff]
      rw [he, stabilizer_coset, inf_left_comm]
      exact hg.inf_left (ih ((subset_insert _ _).trans hc))
  by_contra! hf
  have hfin : Finite ↥(A ⊓ fixingSubgroup G s) :=
    Finite.of_injective _ (inclusion_injective inf_le_right)
  have he := (Commensurable.bot_left_iff.mpr hfin).trans h
  exact @_root_.not_finite _ inferInstance (Commensurable.bot_left_iff.mp he)

theorem HeightLE.commensurator_index [Infinite A] (h : A.HeightLE n) :
    A.IsFiniteRelIndex (commensurator A) ∧ A.relIndex (commensurator A) ≤ n := by
  have hf : (A.commensurableCosets 1).Finite := by
    by_contra hi
    obtain ⟨s, hs, ht, he⟩ := Set.Infinite.exists_subset_ncard_eq hi (n + 1)
    have hn := h s ht (infinite_fixing_of_commensurable ht hs)
    exact Nat.not_succ_le_self _ (he ▸ hn)
  refine ⟨(A.finite_commensurableCosets_iff 1).mp hf, ?_⟩
  have hn := h _ hf (infinite_fixing_of_commensurable hf Set.Subset.rfl)
  exact (Nat.card_congr (A.commensurableCosetsEquiv 1)).le.trans hn

end Subgroup
