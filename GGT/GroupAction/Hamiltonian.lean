/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DoubleRay

/-!
# Cayley graphs with Hamiltonian double rays

**Source.** Brandon Seward, [Corollary 3.2](https://arxiv.org/pdf/1104.1231#page=8).
A positive power of a Cayley graph is again a Cayley graph, using a word ball
as generating set. The Hamiltonian double ray may need this change of generators.
-/

public section

namespace Group.Generators

open SimpleGraph Metric Set

variable {G ι : Type*} [Group G] (P : Generators G ι)

theorem stepGraph_mulCayley (r : ℕ) :
    (mulCayley (range P.val)).stepGraph r = mulCayley {g | P.wordLength g ≤ r} := by
  ext x y
  rw [mulCayley_adj]
  change (x ≠ y ∧ _ ∧ (mulCayley (range P.val)).dist x y ≤ r) ↔
    x ≠ y ∧ (P.wordLength (x⁻¹ * y) ≤ r ∨ P.wordLength (y⁻¹ * x) ≤ r)
  have h : P.wordLength (y⁻¹ * x) = P.wordLength (x⁻¹ * y) := by
    simpa using P.wordLength_inv (x⁻¹ * y)
  rw [P.mulCayley_dist, h, or_self, and_iff_right (P.mulCayley_connected x y)]

theorem hasTransitiveIntAction_iff_steps :
    let := P.normedGroup
    HasTransitiveIntAction G ↔ ∃ (e : ℤ ≃ G) (r : ℕ),
      ∀ n, P.wordLength ((e n)⁻¹ * e (n + 1)) ≤ r := by
  let := P.normedGroup
  have hw (x y : G) (r : ℕ) : Dist.dist x y ≤ r ↔ P.wordLength (x⁻¹ * y) ≤ r := Nat.cast_le
  simpa only [HasBoundedEnumeration, hw] using (Metric.hasTransitiveIntAction_iff (X := G))

/-- The original generating family supplies the word metric on the left.
The finite generating set on the right can be different. -/
theorem hasTransitiveIntAction_iff_cayley [Finite ι] :
    let := P.normedGroup
    HasTransitiveIntAction G ↔ ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (mulCayley S).HasHamiltonianDoubleRay := by
  let := P.normedGroup
  refine P.hasTransitiveIntAction_iff_steps.trans ⟨?_, ?_⟩
  · rintro ⟨e, r, he⟩
    refine ⟨_, P.finite_wordBall (r + 1), ?_, e, fun n ↦ ?_⟩
    · apply top_unique
      rw [← P.closure_eq_top]
      apply Subgroup.closure_mono
      rintro _ ⟨i, rfl⟩
      have h : P.wordLength (P.val i) ≤ 1 := by
        simpa using P.wordLength_wordProd_le [(i, true)]
      exact h.trans (Nat.succ_pos r)
    · rw [← P.stepGraph_mulCayley]
      refine ⟨e.injective.ne (by omega), P.mulCayley_connected _ _, ?_⟩
      rw [P.mulCayley_dist]
      exact Nat.le_succ_of_le (he n)
  · rintro ⟨S, hs, _, e, he⟩
    obtain ⟨r, hr⟩ := (hs.image P.wordLength).bddAbove
    refine ⟨e, r, fun n ↦ ?_⟩
    rcases ((mulCayley_adj _ _ _).mp (he n)).2 with h | h
    · exact hr (mem_image_of_mem _ h)
    · rw [← P.wordLength_inv, mul_inv_rev, inv_inv]
      exact hr (mem_image_of_mem _ h)

end Group.Generators
