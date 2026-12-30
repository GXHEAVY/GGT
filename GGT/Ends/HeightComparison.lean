/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.HeightMap

/-!
# Comparing height and width after accounting for commensurator index

**Source.** Abbott and Martínez-Pedroza,
[Lemmas 5.5–5.6](https://arxiv.org/pdf/2404.16628#page=22),
pass to a refinement. We combine exact finite-index scaling with the
comparison of common stabilisers for finite nonempty families.
-/

@[expose] public section

open Set Subgroup Subgroup.Commensurable

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}
    (e : (G ⧸ A) ≃ (H ⧸ B))
    (he : ∀ s : Set (G ⧸ A), s.Finite → s.Nonempty →
      (Infinite (fixingSubgroup G s) ↔ Infinite (fixingSubgroup H (e '' s))))
    {n : ℕ}

include he

theorem HeightLE.of_coset_equiv (hb : B.HeightLE n) : A.HeightLE n := by
  intro s hs hi
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  rw [← ncard_image_of_injective s e.injective]
  exact hb _ (hs.image _) ((he s hs hn).mp hi)

theorem WidthLE.of_coset_equiv (hb : B.WidthLE n) : A.WidthLE n := by
  intro s hs hi
  rw [← ncard_image_of_injective s e.injective]
  apply hb _ (hs.image _)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h := (he {x, y} ((finite_singleton y).insert x) (by simp)).mp (hi x hx y hy)
  simpa only [image_insert_eq, image_singleton] using h

theorem height_width_iff_of_coset_equiv :
    (A.HeightLE n ↔ B.HeightLE n) ∧ (A.WidthLE n ↔ B.WidthLE n) := by
  have hrev (s : Set (H ⧸ B)) (hs : s.Finite) (hn : s.Nonempty) :
      Infinite (fixingSubgroup H s) ↔ Infinite (fixingSubgroup G (e.symm '' s)) := by
    simpa only [image_image, Equiv.apply_symm_apply, image_id'] using
      (he _ (hs.image e.symm) (hn.image e.symm)).symm
  exact ⟨⟨HeightLE.of_coset_equiv e.symm hrev, HeightLE.of_coset_equiv e he⟩,
    ⟨WidthLE.of_coset_equiv e.symm hrev, WidthLE.of_coset_equiv e he⟩⟩

end Subgroup

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    [Finite ι] [Finite κ] {A : Subgroup G} {B : Subgroup H}
    [A.IsFiniteRelIndex (commensurator A)] [B.IsFiniteRelIndex (commensurator B)]
    {f : G → H}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ u, Q.MatchesCosets f A B x u)
    (hr : ∀ u, ∃ x, Q.MatchesCosets f A B x u)

include hf hl hr

theorem height_width_commensurator_iff (n : ℕ) :
    ((commensurator A).HeightLE n ↔ (commensurator B).HeightLE n) ∧
    ((commensurator A).WidthLE n ↔ (commensurator B).WidthLE n) := by
  obtain ⟨e, _, he⟩ := P.exists_commensurator_intersection_equiv Q hf hl hr
  exact height_width_iff_of_coset_equiv e he

theorem height_width_iff_of_matches (n : ℕ) :
    (A.HeightLE (n * A.relIndex (commensurator A)) ↔
      B.HeightLE (n * B.relIndex (commensurator B))) ∧
    (A.WidthLE (n * A.relIndex (commensurator A)) ↔
      B.WidthLE (n * B.relIndex (commensurator B))) := by
  rw [heightLE_iff_div A.le_commensurator, heightLE_iff_div B.le_commensurator,
    widthLE_iff_div A.le_commensurator, widthLE_iff_div B.le_commensurator,
    Nat.mul_div_cancel _ (relIndex_pos (H := A)), Nat.mul_div_cancel _ (relIndex_pos (H := B))]
  exact P.height_width_commensurator_iff Q hf hl hr n

end Group.Generators
