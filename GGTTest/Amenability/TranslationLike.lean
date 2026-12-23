/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.TranslationLike
import GGT.Examples.LayeredRay
import GGT.Examples.BaumslagSolitarAmenability

/-!
# Free actions of bounded displacement

**Source.** F. M. Schneider, [Corollary 2.3](https://arxiv.org/pdf/1702.07955#page=6).
We test rank three, the obstruction on a ray, and the nonemptiness condition
needed for an embedding of groups.
-/

open BaumslagSolitar Metric

example {ι : Type*} [Finite ι] (P : Group.Generators (BS 2 3) ι) :
    ∃ ρ : FreeGroup (Fin 3) →* Equiv.Perm (BS 2 3),
      (∀ x, Function.Injective (fun g ↦ ρ g x)) ∧
        ∀ g, ∃ r : ℕ, ∀ x, P.wordLength (x⁻¹ * ρ g x) ≤ r := by
  rw [← P.not_amenable_iff_translationLike (Fin 3), amenable_iff]
  decide

example : ¬ ∃ ρ : FreeGroup (Fin 2) →* Equiv.Perm ℕ, TranslationLike ρ := by
  rw [← hasDoublingCondition_iff_translationLike LayeredRay.uniformlyLocallyFinite_nat]
  exact LayeredRay.not_doubling_nat

example (X : Type*) [PseudoMetricSpace X] [IsEmpty X] :
    (∃ ρ : FreeGroup (Fin 2) →* Equiv.Perm X, TranslationLike ρ) ∧
    ¬ ∃ φ : FreeGroup (Fin 2) →* wobblingGroup X, Function.Injective φ := by
  refine ⟨⟨1, fun x ↦ isEmptyElim x, fun _ ↦ ⟨0, fun x ↦ isEmptyElim x⟩⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have he : φ (FreeGroup.of 0) = φ (FreeGroup.of 1) := by
    apply Subtype.ext
    exact Equiv.ext fun x ↦ isEmptyElim x
  exact (by decide : (0 : Fin 2) ≠ 1) (FreeGroup.of_injective (hφ he))
