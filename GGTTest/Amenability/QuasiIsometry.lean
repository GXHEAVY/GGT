/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.QuasiIsometry
import GGT.Examples.LayeredRay
import GGT.Examples.BaumslagSolitarAmenability

/-!
# Detecting a failure of quasi-isometry using amenability

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Proposition 38 and footnote 4](https://arxiv.org/pdf/1603.04212#page=22).
The second example shows why the uniformity clause matters for general spaces.
-/

open BaumslagSolitar

example {ι κ : Type*} [Finite ι] [Finite κ] (P : Group.Generators (BS 1 2) ι)
    (Q : Group.Generators (BS 2 3) κ) (f : BS 1 2 → BS 2 3) : ¬ P.IsQuasiIsometry Q f := by
  intro hf
  have h := hf.amenable_iff.mp ((amenable_iff 1 2).mpr (by decide))
  rw [amenable_iff] at h
  exact (by decide : ¬((2 : ℤ).natAbs = 1 ∨ (3 : ℤ).natAbs = 1)) h

open LayeredRay Metric

example : QuasiIsometry (List.length : Word → ℕ) ∧
    (∀ (x : Word) (r : ℕ), (closedBall x r).Finite) ∧
    HasDoublingCondition Word ∧ ¬ HasDoublingCondition ℕ :=
  ⟨length_quasiIsometry, LayeredRay.finite_closedBall, doubling, not_doubling_nat⟩
