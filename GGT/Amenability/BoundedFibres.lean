/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.QuasiIsometry
public import GGT.Metric.BoundedFibres

/-!
# Recognising nonamenability by the sizes of fibres

**Source.** F. M. Schneider, [proof of Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5).
A finite generating family supplies uniform bounds on word balls. We translate
bounded displacement into a word length estimate.
-/

public section

namespace Group.Generators

open MulAction

variable {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)

/-- Each point chooses its own move. This map is not required to be a homomorphism. -/
theorem not_amenable_iff_card_fibre {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasInvariantProbability G G ↔ ∃ (r : ℕ) (f : G → G), ∀ x,
      f x ≠ x ∧ P.wordLength (x⁻¹ * f x) ≤ r ∧ Nat.card {y // f y = x} = d := by
  let := P.normedGroup
  have he := Metric.hasDoublingCondition_iff_card_fibre P.uniformlyLocallyFinite hd
  have hw (f : G → G) (x : G) (r : ℕ) : dist x (f x) ≤ r ↔ P.wordLength (x⁻¹ * f x) ≤ r :=
    Nat.cast_le
  simpa only [hw] using P.not_amenable_iff_metric_doubling.trans he

end Group.Generators
