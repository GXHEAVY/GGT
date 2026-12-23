/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.FreeGroup.Growth
public import GGT.Growth.QuasiIsometry

/-!
# A growth obstruction for free groups

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.2.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141).
The exponential lower bound rules out quasi-isometric embeddings into groups
of subexponential growth.
-/

public section

namespace FreeGroup

variable {α ι : Type*} [Finite α] [Finite ι]

theorem two_pow_le_wordGrowth (h : 2 ≤ Nat.card α) (r : ℕ) :
    2 ^ r ≤ (standardGenerators α).wordGrowth r := by
  cases r with
  | zero => exact (standardGenerators α).wordGrowth_pos 0
  | succ n =>
    rw [Group.Generators.wordGrowth_succ, ncard_wordSphere_succ, pow_succ', Nat.add_comm]
    exact Nat.le_add_right_of_le
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))

theorem not_subexponential (h : 2 ≤ Nat.card α)
    (P : Group.Generators (FreeGroup α) ι) : ¬ HasSubexponentialGrowth P.wordGrowth := by
  intro hp
  have hs := (P.subexponential_iff_of_quasiIsometry _ (P.isQuasiIsometry_id
    (standardGenerators α))).mp hp
  obtain ⟨r, hr⟩ := (HasSubexponentialGrowth.iff_eventually_lt_pow.mp hs 2 (by norm_num)).exists
  exact (not_lt_of_ge (two_pow_le_wordGrowth h r)) (by exact_mod_cast hr)

theorem no_quasiIsometricEmbedding_of_subexponential {H κ : Type*} [Group H] [Finite κ]
    (h : 2 ≤ Nat.card α) (P : Group.Generators (FreeGroup α) ι)
    (Q : Group.Generators H κ) (hq : HasSubexponentialGrowth Q.wordGrowth) :
    ¬ ∃ f, P.IsQuasiIsometricEmbedding Q f := by
  rintro ⟨f, hf⟩
  exact not_subexponential h P ((P.growthLE_of_quasiIsometricEmbedding Q hf).subexponential
    Q.wordGrowth_mono Q.wordGrowth_pos hq)

end FreeGroup
