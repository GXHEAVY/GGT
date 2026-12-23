/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.Bilipschitz
import GGT.Examples.IntegerDilation
import GGT.FreeGroup.Nonamenable

/-!
# When can an inclusion of finite index be moved onto the whole group?

**Source.** Kevin Whyte, [Theorem 2 and discussion](https://arxiv.org/pdf/math/9704202#page=2).
Compare a free group included in its product with a finite group with the
index-two embedding of the integers.
-/

open FreeGroup

example {H ι κ : Type*} [Group H] [Finite H] [Finite ι] [Finite κ]
    (P : Group.Generators (FreeGroup (Fin 2)) ι)
    (Q : Group.Generators (FreeGroup (Fin 2) × H) κ) :
    ∃ (e : FreeGroup (Fin 2) ≃ FreeGroup (Fin 2) × H) (r : ℕ),
      P.IsBilipschitz Q e ∧ ∀ x, Q.wordLength ((x, 1)⁻¹ * e x) ≤ r := by
  let i := MonoidHom.inl (FreeGroup (Fin 2)) H
  have hi : i.range = (MonoidHom.snd (FreeGroup (Fin 2)) H).ker := by
    ext ⟨x, y⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    simp [i, eq_comm]
  have : i.range.FiniteIndex := by rw [hi]; infer_instance
  exact P.exists_bilipschitz_of_finiteIndex Q i (fun _ _ h ↦ congrArg Prod.fst h)
    (not_hasInvariantProbability (Fin 2))

example : Metric.QuasiIsometry (fun n : ℤ ↦ 2 * n) ∧
    ∀ (e : ℤ ≃ ℤ) (r : ℝ), ∃ n, r < dist (2 * n) (e n) := by
  refine ⟨Int.quasiIsometry_two_mul, fun e r ↦ ?_⟩
  simpa only [not_forall, not_le] using Int.not_bounded_dist_two_mul e r
