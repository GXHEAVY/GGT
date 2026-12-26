/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WordComparison
public import GGT.BassSerre.ProductAmenability
public import Mathlib.Data.ZMod.Basic

/-!
# Quasi-isometric factors with different free products

**Source.** Clara Löh and M. Uschold,
[sheet 7, exercise 1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=220).
Keep one cyclic factor of order two and change the other from order two to
order three. All factors are finite. Only the first product is amenable.
-/

open Group Monoid.Coprod MulAction

public section

namespace FreeProductExercise

abbrev C (n : ℕ) := Multiplicative (ZMod n)

theorem counterexample :
    FG (C 2) ∧ FG (C 3) ∧ QuasiIsometric (C 2) (C 2) ∧ QuasiIsometric (C 2) (C 3) ∧
    ¬ QuasiIsometric (C 2 ∗ C 2) (C 2 ∗ C 3) := by
  refine ⟨inferInstance, inferInstance, .refl _, ?_, ?_⟩
  · obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG (C 2))
    obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG (C 3))
    exact (P.quasiIsometric_iff Q).mpr ⟨_, P.isQuasiIsometry_of_finite Q (fun _ ↦ 1)⟩
  · rintro ⟨_, _, P, Q, _, hf⟩
    have h := hf.amenable_iff
    rw [BassSerre.FreeProduct.amenable_iff, BassSerre.FreeProduct.amenable_iff] at h
    change (Nat.card (ZMod 2) = 2 ∧ Nat.card (ZMod 2) = 2) ↔
      (Nat.card (ZMod 2) = 2 ∧ Nat.card (ZMod 3) = 2) at h
    simp at h

end FreeProductExercise
