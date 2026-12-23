/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.FreeProductMetric
public import GGT.BassSerre.ProductAmenability
public import GGT.FreeGroup.Nonamenable
public import Mathlib.Data.ZMod.Basic

/-!
# Testing replacement of a free factor

**Source.** Kevin Whyte, [corollary to Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
Compare the finite extension of a free group with changing the order of a finite factor.
-/

@[expose] public section

namespace FreeFactorChecks

open Monoid.Coprod

abbrev F := FreeGroup (Fin 2)
abbrev C (n : ℕ) := Multiplicative (ZMod n)

example {B H ι κ μ : Type*} [Group B] [Group H] [Finite H] [Finite ι] [Finite μ]
    (P : Group.Generators F ι) (Q : Group.Generators B κ)
    (R : Group.Generators (F × H) μ) :
    ∃ u : F ∗ B ≃ (F × H) ∗ B, (P.coprod Q).IsQuasiIsometry (R.coprod Q) u := by
  let i := MonoidHom.inl F H
  have hi : i.range = (MonoidHom.snd F H).ker := by
    ext ⟨x, y⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    simp [i, eq_comm]
  have : i.range.FiniteIndex := by rw [hi]; infer_instance
  have hf := P.isQuasiIsometry_of_finiteIndex R i (fun _ _ h ↦ congrArg Prod.fst h)
  exact (hf.coprod (FreeGroup.not_hasInvariantProbability (Fin 2)) Q).2.2

example {ι κ : Type*} [Finite ι] [Finite κ] (P : Group.Generators (C 2) ι)
    (Q : Group.Generators (C 3) κ) :
    (∃ f, P.IsQuasiIsometry Q f) ∧
      ¬ ∃ u, (P.coprod P).IsQuasiIsometry (Q.coprod P) u := by
  refine ⟨⟨fun _ ↦ 1, P.isQuasiIsometry_of_finite Q _⟩, ?_⟩
  rintro ⟨u, hu⟩
  have h := hu.amenable_iff
  rw [BassSerre.FreeProduct.amenable_iff, BassSerre.FreeProduct.amenable_iff] at h
  change (Nat.card (ZMod 2) = 2 ∧ Nat.card (ZMod 2) = 2) ↔
    (Nat.card (ZMod 3) = 2 ∧ Nat.card (ZMod 2) = 2) at h
  simp at h

end FreeFactorChecks
