/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Bilipschitz
public import GGT.Metric.FreeProduct
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Replacing a nonamenable free factor up to quasi-isometry

**Source.** Kevin Whyte, [corollary to Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
The metric construction allows simultaneous bi-Lipschitz changes of both factors.
Only the last step uses finite generation and nonamenability.
-/

public section

namespace Group.Generators

open Monoid.Coprod MulAction

variable {A B C D ι κ μ ν : Type*} [Group A] [Group B] [Group C] [Group D]
  {P : Generators A ι} {Q : Generators B κ} {R : Generators C μ} {S : Generators D ν}
  {e : A ≃ C} {d : B ≃ D}

theorem IsBilipschitz.isQuasiIsometry (h : P.IsBilipschitz R e) :
    P.IsQuasiIsometry R e := by
  obtain ⟨K, hk, h⟩ := h
  exact P.isQuasiIsometry_of_bounds R e (R := 0) hk (by simpa using h)
    (fun y ↦ ⟨e.symm y, by simp⟩)

/-- Translating the target fixes the basepoint without changing distances. -/
theorem IsBilipschitz.pointed (h : P.IsBilipschitz R e) :
    ∃ u : A ≃ C, u 1 = 1 ∧ P.IsBilipschitz R u := by
  obtain ⟨K, hk, h⟩ := h
  refine ⟨e.trans (Equiv.mulLeft (e 1)⁻¹), by simp, K, hk, fun x y ↦ ?_⟩
  simpa [mul_assoc] using h x y

theorem IsBilipschitz.transportEquiv (h : P.IsBilipschitz R e) (k : Q.IsBilipschitz S d)
    (he : e 1 = 1) (hd : d 1 = 1) :
    (P.coprod Q).IsBilipschitz (R.coprod S) (Monoid.Coprod.transportEquiv e d he hd) := by
  obtain ⟨K, hk, h⟩ := h
  obtain ⟨L, _, k⟩ := k
  have hi (x y : C) : P.wordLength ((e.symm x)⁻¹ * e.symm y) ≤ K * R.wordLength (x⁻¹ * y) := by
    simpa using (h (e.symm x) (e.symm y)).2
  have ki (x y : D) : Q.wordLength ((d.symm x)⁻¹ * d.symm y) ≤ L * S.wordLength (x⁻¹ * y) := by
    simpa using (k (d.symm x) (d.symm y)).2
  refine ⟨max K L, hk.trans_le (le_max_left _ _), fun x y ↦ ⟨?_, ?_⟩⟩
  · exact P.wordLength_transport_le Q R S (f := e) (g := d) (K := K) (L := L)
      (fun a b ↦ (h a b).1) (fun a b ↦ (k a b).1) x y
  · have hl := R.wordLength_transport_le S P Q hi ki (transport e d x) (transport e d y)
    rw [transport_leftInverse e d he hd x, transport_leftInverse e d he hd y] at hl
    exact hl

/-- Arbitrary bi-Lipschitz bijections suffice. We may first translate each target. -/
theorem IsBilipschitz.exists_coprod (h : P.IsBilipschitz R e) (k : Q.IsBilipschitz S d) :
    ∃ u : A ∗ B ≃ C ∗ D, u 1 = 1 ∧ (P.coprod Q).IsBilipschitz (R.coprod S) u := by
  obtain ⟨e', he', h'⟩ := h.pointed
  obtain ⟨d', hd', k'⟩ := k.pointed
  exact ⟨_, transport_one e' d', h'.transportEquiv k' he' hd'⟩

/-- Whyte's corollary. The unchanged factor needs no amenability hypothesis. -/
theorem IsQuasiIsometry.exists_bilipschitz_coprod [Finite ι] [Finite μ]
    {f : A → C} (hf : P.IsQuasiIsometry R f) (ha : ¬ HasInvariantProbability A A)
    (Q : Generators B κ) :
    ∃ u : A ∗ B ≃ C ∗ B, u 1 = 1 ∧ (P.coprod Q).IsBilipschitz (R.coprod Q) u := by
  obtain ⟨e, _, he, _⟩ := hf.exists_bilipschitz_near ha
  have hq : Q.IsBilipschitz Q (Equiv.refl B) := ⟨1, Nat.one_pos, by simp⟩
  exact he.exists_coprod hq

/-- Both free products remain nonamenable and are quasi-isometric. -/
theorem IsQuasiIsometry.coprod [Finite ι] [Finite μ] {f : A → C}
    (hf : P.IsQuasiIsometry R f) (ha : ¬ HasInvariantProbability A A)
    (Q : Generators B κ) :
    ¬ HasInvariantProbability (A ∗ B) (A ∗ B) ∧
    ¬ HasInvariantProbability (C ∗ B) (C ∗ B) ∧
    ∃ u : A ∗ B ≃ C ∗ B, (P.coprod Q).IsQuasiIsometry (R.coprod Q) u := by
  obtain ⟨u, _, hu⟩ := hf.exists_bilipschitz_coprod ha Q
  exact ⟨fun h ↦ ha (h.of_injective inl inl_injective),
    fun h ↦ ha (hf.amenable_iff.mpr (h.of_injective inl inl_injective)), u, hu.isQuasiIsometry⟩

end Group.Generators
