/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.TranslationLike
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Translation-like integer actions and bounded-step enumerations

**Source.** Brandon Seward, [Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7).
We use the multiplicative type tag on the acting group and ordinary integers
for an enumeration. The proof uses only the metric on the target.
-/

@[expose] public section

namespace Metric

open Multiplicative

variable {X : Type*} [PseudoMetricSpace X]

/-- A single orbit visits every point. Including the basepoint rules out the empty space. -/
def HasTransitiveIntAction (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ ρ : Multiplicative ℤ →* Equiv.Perm X, TranslationLike ρ ∧
    ∃ x : X, Function.Surjective (fun g ↦ ρ g x)

/-- A two-sided enumeration with a uniform upper bound on consecutive distances. -/
def HasBoundedEnumeration (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (e : ℤ ≃ X) (r : ℕ), ∀ n, dist (e n) (e (n + 1)) ≤ r

/-- Transport the shift on the integers to the enumerated points. -/
def integerShift (e : ℤ ≃ X) : Multiplicative ℤ →* Equiv.Perm X where
  toFun g :=
    { toFun := fun x ↦ e (e.symm x + g.toAdd)
      invFun := fun x ↦ e (e.symm x - g.toAdd)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  map_one' := by ext x; simp
  map_mul' := by
    intro g h
    ext x
    simp
    omega

omit [PseudoMetricSpace X] in
theorem integerShift_apply (e : ℤ ≃ X) (n : ℤ) (g : Multiplicative ℤ) :
    integerShift e g (e n) = e (n + g.toAdd) := by
  change e (e.symm (e n) + g.toAdd) = _
  rw [e.symm_apply_apply]

theorem translationLike_integerShift {e : ℤ ≃ X} {r : ℕ}
    (h : ∀ n, dist (e n) (e (n + 1)) ≤ r) : TranslationLike (integerShift e) := by
  constructor
  · intro x
    obtain ⟨n, rfl⟩ := e.surjective x
    intro a b he
    dsimp only at he
    rw [integerShift_apply, integerShift_apply] at he
    exact toAdd.injective (add_left_cancel (e.injective he))
  · have hu : integerShift e (ofAdd 1) ∈ wobblingGroup X := by
      refine ⟨r, fun x ↦ ?_⟩
      obtain ⟨n, rfl⟩ := e.surjective x
      rw [integerShift_apply]
      exact h n
    intro g
    obtain ⟨n, rfl⟩ := ofAdd.surjective g
    simpa [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul] using (wobblingGroup X).zpow_mem hu n

theorem hasTransitiveIntAction_iff :
    HasTransitiveIntAction X ↔ HasBoundedEnumeration X := by
  constructor
  · rintro ⟨ρ, hρ, x, hx⟩
    let e := ofAdd.trans (Equiv.ofBijective (fun g ↦ ρ g x) ⟨hρ.1 x, hx⟩)
    obtain ⟨r, hr⟩ := hρ.2 (ofAdd 1)
    refine ⟨e, r, fun n ↦ ?_⟩
    change dist (ρ (ofAdd n) x) (ρ (ofAdd (n + 1)) x) ≤ _
    rw [add_comm, ofAdd_add, map_mul, Equiv.Perm.mul_apply]
    exact hr _
  · rintro ⟨e, r, h⟩
    refine ⟨integerShift e, translationLike_integerShift h, e 0, fun y ↦ ?_⟩
    exact ⟨ofAdd (e.symm y), by simp [integerShift_apply]⟩

end Metric
