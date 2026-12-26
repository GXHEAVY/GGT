/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RestrictedWreath
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Basic

/-!
# Multiplying the lamp values

**Source.** Mercier, [definition on p. 6](https://arxiv.org/pdf/1610.07868#page=6),
describes multiplication by translating one configuration and multiplying
pointwise. For abelian lamps the product of all lamp values is invariant under
translation. It gives a homomorphism detecting some elements without proper roots.
-/

@[expose] public section

namespace RestrictedWreath

open Function Multiplicative

variable (D Q : Type*) [CommGroup D] [Group Q]

/-- Multiply the finitely many nonidentity lamp values, ignoring the cursor. -/
noncomputable def lampProduct : RestrictedWreath D Q →* D where
  toFun x := ∏ᶠ q, x.val.left q
  map_one' := by simp
  map_mul' x y := by
    let e := Equiv.mulLeft x.val.right⁻¹
    have hx : HasFiniteMulSupport x.val.left := x.property
    have hy : HasFiniteMulSupport (fun q ↦ y.val.left (e q)) :=
      (show (mulSupport y.val.left).Finite from y.property).preimage e.injective.injOn
    rw [← finprod_comp_equiv e (f := y.val.left), ← finprod_mul_distrib hx hy]
    rfl

@[simp] theorem lampProduct_move (q : Q) : lampProduct D Q (move D Q q) = 1 := by
  simp [lampProduct]

@[simp] theorem lampProduct_lamp (q : Q) (d : D) : lampProduct D Q (lamp D Q q d) = d := by
  classical
  change (∏ᶠ j, (lamp D Q q d).val.left j) = d
  rw [finprod_eq_single _ q (fun j hj ↦ by simp [hj])]
  simp

variable {Q}

/-- A signed total of one cannot come from a proper positive power. -/
theorem pow_ne_of_lampProduct_unitStep {x : RestrictedWreath (Multiplicative ℤ) Q}
    (hx : lampProduct _ _ x = ofAdd 1) {m : ℕ} (hm : 1 < m)
    (y : RestrictedWreath (Multiplicative ℤ) Q) :
    y ^ m ≠ x := by
  intro he
  rw [← he, map_pow] at hx
  have h := congrArg toAdd hx
  rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd] at h
  have hn := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at hn
  have hd : m ∣ 1 := ⟨_, hn.symm⟩
  exact hm.ne' (Nat.dvd_one.mp hd)

end RestrictedWreath
