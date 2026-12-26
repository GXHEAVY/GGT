/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.RestrictedWreath
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Acting on all lamps at once

**Source.** *Amenability 2*,
[Exercise 0.2](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1)
gives the restricted wreath product. We apply a homomorphism pointwise to the
lamp configuration. For abelian lamps, inversion preserves word length for
the usual combined generating family.
-/

@[expose] public section

namespace RestrictedWreath

open Function Group

variable {D E Q ι κ : Type*} [Group Q]

section Map

variable [Group D] [Group E] (f : D →* E)

/-- Apply the same homomorphism at every site and retain the cursor. -/
def mapLamp : RestrictedWreath D Q →* RestrictedWreath E Q where
  toFun x := ⟨⟨fun q ↦ f (x.val.left q), x.val.right⟩, by
    apply (show (mulSupport x.val.left).Finite from x.property).subset
    intro q h
    change f (x.val.left q) ≠ 1 at h
    exact fun he ↦ h ((congrArg f he).trans (map_one f))⟩
  map_one' := by
    apply Subtype.ext
    ext <;> simp
  map_mul' x y := by
    apply Subtype.ext
    ext <;> simp

@[simp] theorem mapLamp_left (x : RestrictedWreath D Q) (q : Q) :
    (mapLamp f x).val.left q = f (x.val.left q) := rfl

@[simp] theorem mapLamp_right (x : RestrictedWreath D Q) :
    (mapLamp f x).val.right = x.val.right := rfl

@[simp] theorem mapLamp_move (q : Q) :
    mapLamp f (move D Q q) = move E Q q := by
  apply Subtype.ext
  ext <;> simp

@[simp] theorem mapLamp_lamp (q : Q) (d : D) :
    mapLamp f (lamp D Q q d) = lamp E Q q (f d) := by
  classical
  apply Subtype.ext
  ext i
  · simp; split <;> simp
  · rfl

end Map

variable [CommGroup D]

/-- Raise each lamp to the given integer power. This leaves the cursor unchanged. -/
def scale (n : ℤ) : RestrictedWreath D Q →* RestrictedWreath D Q :=
  mapLamp (zpowGroupHom n)

@[simp] theorem scale_left (n : ℤ) (x : RestrictedWreath D Q) (q : Q) :
    (scale n x).val.left q = x.val.left q ^ n := rfl

@[simp] theorem scale_right (n : ℤ) (x : RestrictedWreath D Q) :
    (scale n x).val.right = x.val.right := rfl

@[simp] theorem scale_move (n : ℤ) (q : Q) :
    scale n (move D Q q) = move D Q q := mapLamp_move _ _

@[simp] theorem scale_lamp (n : ℤ) (q : Q) (d : D) :
    scale n (lamp D Q q d) = lamp D Q q (d ^ n) := mapLamp_lamp _ _ _

@[simp] theorem scale_neg_one_scale_neg_one (x : RestrictedWreath D Q) :
    scale (-1) (scale (-1) x) = x := by
  apply Subtype.ext
  ext <;> simp

/-- When the cursor returns to the origin, powering acts independently on all lamps. -/
theorem scale_eq_pow {x : RestrictedWreath D Q} (hx : x.val.right = 1) (n : ℕ) :
    scale (n : ℤ) x = x ^ n := by
  induction n with
  | zero =>
    apply Subtype.ext
    ext <;> simp [hx]
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply Subtype.ext
    ext <;> simp [hx, zpow_add]

variable (A : Generators D ι) (B : Generators Q κ)

private theorem wordLength_scale_neg_one_le (x : RestrictedWreath D Q) :
    (generators A B).wordLength (scale (-1) x) ≤ (generators A B).wordLength x := by
  have h (i : ι ⊕ κ) :
      (generators A B).wordLength (scale (-1) ((generators A B).val i)) ≤ 1 := by
    cases i with
    | inl i =>
      change (generators A B).wordLength (scale (-1) (lamp D Q 1 (A.val i))) ≤ 1
      rw [scale_lamp, zpow_neg_one, map_inv, (generators A B).wordLength_inv]
      simpa [generators] using (generators A B).wordLength_wordProd_le [(Sum.inl i, true)]
    | inr j =>
      change (generators A B).wordLength (scale (-1) (move D Q (B.val j))) ≤ 1
      rw [scale_move]
      simpa [generators] using (generators A B).wordLength_wordProd_le [(Sum.inr j, true)]
  simpa using (generators A B).wordLength_map_le (generators A B) (scale (-1)) h x

/-- Reversing the signs of all lamps preserves the combined word length. -/
theorem wordLength_scale_neg_one (x : RestrictedWreath D Q) :
    (generators A B).wordLength (scale (-1) x) = (generators A B).wordLength x :=
  le_antisymm (wordLength_scale_neg_one_le A B x) (by
    simpa using wordLength_scale_neg_one_le A B (scale (-1) x))

end RestrictedWreath
