/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampSpeed

/-!
# Exact lengths of powers of a stationary lamp configuration

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
give the switch-or-walk length formula. A positive power of a stationary configuration
has unchanged support for integer lamps. We recover the affine length formula by
deleting excess lamp adjustments.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative Group

variable {Q κ : Type*} [Group Q] (B : Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

/-- If each lamp of `x` lies between zero and the corresponding lamp of `y`,
and the endpoints agree, the travel cost cannot be larger for `x`. -/
theorem travelCost_mono (x y : RestrictedWreath D Q) (hp : x.val.right = y.val.right)
    (hs : ∀ q, (0 ≤ (x.val.left q).toAdd ∧ (x.val.left q).toAdd ≤ (y.val.left q).toAdd) ∨
      ((y.val.left q).toAdd ≤ (x.val.left q).toAdd ∧ (x.val.left q).toAdd ≤ 0)) :
    (P).wordLength x + lampMass y ≤ (P).wordLength y + lampMass x := by
  classical
  induction h : (P).wordLength y using Nat.strong_induction_on generalizing y with
  | ind m ih =>
    by_cases he : ∀ q, (x.val.left q).toAdd = (y.val.left q).toAdd
    · have heq : x = y := Subtype.ext (RegularWreathProduct.ext
        (funext fun q ↦ toAdd.injective (he q)) hp)
      rw [heq, h]
    push Not at he
    obtain ⟨q, hq⟩ := he
    have hsign := hs q
    let b : Bool := decide (0 < (y.val.left q).toAdd)
    let d : D := if b then ofAdd (-1) else ofAdd 1
    let z := lamp D Q q d * y
    have hb : if b then 0 < (y.val.left q).toAdd else (y.val.left q).toAdd < 0 := by
      simp only [b, decide_eq_true_eq]
      split <;> omega
    have hl : (P).wordLength z + 1 ≤ (P).wordLength y :=
      wordLength_delete_lamp B b q y hb
    have hz : lampMass z + 1 = lampMass y := by
      have he := lampMass_lamp_mul q d y
      have hn : (d * y.val.left q).toAdd.natAbs + 1 = (y.val.left q).toAdd.natAbs := by
        simp only [d, b, decide_eq_true_eq]
        split <;> simp <;> omega
      unfold z
      omega
    have hp' : x.val.right = z.val.right := by simp [z, hp]
    have hs' : ∀ j, (0 ≤ (x.val.left j).toAdd ∧ (x.val.left j).toAdd ≤ (z.val.left j).toAdd) ∨
        ((z.val.left j).toAdd ≤ (x.val.left j).toAdd ∧ (x.val.left j).toAdd ≤ 0) := by
      intro j
      by_cases hne : j = q
      · subst j
        simp only [z, d, b, decide_eq_true_eq]
        split <;> simp <;> omega
      · simpa [z, hne] using hs j
    have hm := ih ((P).wordLength z) (by omega) z hp' hs' rfl
    omega

/-- Dilation increases lamp cost exactly and does not change the route cost. -/
theorem wordLength_scale_succ (x : RestrictedWreath D Q) (n : ℕ) :
    (P).wordLength (scale ((n + 1 : ℕ) : ℤ) x) = (P).wordLength x + n * lampMass x := by
  have hl := travelCost_mono B x (scale ((n + 1 : ℕ) : ℤ) x) rfl (fun q ↦ by
    rw [scale_left, zpow_natCast, toAdd_pow, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rcases le_total 0 (x.val.left q).toAdd with h | h
    · exact Or.inl ⟨h, le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) h)⟩
    · exact Or.inr ⟨add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) h), h⟩)
  have hu := wordLength_scale_le B (n + 1) x
  rw [lampMass_scale, Int.natAbs_natCast, Nat.succ_mul] at hl
  rw [Nat.succ_mul] at hu
  omega

/-- For every positive power of a stationary configuration, only the adjustments repeat. -/
theorem wordLength_pow_succ (x : RestrictedWreath D Q) (hx : x.val.right = 1) (n : ℕ) :
    (P).wordLength (x ^ (n + 1)) = (P).wordLength x + n * lampMass x := by
  rw [← scale_eq_pow hx, wordLength_scale_succ]

/-- In particular the first difference of positive-power lengths gives the speed. -/
theorem stableWordLength_eq_difference (x : RestrictedWreath D Q) (hx : x.val.right = 1)
    (n : ℕ) :
    (P).stableWordLength x =
      ((P).wordLength (x ^ (n + 2)) : ℝ) - (P).wordLength (x ^ (n + 1)) := by
  rw [stableWordLength_eq_lampMass B x hx, wordLength_pow_succ B x hx (n + 1),
    wordLength_pow_succ B x hx n, Nat.succ_mul]
  simp [← add_assoc]

end RestrictedWreath
