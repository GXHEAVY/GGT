/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampSpeed
public import GGT.Growth.LampVisit

/-!
# A lower bound from visiting one integer lamp

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate the costs of lamp values and a visiting walk. We bound the walk cost
by the distance via any one lit site, allowing an arbitrary cursor group.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

theorem lampCount_append (u v : List ((Unit ⊕ κ) × Bool)) :
    lampCount (u ++ v) = lampCount u + lampCount v := by
  induction u with
  | nil => simp [lampCount]
  | cons a u ih =>
    obtain ⟨i | i, b⟩ := a <;> simp [lampCount, ih, Nat.add_right_comm]

/-- Each letter is either an adjustment or one step of the projected cursor walk. -/
theorem lampCount_add_cursor_le (w : List ((Unit ⊕ κ) × Bool)) :
    lampCount w + B.wordLength ((P).wordProd w).val.right ≤ w.length := by
  induction w with
  | nil => simp [lampCount]
  | cons a w ih =>
    rw [List.length_cons, ← List.singleton_append, Group.Generators.wordProd_append,
      List.singleton_append]
    obtain ⟨i | i, b⟩ := a
    · cases b <;> simp [lampCount, generators] at ih ⊢ <;> omega
    · have ht : ((P).wordProd [(.inr i, b)]).val.right = B.wordProd [(i, b)] := by
        cases b <;> simp [generators]
      have hs := B.wordLength_mul_le (B.wordProd [(i, b)]) ((P).wordProd w).val.right
      have hl : B.wordLength (B.wordProd [(i, b)]) ≤ 1 := B.wordLength_wordProd_le _
      simp only [lampCount, Subgroup.coe_mul, RegularWreathProduct.mul_right, ht]
      omega

/-- A lit site forces travel from the starting point to that site and on to the endpoint. -/
theorem lampMass_add_via_le_wordLength (x : RestrictedWreath D Q) {q : Q}
    (hq : x.val.left q ≠ 1) :
    lampMass x + B.wordLength q + B.wordLength (q⁻¹ * x.val.right) ≤ (P).wordLength x := by
  obtain ⟨w, hw, rfl⟩ := (P).exists_isGeodesic x
  obtain ⟨u, v, rfl, hu⟩ := exists_split_of_lit Int.unitStep B w hq
  rw [lampMass_wordProd B hw, hw.eq, lampCount_append, List.length_append,
    Group.Generators.wordProd_append]
  change _ + B.wordLength (q⁻¹ * (((P).wordProd u).val.right *
    ((P).wordProd v).val.right)) ≤ _
  rw [hu, inv_mul_cancel_left]
  have h₁ := lampCount_add_cursor_le B u
  rw [hu] at h₁
  have h₂ := lampCount_add_cursor_le B v
  omega

/-- A closed walk visiting a lit site pays at least twice its distance from the origin. -/
theorem lampMass_add_roundTrip_le_wordLength (x : RestrictedWreath D Q)
    (hx : x.val.right = 1) {q : Q} (hq : x.val.left q ≠ 1) :
    lampMass x + 2 * B.wordLength q ≤ (P).wordLength x := by
  have h := lampMass_add_via_le_wordLength B x hq
  rw [hx, mul_one, B.wordLength_inv] at h
  omega

end RestrictedWreath
