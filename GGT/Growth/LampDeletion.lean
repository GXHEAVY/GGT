/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RestrictedWreath
public import GGT.Growth.Integers

/-!
# Deleting an adjustment at an integer lamp

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate lamp costs from travel. We isolate the deletion argument for integer
lamps on any cursor group, without computing a shortest tour.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

/-- Moving one cursor step changes the label of a lamp. -/
theorem lamp_mul_move {D' : Type*} [Group D'] (q t : Q) (d : D') :
    lamp D' Q q d * move D' Q t = move D' Q t * lamp D' Q (t⁻¹ * q) d := by
  rw [← eq_mul_inv_iff_mul_eq, move_lamp, mul_inv_cancel_left]

/-- A stationary configuration commutes with every adjustment for abelian lamps. -/
theorem lamp_mul_of_stationary {D' : Type*} [CommGroup D']
    {g : RestrictedWreath D' Q} (hg : g.val.right = 1) (q : Q) (d : D') :
    lamp D' Q q d * g = g * lamp D' Q q d := by
  apply Subtype.ext
  ext i <;> simp [hg, mul_comm]

private def unitLamp (b : Bool) : D := if b then ofAdd 1 else ofAdd (-1)

private theorem letter_lamp (b : Bool) :
    (P).wordProd [(.inl (), b)] = lamp D Q 1 (unitLamp b) := by
  cases b <;> simp [generators, Int.unitStep, unitLamp, ofAdd_neg]

private theorem letter_move (b : Bool) (i : κ) :
    (P).wordProd [(.inr i, b)] = move D Q (cond b (B.val i) (B.val i)⁻¹) := by
  cases b <;> simp [generators]

private def hasSign (b : Bool) (z : ℤ) : Prop := if b then 0 < z else z < 0

private theorem delete_lamp_word (b : Bool) (q : Q) (w : List ((Unit ⊕ κ) × Bool))
    (h : hasSign b (((P).wordProd w).val.left q).toAdd) :
    (P).wordLength (lamp D Q q (unitLamp b)⁻¹ * (P).wordProd w) + 1 ≤ w.length := by
  classical
  induction w generalizing q with
  | nil => cases b <;> simp [hasSign] at h
  | cons a w ih =>
    have ha : (P).wordLength ((P).wordProd [a]) ≤ 1 := (P).wordLength_wordProd_le _
    rw [← List.singleton_append, Group.Generators.wordProd_append] at h ⊢
    simp only [List.length_append, List.length_singleton]
    obtain ⟨i | i, c⟩ := a
    · cases i
      rw [letter_lamp] at ha h ⊢
      by_cases he : q = 1 ∧ c = b
      · obtain ⟨rfl, rfl⟩ := he
        rw [map_inv, inv_mul_cancel_left]
        have := (P).wordLength_wordProd_le w
        omega
      have hw : hasSign b (((P).wordProd w).val.left q).toAdd := by
        by_cases hq : q = 1
        · subst q
          cases b <;> cases c <;> simp [unitLamp, hasSign] at he h ⊢ <;> omega
        · simpa [hq] using h
      rw [← mul_assoc, lamp_mul_of_stationary (lamp_right _ _), mul_assoc]
      have hx := ih q hw
      refine (Nat.add_le_add_right ((P).wordLength_mul_le _ _) _).trans ?_
      omega
    · rw [letter_move] at ha h ⊢
      let t := cond c (B.val i) (B.val i)⁻¹
      have hw : hasSign b (((P).wordProd w).val.left (t⁻¹ * q)).toAdd := by
        simpa [t] using h
      rw [← mul_assoc, lamp_mul_move, mul_assoc]
      have hx := ih _ hw
      dsimp only [t] at hx
      refine (Nat.add_le_add_right ((P).wordLength_mul_le _ _) _).trans ?_
      omega

/-- A shortest word starting with a lamp adjustment cannot later undo that adjustment. -/
theorem isGeodesic_head_lamp_sign (b : Bool) {w : List ((Unit ⊕ κ) × Bool)}
    (hw : (P).IsGeodesic ((Sum.inl (), b) :: w)) :
    if b then 0 ≤ (((P).wordProd w).val.left 1).toAdd
    else (((P).wordProd w).val.left 1).toAdd ≤ 0 := by
  have hx := hw.eq
  rw [← List.singleton_append, Group.Generators.wordProd_append, letter_lamp,
    List.length_append, List.length_singleton] at hx
  by_contra hb
  have hs : hasSign (!b) (((P).wordProd w).val.left 1).toAdd := by
    cases b <;> simp [hasSign] at hb ⊢ <;> omega
  have hu : (unitLamp (!b))⁻¹ = unitLamp b := by
    cases b <;> simp [unitLamp, ofAdd_neg]
  have h := delete_lamp_word B (!b) 1 w hs
  rw [hu, hx] at h
  omega

/-- Repeat the initial lamp adjustment at the start of a shortest word. -/
theorem isGeodesic_double_head_lamp (b : Bool) {w : List ((Unit ⊕ κ) × Bool)}
    (hw : (P).IsGeodesic ((Sum.inl (), b) :: w)) :
    (P).IsGeodesic ((Sum.inl (), b) :: (Sum.inl (), b) :: w) := by
  let a : (Unit ⊕ κ) × Bool := (.inl (), b)
  let u := a :: w
  have hs := isGeodesic_head_lamp_sign B b hw
  have hd : hasSign b (((P).wordProd (a :: u)).val.left 1).toAdd := by
    dsimp only [u, a]
    rw [← List.singleton_append, Group.Generators.wordProd_append, letter_lamp,
      ← List.singleton_append,
      Group.Generators.wordProd_append, letter_lamp]
    cases b <;> simp [unitLamp, hasSign] at hs ⊢ <;> omega
  refine le_antisymm ((P).wordLength_wordProd_le (a :: u)) ?_
  obtain ⟨v, hv, hv'⟩ := (P).exists_isGeodesic ((P).wordProd (a :: u))
  have he := delete_lamp_word B b 1 v (by rw [hv']; exact hd)
  have hu : (P).wordLength ((P).wordProd u) = u.length := hw.eq
  change (a :: u).length ≤ (P).wordLength ((P).wordProd (a :: u))
  rw [← hv', hv.eq, List.length_cons]
  rw [hv', ← List.singleton_append, Group.Generators.wordProd_append,
    show (P).wordProd [a] = _ from letter_lamp B b, map_inv,
    inv_mul_cancel_left, hu] at he
  exact he

/-- Removing one unit of a nonzero lamp saves at least one letter. -/
theorem wordLength_delete_lamp (b : Bool) (q : Q) (x : RestrictedWreath D Q)
    (h : if b then 0 < (x.val.left q).toAdd else (x.val.left q).toAdd < 0) :
    (P).wordLength (lamp D Q q (if b then ofAdd (-1) else ofAdd 1) * x) + 1 ≤
      (P).wordLength x := by
  obtain ⟨w, hw, rfl⟩ := (P).exists_isGeodesic x
  have he := delete_lamp_word B b q w h
  have hu : (unitLamp b)⁻¹ = if b then ofAdd (-1) else ofAdd 1 := by
    cases b <;> simp [unitLamp, ofAdd_neg]
  rwa [hu, ← hw.eq] at he

end RestrictedWreath
