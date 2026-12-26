/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampDeletion
public import GGT.Growth.LampScale

/-!
# Extending a shortest word by its first letter

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26), distinguish the costs of walking and
adjusting lamps. We ask which first letters can be repeated at the end of a
geodesic word with stationary cursor. Our proof reverses the remaining moves
while preserving the net lamp adjustments.
-/

@[expose] public section

namespace RestrictedWreath

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

section Move

variable {D ι : Type*} [CommGroup D] (A : Group.Generators D ι)

local notation "P" => generators A B

/-- For abelian lamps and a stationary cursor, duplicating the first cursor
move at the end produces a word exactly two letters too long. -/
theorem length_extend_move {i : κ} {b : Bool} {w : List ((ι ⊕ κ) × Bool)}
    (hw : (P).IsGeodesic ((Sum.inr i, b) :: w))
    (hpos : ((P).wordProd ((Sum.inr i, b) :: w)).val.right = 1) :
    (P).wordLength ((P).wordProd (((Sum.inr i, b) :: w) ++ [(Sum.inr i, b)])) =
      w.length := by
  let a : (ι ⊕ κ) × Bool := (Sum.inr i, b)
  let g := (P).wordProd (a :: w)
  let t := (P).wordProd [a]
  have hgt : g = t * (P).wordProd w := (P).wordProd_append [a] w
  have ht : scale (-1) t = t := by
    cases b <;> simp [t, a, generators]
  have hg : scale (-1) g = g⁻¹ := by
    have hu : g.val.right = 1 := hpos
    apply Subtype.ext
    ext q <;> simp [hu]
  have he : scale (-1) ((P).wordProd w) = (g * t)⁻¹ := by
    rw [← inv_mul_eq_iff_eq_mul.mpr hgt, map_mul, map_inv, ht, hg, mul_inv_rev]
  rw [Group.Generators.wordProd_append]
  change (P).wordLength (g * t) = w.length
  rw [← (P).wordLength_inv, ← he, wordLength_scale_neg_one]
  refine le_antisymm ((P).wordLength_wordProd_le _) ?_
  have hle := (P).wordLength_mul_le t ((P).wordProd w)
  have ht' : (P).wordLength t ≤ 1 := (P).wordLength_wordProd_le _
  rw [← hgt, show (P).wordLength g = w.length + 1 from hw.eq] at hle
  omega

end Move

local notation "P" => generators Int.unitStep B

/-- With integer lamps, a shortest word whose cursor returns to the origin
remains shortest after appending its first letter exactly for an adjustment. -/
theorem isGeodesic_extend_iff {a : (Unit ⊕ κ) × Bool} {w : List ((Unit ⊕ κ) × Bool)}
    (hw : (P).IsGeodesic (a :: w)) (hpos : ((P).wordProd (a :: w)).val.right = 1) :
    (P).IsGeodesic ((a :: w) ++ [a]) ↔ a.1.isLeft = true := by
  obtain ⟨i | i, b⟩ := a
  · cases i
    have he := (isGeodesic_double_head_lamp B b hw).eq
    let a : (Unit ⊕ κ) × Bool := (.inl (), b)
    have hc : (P).wordProd [a] * (P).wordProd (a :: w) =
        (P).wordProd (a :: w) * (P).wordProd [a] := by
      have ha : (P).wordProd [a] =
          lamp (Multiplicative ℤ) Q 1 (if b then .ofAdd 1 else .ofAdd (-1)) := by
        cases b <;> simp [a, generators, Int.unitStep, ofAdd_neg]
      rw [ha, lamp_mul_of_stationary hpos]
    refine iff_of_true ?_ rfl
    rw [Group.Generators.IsGeodesic, Group.Generators.wordProd_append, ← hc,
      ← Group.Generators.wordProd_append]
    simpa [a] using he
  · have he := length_extend_move B Int.unitStep hw hpos
    rw [Group.Generators.IsGeodesic, he]
    simp
    omega

end RestrictedWreath
