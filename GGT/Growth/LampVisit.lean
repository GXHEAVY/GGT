/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RestrictedWreath
public import GGT.Presentation.Rotations

/-!
# Starting a closed lamp tour at a lit site

**Source.** Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate travel from adjustments. We extract a prefix visiting a lit site.
For abelian lamps, starting at such a site minimises word length among all
conjugates of a configuration with stationary cursor.
-/

@[expose] public section

namespace RestrictedWreath

variable {D Q ι κ : Type*} [Group D] [Group Q]
  (A : Group.Generators D ι) (B : Group.Generators Q κ)

local notation "P" => generators A B

/-- A word setting the lamp at q to a nonidentity value must visit q. -/
theorem exists_split_of_lit (w : List ((ι ⊕ κ) × Bool)) {q : Q}
    (hq : ((P).wordProd w).val.left q ≠ 1) :
    ∃ u v, w = u ++ v ∧ ((P).wordProd u).val.right = q := by
  induction w generalizing q with
  | nil => simp at hq
  | cons a w ih =>
    by_cases h : q = 1
    · exact ⟨[], a :: w, rfl, by simp [h]⟩
    let x := (P).wordProd [a]
    have hx : x.val.left q = 1 := by
      obtain ⟨i | i, b⟩ := a <;> cases b <;> simp [x, generators, h]
    have h' : ((P).wordProd w).val.left (x.val.right⁻¹ * q) ≠ 1 := by
      rw [← List.singleton_append, Group.Generators.wordProd_append] at hq
      simpa [x, show ((P).wordProd [a]).val.left q = 1 from hx] using hq
    obtain ⟨u, v, rfl, hu⟩ := ih h'
    refine ⟨[a] ++ u, v, by simp, ?_⟩
    rw [Group.Generators.wordProd_append]
    change x.val.right * ((P).wordProd u).val.right = q
    rw [hu, mul_inv_cancel_left]

end RestrictedWreath

namespace RestrictedWreath

variable {D Q ι κ : Type*} [CommGroup D] [Group Q]
  (A : Group.Generators D ι) (B : Group.Generators Q κ)

local notation "P" => generators A B

/-- Conjugating a stationary configuration only translates its lamps. -/
theorem conj_left_of_stationary {x : RestrictedWreath D Q} (h : x.val.right = 1)
    (z : RestrictedWreath D Q) (q : Q) :
    (z * x * z⁻¹).val.left q = x.val.left (z.val.right⁻¹ * q) := by
  simp [h, mul_comm]

/-- Every closed tour through a given lit site can be started at that site. -/
theorem wordLength_le_conj_of_lit {x : RestrictedWreath D Q} (h : x.val.right = 1)
    (hlit : x.val.left 1 ≠ 1) (z : RestrictedWreath D Q) :
    (P).wordLength x ≤ (P).wordLength (z * x * z⁻¹) := by
  obtain ⟨w, hw, he⟩ := (P).exists_isGeodesic (z * x * z⁻¹)
  have hl : ((P).wordProd w).val.left z.val.right ≠ 1 := by
    rw [he, conj_left_of_stationary h, inv_mul_cancel]
    exact hlit
  obtain ⟨u, v, rfl, hu⟩ := exists_split_of_lit A B w hl
  rw [Group.Generators.wordProd_append] at he
  have hr : (P).wordProd (v ++ u) = x := by
    let y := ((P).wordProd u)⁻¹ * z
    have hy : y.val.right = 1 := by simp [y, hu]
    have he' : (P).wordProd (v ++ u) = y * x * y⁻¹ := by
      rw [Group.Generators.wordProd_append]
      dsimp [y]
      rw [mul_inv_rev, inv_inv, mul_assoc _ z, mul_assoc, ← mul_assoc (z * x), ← he]
      rw [mul_assoc, inv_mul_cancel_left]
    rw [he']
    apply Subtype.ext
    ext i
    · simp [h, hy, mul_comm]
    · simp [hy]
  have hb := (P).wordLength_wordProd_le (v ++ u)
  rw [hr, List.length_append, add_comm] at hb
  rwa [← he, ← Group.Generators.wordProd_append, hw.eq, List.length_append]

end RestrictedWreath
