/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.Lamplighter

/-!
# Reading a lamplighter word

**Source.** Cleary and Taback,
[§3, Proposition 3.2](https://arxiv.org/pdf/math/0309344#page=5).
Right multiplication toggles the current lamp or shifts the cursor.
The word metric below uses just these two generators.
-/

@[expose] public section

namespace Lamplighter

open Multiplicative
open RestrictedWreath (lamp move length_move)

def cursor (x : L) : ℤ := x.val.right.toAdd

noncomputable def lit (x : L) : Finset ℤ :=
  ((show (Function.mulSupport x.val.left).Finite from x.property).preimage
    (ofAdd (α := ℤ)).injective.injOn).toFinset

@[simp] theorem mem_lit (x : L) (i : ℤ) : i ∈ lit x ↔ x.val.left (ofAdd i) ≠ 1 := by
  simp [lit, Function.mem_mulSupport]

@[simp] theorem cursor_one : cursor 1 = 0 := rfl

@[simp] theorem lit_one : lit 1 = ∅ := by ext; simp

noncomputable def toggle (x : L) : L := x * lamp Lamp Line 1 (ofAdd 1)

def shift (x : L) (k : ℤ) : L := x * move Lamp Line (ofAdd k)

@[simp] theorem cursor_toggle (x : L) : cursor (toggle x) = cursor x := by
  simp [cursor, toggle]

@[simp] theorem cursor_shift (x : L) (k : ℤ) : cursor (shift x k) = cursor x + k := by
  simp [cursor, shift]

@[simp] theorem lit_shift (x : L) (k : ℤ) : lit (shift x k) = lit x := by
  ext i
  simp [shift]

theorem mem_lit_toggle (x : L) (i : ℤ) :
    i ∈ lit (toggle x) ↔ if i = cursor x then i ∉ lit x else i ∈ lit x := by
  classical
  have he : x.val.right⁻¹ * ofAdd i = 1 ↔ i = cursor x := by
    rw [inv_mul_eq_one, eq_comm]
    exact toAdd.injective.eq_iff.symm
  simp only [mem_lit, toggle, Subgroup.coe_mul, RegularWreathProduct.mul_left, Pi.mul_apply,
    RestrictedWreath.lamp_left, he]
  split
  · have h : ∀ d : Lamp, d * ofAdd 1 ≠ 1 ↔ ¬d ≠ 1 := by decide
    exact h _
  · simp

theorem toggle_lit (x : L) (hx : cursor x ∈ lit x) :
    lit (toggle x) = (lit x).erase (cursor x) := by
  ext i
  rw [mem_lit_toggle, Finset.mem_erase]
  by_cases hi : i = cursor x <;> simp [hi, hx]

theorem toggle_unlit (x : L) (hx : cursor x ∉ lit x) :
    lit (toggle x) = insert (cursor x) (lit x) := by
  ext i
  rw [mem_lit_toggle, Finset.mem_insert]
  by_cases hi : i = cursor x <;> simp [hi, hx]

theorem toggle_twice (x : L) : toggle (toggle x) = x := by
  rw [toggle, toggle, mul_assoc, ← pow_two, square_of_position_one (by rfl), mul_one]

theorem length_toggle (x : L) :
    generators.wordLength (toggle x) ≤ generators.wordLength x + 1 := by
  have hs : generators.wordLength (lamp Lamp Line 1 (ofAdd 1)) ≤ 1 := by
    simpa [generators, RestrictedWreath.generators, switch] using
      generators.wordLength_wordProd_le [(Sum.inl (), true)]
  exact (generators.wordLength_mul_le _ _).trans (Nat.add_le_add_left hs _)

theorem length_shift (x : L) (k : ℤ) :
    generators.wordLength (shift x k) ≤ generators.wordLength x + k.natAbs := by
  have hu (n : ℕ) : Int.unitStep.wordLength (ofAdd (n : ℤ)) = n := by
    have he := Int.unitStep_geodesic 0 n
    rw [Int.unitStep.mulCayley_dist] at he
    simpa using he
  have hk : Int.unitStep.wordLength (ofAdd k) = k.natAbs := by
    cases k with
    | ofNat n => exact hu n
    | negSucc n =>
      change Int.unitStep.wordLength (ofAdd (-((n + 1 : ℕ) : ℤ))) = n + 1
      rw [ofAdd_neg, Group.Generators.wordLength_inv, hu]
  exact (generators.wordLength_mul_le _ _).trans
    (Nat.add_le_add_left ((length_move switch Int.unitStep _).trans_eq hk) _)

theorem shift_back (x : L) (k : ℤ) : shift (shift x k) (-k) = x := by
  simp [shift, ofAdd_neg]

theorem length_of_unlit (x : L) (hx : lit x = ∅) :
    generators.wordLength x ≤ (cursor x).natAbs := by
  have he : shift 1 (cursor x) = x := by
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i
      have hi : i.toAdd ∉ lit x := by simp [hx]
      simp only [mem_lit, ofAdd_toAdd, not_not] at hi
      simp [shift, hi]
    · simp [shift, cursor]
  simpa only [he, Group.Generators.wordLength_one, zero_add] using length_shift 1 (cursor x)

end Lamplighter
