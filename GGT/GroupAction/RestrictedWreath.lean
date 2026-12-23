/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Algebra.Group.Support
public import Mathlib.GroupTheory.Generators

/-!
# Restricted regular wreath products

**Source.** [*Amenability 2*, Exercise 0.2 and its preamble](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1).
Use the subgroup of Mathlib's regular wreath product with finitely supported
lamp function. Both groups are written multiplicatively and the position
group acts by left translation.
-/

@[expose] public section

open Function Set

variable (D Q : Type*) [Group D] [Group Q]

/-- Lamps in D indexed by Q, with only finitely many nonidentity lamps. -/
def RegularWreathProduct.restricted : Subgroup (D ≀ᵣ Q) where
  carrier := {x | (mulSupport x.left).Finite}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have hi : Injective (fun q ↦ a.right⁻¹ * q) := fun _ _ he ↦ mul_left_cancel he
    exact (Set.Finite.union ha (Set.Finite.preimage hi.injOn hb)).subset
      (mulSupport_mul a.left fun q ↦ b.left (a.right⁻¹ * q))
  inv_mem' := by
    intro a ha
    have hi : Injective (fun q ↦ a.right * q) := fun _ _ he ↦ mul_left_cancel he
    apply (Set.Finite.preimage hi.injOn (show (mulSupport a.left).Finite from ha)).subset
    intro q h
    simpa [mem_mulSupport] using h

/-- The restricted wreath product with lamp group D and position group Q. -/
abbrev RestrictedWreath := ↥(RegularWreathProduct.restricted D Q)

namespace RestrictedWreath

/-- Read the position. -/
def position : RestrictedWreath D Q →* Q :=
  RegularWreathProduct.rightHom.comp (RegularWreathProduct.restricted D Q).subtype

/-- Move without changing lamps. -/
def move : Q →* RestrictedWreath D Q :=
  RegularWreathProduct.inl.codRestrict _ (fun q ↦ by
    change (mulSupport (RegularWreathProduct.inl q : D ≀ᵣ Q).left).Finite
    simp)

open scoped Classical in
/-- Change one lamp without moving. -/
noncomputable def lamp (q : Q) : D →* RestrictedWreath D Q where
  toFun d := ⟨⟨fun i ↦ if i = q then d else 1, 1⟩, by
    apply (finite_singleton q).subset
    intro i
    change (if i = q then d else 1) ≠ 1 → i = q
    split <;> simp_all⟩
  map_one' := by
    apply Subtype.ext
    ext <;> simp
  map_mul' a b := by
    apply Subtype.ext
    ext i
    · simp; split <;> simp
    · simp

variable {D Q}

@[simp] theorem position_apply (x : RestrictedWreath D Q) : position D Q x = x.val.right := rfl

@[simp] theorem move_val (q : Q) :
    (move D Q q).val = (RegularWreathProduct.inl q : D ≀ᵣ Q) := rfl

open scoped Classical in
@[simp] theorem lamp_left (q i : Q) (d : D) :
    (lamp D Q q d).val.left i = if i = q then d else 1 := rfl

@[simp] theorem lamp_right (q : Q) (d : D) : (lamp D Q q d).val.right = 1 := rfl

theorem move_lamp (q i : Q) (d : D) :
    move D Q q * lamp D Q i d * (move D Q q)⁻¹ = lamp D Q (q * i) d := by
  classical
  apply Subtype.ext
  ext j <;> simp [inv_mul_eq_iff_eq_mul]

theorem lamp_injective (q : Q) : Injective (lamp D Q q) := by
  intro a b h
  simpa using congrArg (fun x : RestrictedWreath D Q ↦ x.val.left q) h

theorem move_injective : Injective (move D Q) := by
  intro a b h
  simpa using congrArg (position D Q) h

/-- Clear one lamp at a time. Every element lies in a subgroup that contains
the position group and the lamps at the identity. -/
theorem eq_top_of_lamp_move (H : Subgroup (RestrictedWreath D Q))
    (hl : ∀ d, lamp D Q 1 d ∈ H) (hm : ∀ q, move D Q q ∈ H) : H = ⊤ := by
  classical
  have hall (q : Q) (d : D) : lamp D Q q d ∈ H := by
    simpa only [move_lamp, mul_one] using
      H.mul_mem (H.mul_mem (hm q) (hl d)) (H.inv_mem (hm q))
  have aux (s : Set Q) (hs : s.Finite) :
      ∀ x : RestrictedWreath D Q, mulSupport x.val.left ⊆ s → x ∈ H := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      intro x hx
      have he : x = move D Q x.val.right := by
        apply Subtype.ext
        ext i
        · simp only [move_val, RegularWreathProduct.left_inl, Pi.one_apply]
          exact of_not_not fun hn ↦ hx (show i ∈ mulSupport x.val.left from hn)
        · rfl
      rw [he]
      exact hm _
    | @insert i s _ _ ih =>
      intro x hx
      let a := lamp D Q i (x.val.left i)
      have hsub : mulSupport (a⁻¹ * x).val.left ⊆ s := by
        intro j hj
        by_cases he : j = i
        · subst j
          simp [mem_mulSupport, a] at hj
        have hn : x.val.left j ≠ 1 := by simpa [a, mem_mulSupport, he] using hj
        exact (show j = i ∨ j ∈ s from hx hn).resolve_left he
      simpa only [a, mul_inv_cancel_left] using H.mul_mem (hall i (x.val.left i)) (ih _ hsub)
  exact eq_top_iff.mpr fun x _ ↦ aux _ x.property x Subset.rfl

/-- A generating family for each factor gives one for the restricted product. -/
noncomputable def generators {ι κ : Type*} (A : Group.Generators D ι)
    (B : Group.Generators Q κ) : Group.Generators (RestrictedWreath D Q) (ι ⊕ κ) where
  val := Sum.elim (lamp D Q 1 ∘ A.val) (move D Q ∘ B.val)
  closure_eq_top := by
    let H := Subgroup.closure (range (Sum.elim (lamp D Q 1 ∘ A.val) (move D Q ∘ B.val)))
    apply eq_top_of_lamp_move H
    · have he : H.comap (lamp D Q 1) = ⊤ := by
        apply eq_top_iff.mpr
        rw [← A.closure_eq_top]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨Sum.inl i, rfl⟩
      exact fun d ↦ show d ∈ H.comap (lamp D Q 1) by rw [he]; trivial
    · have he : H.comap (move D Q) = ⊤ := by
        apply eq_top_iff.mpr
        rw [← B.closure_eq_top]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨Sum.inr i, rfl⟩
      exact fun q ↦ show q ∈ H.comap (move D Q) by rw [he]; trivial

end RestrictedWreath
