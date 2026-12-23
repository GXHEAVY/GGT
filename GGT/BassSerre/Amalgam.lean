/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Cut
public import Mathlib.GroupTheory.PushoutI

/-!
# The Bass–Serre tree of a free product with amalgamation

**Source.** *Groups acting on trees*,
[Theorem 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
We take the two factors of Mathlib's indexed pushout at false and true.
-/

@[expose] public section

namespace BassSerre.Amalgam

open Monoid Monoid.PushoutI SimpleGraph

variable {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H]
    (φ : ∀ i, H →* F i)

abbrev factor (i : Bool) := (of i : F i →* PushoutI φ).range
abbrev tree := graph (factor φ false) (factor φ true)

theorem sup_eq_top : factor φ false ⊔ factor φ true = ⊤ := by
  let S := factor φ false ⊔ factor φ true
  have h (i : Bool) (a : F i) : of i a ∈ S := by
    cases i
    · exact (show factor φ false ≤ S from le_sup_left) ⟨_, rfl⟩
    · exact (show factor φ true ≤ S from le_sup_right) ⟨_, rfl⟩
  apply top_unique
  intro g _
  induction g using PushoutI.induction_on with
  | of i a => exact h i a
  | base b => rw [← of_apply_eq_base φ false]; exact h _ _
  | mul x y hx hy => exact S.mul_mem (hx (Subgroup.mem_top _)) (hy (Subgroup.mem_top _))

/-- On the common subgroup both actions agree, so the pushout gives the desired action. -/
theorem isTree : (tree φ).IsTree := by
  let C := factor φ false ⊓ factor φ true
  let σ : ∀ i, F i →* Equiv.Perm (PushoutI φ → Prop) :=
    fun i ↦ (if i then twistedShift C else shift (PushoutI φ)).comp (of i)
  let τ := (shift (PushoutI φ)).comp (base φ)
  have agree (i : Bool) : (σ i).comp (φ i) = τ := by
    ext1 b
    have h (j : Bool) : base φ b ∈ factor φ j := ⟨φ j b, of_apply_eq_base φ j b⟩
    simp only [σ, τ, MonoidHom.comp_apply, of_apply_eq_base]
    cases i
    · rfl
    · exact twistedShift_eq (C := C) ⟨h false, h true⟩
  apply isTree_of_shift _ _ (lift σ τ agree) (sup_eq_top φ)
  · rintro _ ⟨a, rfl⟩
    exact lift_of σ τ agree a
  · rintro _ ⟨b, rfl⟩
    exact lift_of σ τ agree b

/-- With injective attaching maps, the edge group is the given common subgroup. -/
theorem fixes_edge_iff_mem_base (hi : ∀ i, Function.Injective (φ i)) (g h : PushoutI φ) :
    edge (factor φ false) (factor φ true) (h * g) = edge (factor φ false) (factor φ true) g ↔
      g⁻¹ * h * g ∈ (base φ).range := by
  rw [fixes_edge_iff, factor, factor, inf_of_range_eq_base_range hi (by decide : false ≠ true)]

end BassSerre.Amalgam
