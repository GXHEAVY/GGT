/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.TopologicalCoupling

/-!
# Couplings from pairs of maps

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Theorem 4.5.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=125)
suggests a space of controlled maps. We keep both maps of a quasi-inverse pair,
with uniform bounds comparing the two cross distances. These bounds are closed
conditions in the product of discrete spaces. No injective replacement is needed.
-/

@[expose] public section

open Set Group

namespace MulAction.CouplingMaps

variable {G H ι κ : Type*} [Group G] [Group H]
  (P : Generators G ι) (Q : Generators H κ)

private theorem triangle (x y z : G) :
    P.wordLength (x⁻¹ * z) ≤ P.wordLength (x⁻¹ * y) + P.wordLength (y⁻¹ * z) := by
  simpa only [mul_assoc, mul_inv_cancel_left] using
    P.wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)

/-- Both cross distances are bounded by the same affine function of the other. -/
def Controlled (C : ℕ) (p : (G → H) × (H → G)) : Prop :=
  ∀ x y, let a := P.wordLength (x⁻¹ * p.2 y)
         let b := Q.wordLength (y⁻¹ * p.1 x)
         a ≤ C * b + C ∧ b ≤ C * a + C

/-- The space of pairs with fixed control. -/
abbrev Pairs (C : ℕ) := {p // Controlled P Q C p}

theorem exists_pair {f : G → H} (hf : P.IsQuasiIsometry Q f) :
    ∃ C, Nonempty (Pairs P Q C) := by
  obtain ⟨a, ha, hd⟩ := hf.embedding.wordLength_bounds
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨R, _, hs⟩ := hf.2
  choose u hu using hs
  obtain ⟨r, hr⟩ := exists_nat_gt R
  have near (y) : Q.wordLength ((f (u y))⁻¹ * y) ≤ r :=
    Nat.cast_le (α := ℝ) |>.mp ((hu y).trans hr.le)
  let C := a + a * r + r
  have hC : a ≤ C := by unfold C; omega
  refine ⟨C, ⟨⟨(f, u), fun x y ↦ ?_⟩⟩⟩
  have rev : Q.wordLength (y⁻¹ * f (u y)) ≤ r := by
    rw [← Q.wordLength_inv, mul_inv_rev, inv_inv]
    exact near y
  have h₁ := (triangle Q (f (u y)) y (f x)).trans
    (Nat.add_le_add (near y) le_rfl)
  have h₂ := (triangle Q y (f (u y)) (f x)).trans (Nat.add_le_add rev le_rfl)
  have h := hd (u y) x
  rw [← P.wordLength_inv ((u y)⁻¹ * x), mul_inv_rev, inv_inv] at h
  dsimp only
  constructor
  · have hmul := Nat.mul_le_mul_left a h₁
    rw [Nat.mul_add] at hmul
    have := Nat.mul_le_mul_right (Q.wordLength (y⁻¹ * f x)) hC
    unfold C at *
    omega
  · have := Nat.mul_le_mul_right (P.wordLength (x⁻¹ * u y)) hC
    unfold C at *
    omega

variable {P Q} {C : ℕ}

/-- G shifts the input of the first map and the output of the second. -/
def left (g : G) (p : Pairs P Q C) : Pairs P Q C :=
  ⟨(fun x ↦ p.val.1 (g⁻¹ * x), fun y ↦ g * p.val.2 y), by
    intro x y
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using p.property (g⁻¹ * x) y⟩

/-- H acts by the complementary shifts. -/
def right (h : H) (p : Pairs P Q C) : Pairs P Q C :=
  ⟨(fun x ↦ h * p.val.1 x, fun y ↦ p.val.2 (h⁻¹ * y)), by
    intro x y
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using p.property x (h⁻¹ * y)⟩

@[instance_reducible] def leftAction : MulAction G (Pairs P Q C) where
  smul := left
  one_smul p := by
    change left 1 p = p
    apply Subtype.ext
    simp [left]
  mul_smul g k p := by
    change left (g * k) p = left g (left k p)
    apply Subtype.ext
    simp [left, mul_assoc]

@[instance_reducible] def rightAction : MulAction H (Pairs P Q C) where
  smul := right
  one_smul p := by
    change right 1 p = p
    apply Subtype.ext
    simp [right]
  mul_smul h k p := by
    change right (h * k) p = right h (right k p)
    apply Subtype.ext
    simp [right, mul_assoc]

attribute [local instance] leftAction rightAction

theorem commute : SMulCommClass G H (Pairs P Q C) := ⟨fun _ _ _ ↦ rfl⟩

end MulAction.CouplingMaps
