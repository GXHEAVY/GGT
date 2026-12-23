/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Algebra.Group.End

/-!
# Transport along arbitrary maps of the factors of a free product

**Source.** Kevin Whyte, [corollary to Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
To construct the required map without a homomorphism assumption, record
changes in the projected coordinates as each factor acts on the right.
-/

@[expose] public section

namespace Monoid.Coprod

variable {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]

/-- Induction by appending letters on the right. -/
theorem induction_right {motive : A ∗ B → Prop} (x : A ∗ B)
    (one : motive 1)
    (mul_inl : ∀ x a, motive x → motive (x * inl a))
    (mul_inr : ∀ x b, motive x → motive (x * inr b)) : motive x := by
  have aux (y : A ∗ B) : motive y⁻¹ := by
    induction y using induction_on' with
    | one => simpa using one
    | inl_mul a x ih => simpa using mul_inl x⁻¹ a⁻¹ ih
    | inr_mul b x ih => simpa using mul_inr x⁻¹ b⁻¹ ih
  simpa using aux x⁻¹

/-- Consecutive increments telescope. Inversion turns a right action into a left action. -/
def advance (i : A →* B) (k : B → C) : A →* Function.End (B × C) where
  toFun a p := (p.1 * i a⁻¹, p.2 * ((k p.1)⁻¹ * k (p.1 * i a⁻¹)))
  map_one' := by
    funext p
    change (_, _) = p
    simp
  map_mul' a b := by
    funext p
    change (_, _) = (_, _)
    simp [mul_assoc]

theorem advance_apply (i : A →* B) (k : B → C) (a : A) (p : B × C) :
    advance i k a p = (p.1 * i a⁻¹, p.2 * ((k p.1)⁻¹ * k (p.1 * i a⁻¹))) := rfl

variable (f : A → C) (g : B → D)

/-- Read both kinds of letter using the corresponding projection. -/
def readLetters : A ∗ B →* Function.End ((A ∗ B) × (C ∗ D)) :=
  lift (advance inl (fun x ↦ inl (f (fst x)))) (advance inr (fun x ↦ inr (g (snd x))))

/-- Accumulate differences of the projected images along a word. -/
def transport (x : A ∗ B) : C ∗ D := (readLetters f g x⁻¹ (1, 1)).2

@[simp] theorem transport_one : transport f g 1 = 1 := by
  unfold transport
  rw [inv_one, map_one]
  rfl

private theorem readLetters_eq (x : A ∗ B) :
    readLetters f g x⁻¹ (1, 1) = (x, transport f g x) := by
  refine Prod.ext ?_ rfl
  change (readLetters f g x⁻¹ (1, 1)).1 = x
  induction x using induction_right with
  | one => rw [inv_one, map_one]; rfl
  | mul_inl x a ih =>
    rw [mul_inv_rev, ← map_inv, map_mul, readLetters, lift_apply_inl]
    change (readLetters f g x⁻¹ (1, 1)).1 * inl a⁻¹⁻¹ = _
    rw [ih, inv_inv]
  | mul_inr x b ih =>
    rw [mul_inv_rev, ← map_inv, map_mul, readLetters, lift_apply_inr]
    change (readLetters f g x⁻¹ (1, 1)).1 * inr b⁻¹⁻¹ = _
    rw [ih, inv_inv]

private theorem end_mul {X : Type*} (h k : Function.End X) (x : X) :
    (h * k) x = h (k x) := rfl

theorem transport_mul_inl (x : A ∗ B) (a : A) :
    transport f g (x * inl a) =
      transport f g x * inl ((f (fst x))⁻¹ * f (fst x * a)) := by
  rw [transport, mul_inv_rev, ← map_inv, map_mul, end_mul, readLetters_eq, readLetters,
    lift_apply_inl]
  rw [advance_apply]
  simp

theorem transport_mul_inr (x : A ∗ B) (b : B) :
    transport f g (x * inr b) =
      transport f g x * inr ((g (snd x))⁻¹ * g (snd x * b)) := by
  rw [transport, mul_inv_rev, ← map_inv, map_mul, end_mul, readLetters_eq, readLetters,
    lift_apply_inr]
  rw [advance_apply]
  simp

theorem fst_transport (hf : f 1 = 1) (x : A ∗ B) : fst (transport f g x) = f (fst x) := by
  induction x using induction_right with
  | one => simp [hf]
  | mul_inl x a ih => simp [transport_mul_inl, ih]
  | mul_inr x b ih => simp [transport_mul_inr, ih]

theorem snd_transport (hg : g 1 = 1) (x : A ∗ B) : snd (transport f g x) = g (snd x) := by
  induction x using induction_right with
  | one => simp [hg]
  | mul_inl x a ih => simp [transport_mul_inl, ih]
  | mul_inr x b ih => simp [transport_mul_inr, ih]

variable (e : A ≃ C) (d : B ≃ D)

theorem transport_leftInverse (he : e 1 = 1) (hd : d 1 = 1) :
    Function.LeftInverse (transport e.symm d.symm) (transport e d) := by
  intro x
  induction x using induction_right with
  | one => simp
  | mul_inl x a ih =>
    rw [transport_mul_inl, transport_mul_inl, fst_transport _ _ he, ih]
    simp
  | mul_inr x b ih =>
    rw [transport_mul_inr, transport_mul_inr, snd_transport _ _ hd, ih]
    simp

/-- Pointed bijections induce a pointed bijection of free products. -/
def transportEquiv (he : e 1 = 1) (hd : d 1 = 1) : A ∗ B ≃ C ∗ D where
  toFun := transport e d
  invFun := transport e.symm d.symm
  left_inv := transport_leftInverse e d he hd
  right_inv := transport_leftInverse e.symm d.symm (e.symm_apply_eq.mpr he.symm)
    (d.symm_apply_eq.mpr hd.symm)

end Monoid.Coprod
