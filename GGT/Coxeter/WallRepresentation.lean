/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallColors
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-!
# Reflection representations realising the finite exponents

**Source.** [Marberg, Lecture 7, pp. 3–4](https://www.math.hkust.edu.hk/~emarberg/teaching/2017/Math6150F/lectures/07_Math6150F_Spring2017.pdf#page=3)
analyses the real geometric representation two generators at a time.
We use the dual coordinate formulas over a field with suitable roots of
unity and prove exact orders for finite exponents. No faithfulness
requirement is imposed on pairs of infinite exponent.
-/

@[expose] public section

namespace CoxeterSystem

variable {B W F : Type*} [Group W] [Field F] {M : CoxeterMatrix B}

/-- In the real model the off-diagonal coefficients are -2 cos(π/m).
The algebraic analogue uses a primitive root of order 2m. -/
structure ReflectionData (M : CoxeterMatrix B) (F : Type*) [Field F] where
  coeff : B → B → F
  diagonal : ∀ i, coeff i i = 2
  symmetric : ∀ i j, coeff i j = coeff j i
  pair : ∀ i j, 1 < M i j → ∃ z : F, IsPrimitiveRoot z (2 * M i j) ∧
    coeff i j = -(z + z⁻¹)

namespace ReflectionData

variable (D : ReflectionData M F)

/-- The dual simple reflection in coordinate i. -/
def reflect (i : B) : Equiv.Perm (B → F) :=
  let f (x : B → F) (k : B) := x k - D.coeff i k * x i
  have h : Function.Involutive f := by
    intro x
    ext k
    simp only [f, D.diagonal]
    ring
  ⟨f, f, h, h⟩

theorem reflect_apply (i : B) (x : B → F) (k : B) :
    D.reflect i x k = x k - D.coeff i k * x i := rfl

@[simp] theorem reflect_self (i : B) (x : B → F) : D.reflect i x i = -x i := by
  rw [reflect_apply, D.diagonal]
  ring

@[simp] theorem reflect_mul_self (i : B) : D.reflect i * D.reflect i = 1 := by
  ext x k
  exact congrFun ((D.reflect i).left_inv x) k

/-- For a pair i,j this linear form acquires the factor z². -/
private theorem eigen (i j : B) {z : F} (hz : z ≠ 0)
    (hc : D.coeff i j = -(z + z⁻¹)) (x : B → F) :
    ((D.reflect i * D.reflect j) x i + z * (D.reflect i * D.reflect j) x j) =
      z ^ 2 * (x i + z * x j) := by
  rw [Equiv.Perm.mul_apply, reflect_self, D.reflect_apply i, reflect_self,
    D.reflect_apply j,
    D.symmetric j i, hc]
  field_simp
  ring

private theorem eigen_pow (i j : B) {z : F} (hz : z ≠ 0)
    (hc : D.coeff i j = -(z + z⁻¹)) (x : B → F) (n : ℕ) :
    ((D.reflect i * D.reflect j) ^ n) x i + z * ((D.reflect i * D.reflect j) ^ n) x j =
      (z ^ 2) ^ n * (x i + z * x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, D.eigen i j hz hc, ih, pow_succ' (z ^ 2), mul_assoc]

private def invariant (i j k : B) (x : B → F) : F :=
  (4 - D.coeff i j ^ 2) * x k -
    (2 * D.coeff i k - D.coeff i j * D.coeff j k) * x i -
    (2 * D.coeff j k - D.coeff i j * D.coeff i k) * x j

private theorem invariant_pow (i j k : B) (x : B → F) (n : ℕ) :
    D.invariant i j k (((D.reflect i * D.reflect j) ^ n) x) = D.invariant i j k x := by
  have first (y : B → F) : D.invariant i j k (D.reflect i y) = D.invariant i j k y := by
    simp only [invariant, reflect_apply, D.diagonal]
    ring
  have second (y : B → F) : D.invariant i j k (D.reflect j y) = D.invariant i j k y := by
    simp only [invariant, reflect_apply, D.diagonal, D.symmetric j i]
    ring
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, first, second, ih]

private theorem pow_eq_one_iff (i j : B) (h : 1 < M i j)
    {z : F} (hz : IsPrimitiveRoot z (2 * M i j)) (hc : D.coeff i j = -(z + z⁻¹))
    (n : ℕ) : (D.reflect i * D.reflect j) ^ n = 1 ↔ M i j ∣ n := by
  classical
  have hij : i ≠ j := by rintro rfl; simp at h
  have hz0 := hz.ne_zero (by omega)
  have hroot : IsPrimitiveRoot (z ^ 2) (M i j) :=
    IsPrimitiveRoot.pow (by omega : 0 < 2 * M i j) hz rfl
  have hne : z ≠ z⁻¹ := by
    intro he
    exact hroot.ne_one h (by rw [sq]; exact (congrArg (z * ·) he).trans (mul_inv_cancel₀ hz0))
  have hdet : 4 - D.coeff i j ^ 2 ≠ 0 := by
    have e : 4 - D.coeff i j ^ 2 = -(z - z⁻¹) ^ 2 := by
      rw [hc]
      field_simp
      ring
    rw [e]
    exact neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hne))
  rw [← hroot.pow_eq_one_iff_dvd]
  constructor
  · intro he
    have e := D.eigen_pow i j hz0 hc (fun k ↦ if k = i then 1 else 0) n
    rw [he] at e
    simpa [hij.symm] using e.symm
  · intro he
    ext x k
    let y := ((D.reflect i * D.reflect j) ^ n) x
    have h₁ : y i + z * y j = x i + z * x j := by
      rw [show y = _ from rfl, D.eigen_pow i j hz0 hc, he, one_mul]
    have hz' : (z⁻¹ ^ 2) ^ n = 1 := by rw [inv_pow, inv_pow, he, inv_one]
    have h₂ : y i + z⁻¹ * y j = x i + z⁻¹ * x j := by
      have hc' : D.coeff i j = -(z⁻¹ + z⁻¹⁻¹) := by rw [hc, inv_inv, add_comm]
      rw [show y = _ from rfl, D.eigen_pow i j (inv_ne_zero hz0) hc', hz', one_mul]
    have hj : y j = x j := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination h₁ - h₂
    have hi : y i = x i := by rw [hj] at h₁; exact add_right_cancel h₁
    have ha : D.invariant i j k y = D.invariant i j k x := D.invariant_pow i j k x n
    rw [invariant, invariant, hi, hj] at ha
    exact mul_left_cancel₀ hdet (sub_left_inj.mp (sub_left_inj.mp ha))

/-- A finite Coxeter label is the exact order of the product of
the corresponding reflections. -/
theorem orderOf_reflect_mul (i j : B) (h : M i j ≠ 0) :
    orderOf (D.reflect i * D.reflect j) = M i j := by
  by_cases hij : i = j
  · subst j; simp
  have hm : 1 < M i j := by have := M.off_diagonal i j hij; omega
  obtain ⟨z, hz, hc⟩ := D.pair i j hm
  exact Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr ((D.pow_eq_one_iff i j hm hz hc _).mpr dvd_rfl))
    ((D.pow_eq_one_iff i j hm hz hc _).mp (pow_orderOf_eq_one _))

theorem isLiftable : M.IsLiftable D.reflect := by
  intro i j
  by_cases h : M i j = 0
  · rw [h, pow_zero]
  · exact orderOf_dvd_iff_pow_eq_one.mp (D.orderOf_reflect_mul i j h).dvd

/-- The representation on coordinate vectors given by the chosen coefficients. -/
def representation (cs : CoxeterSystem M W) : W →* Equiv.Perm (B → F) :=
  cs.lift ⟨D.reflect, D.isLiftable⟩

@[simp]
theorem representation_simple (cs : CoxeterSystem M W) (i : B) :
    D.representation cs (cs.simple i) = D.reflect i :=
  cs.lift_apply_simple D.isLiftable i

theorem preservesFiniteExponents (cs : CoxeterSystem M W) :
    cs.PreservesFiniteExponents (D.representation cs) := by
  intro i j h
  rw [representation_simple, representation_simple, D.orderOf_reflect_mul i j h]

end CoxeterSystem.ReflectionData
