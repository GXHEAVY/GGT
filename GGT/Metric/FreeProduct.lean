/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.WordLength
public import GGT.Metric.FreeProductMap

/-!
# The word metric on a free product

**Source.** Kevin Whyte, [corollary to Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
We use the combined generating family. The factors embed isometrically,
and Lipschitz bounds on both factors give a bound on the induced map.
-/

@[expose] public section

namespace Group.Generators

open Monoid.Coprod

variable {A B C D ι κ μ ν : Type*} [Group A] [Group B] [Group C] [Group D]
  (P : Generators A ι) (Q : Generators B κ) (R : Generators C μ) (S : Generators D ν)

theorem wordLength_val_le_one (i : ι) : P.wordLength (P.val i) ≤ 1 := by
  simpa using P.wordLength_wordProd_le [(i, true)]

/-- A bound along generator edges controls distances between arbitrary pairs.
The map need not preserve products. -/
theorem wordLength_le_of_steps (f : A → B) {K : ℕ}
    (h : ∀ x i, Q.wordLength ((f x)⁻¹ * f (x * P.val i)) ≤ K) (x y : A) :
    Q.wordLength ((f x)⁻¹ * f y) ≤ K * P.wordLength (x⁻¹ * y) := by
  have aux (w : List (ι × Bool)) (z : A) :
      Q.wordLength ((f z)⁻¹ * f (z * P.wordProd w)) ≤ K * w.length := by
    induction w generalizing z with
    | nil => simp
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      let t := cond b (P.val i) (P.val i)⁻¹
      have ht : Q.wordLength ((f z)⁻¹ * f (z * t)) ≤ K := by
        cases b
        · rw [← Q.wordLength_inv, mul_inv_rev, inv_inv]
          simpa [t] using h (z * (P.val i)⁻¹) i
        · exact h z i
      rw [wordProd_cons, ← mul_assoc z, List.length_cons, Nat.mul_succ, Nat.add_comm]
      have hu := (Q.wordLength_mul_le _ _).trans (Nat.add_le_add ht (ih (z * t)))
      simpa only [mul_assoc, mul_inv_cancel_left] using hu
  obtain ⟨w, hw, he⟩ := P.exists_isGeodesic (x⁻¹ * y)
  have ht := aux w x
  rw [← he, hw.eq]
  rwa [he, mul_inv_cancel_left] at ht

/-- Letters of the two factors, included in the free product. -/
def coprod : Generators (A ∗ B) (ι ⊕ κ) where
  val := Sum.elim (inl ∘ P.val) (inr ∘ Q.val)
  closure_eq_top := by
    rw [Set.Sum.elim_range, Set.range_comp, Set.range_comp, Subgroup.closure_union,
      ← MonoidHom.map_closure, ← MonoidHom.map_closure, P.closure_eq_top, Q.closure_eq_top,
      ← MonoidHom.range_eq_map, ← MonoidHom.range_eq_map, range_inl_sup_range_inr]

@[simp] theorem wordLength_inl (a : A) :
    (P.coprod Q).wordLength (inl a) = P.wordLength a := by
  apply le_antisymm
  · simpa using P.wordLength_map_le (P.coprod Q) inl (C := 1)
      (fun i ↦ (P.coprod Q).wordLength_val_le_one (.inl i)) a
  · have h (i) : P.wordLength (fst ((P.coprod Q).val i)) ≤ 1 := by
      cases i with
      | inl i => simpa [coprod] using P.wordLength_val_le_one i
      | inr i => simp [coprod]
    simpa using (P.coprod Q).wordLength_map_le P fst h (inl a)

@[simp] theorem wordLength_inr (b : B) :
    (P.coprod Q).wordLength (inr b) = Q.wordLength b := by
  apply le_antisymm
  · simpa using Q.wordLength_map_le (P.coprod Q) inr (C := 1)
      (fun i ↦ (P.coprod Q).wordLength_val_le_one (.inr i)) b
  · have h (i) : Q.wordLength (snd ((P.coprod Q).val i)) ≤ 1 := by
      cases i with
      | inl i => simp [coprod]
      | inr i => simpa [coprod] using Q.wordLength_val_le_one i
    simpa using (P.coprod Q).wordLength_map_le Q snd h (inr b)

/-- A generator step uses one factor and costs at most that factor's Lipschitz constant. -/
theorem wordLength_transport_le {f : A → C} {g : B → D} {K L : ℕ}
    (hf : ∀ x y, R.wordLength ((f x)⁻¹ * f y) ≤ K * P.wordLength (x⁻¹ * y))
    (hg : ∀ x y, S.wordLength ((g x)⁻¹ * g y) ≤ L * Q.wordLength (x⁻¹ * y))
    (x y : A ∗ B) :
    (R.coprod S).wordLength ((transport f g x)⁻¹ * transport f g y) ≤
      max K L * (P.coprod Q).wordLength (x⁻¹ * y) := by
  apply (P.coprod Q).wordLength_le_of_steps (R.coprod S) (transport f g)
  intro z i
  cases i with
  | inl i =>
    change (R.coprod S).wordLength ((transport f g z)⁻¹ *
      transport f g (z * inl (P.val i))) ≤ _
    rw [transport_mul_inl, inv_mul_cancel_left, wordLength_inl]
    refine (hf _ _).trans ?_
    rw [inv_mul_cancel_left]
    refine (Nat.mul_le_mul_left K (P.wordLength_val_le_one i)).trans ?_
    rw [Nat.mul_one]
    exact le_max_left _ _
  | inr i =>
    change (R.coprod S).wordLength ((transport f g z)⁻¹ *
      transport f g (z * inr (Q.val i))) ≤ _
    rw [transport_mul_inr, inv_mul_cancel_left, wordLength_inr]
    refine (hg _ _).trans ?_
    rw [inv_mul_cancel_left]
    refine (Nat.mul_le_mul_left L (Q.wordLength_val_le_one i)).trans ?_
    rw [Nat.mul_one]
    exact le_max_right _ _

end Group.Generators
