/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.WeightedLength
public import Mathlib.GroupTheory.PGroup

/-!
# The first Grigorchuk group is a 2-group

**Sources.** [*What is the Grigorchuk group?*,
Theorem 7 and Exercise 8](https://math.osu.edu/sites/math.osu.edu/files/What_is_2019_Grigorchuk_Group.pdf#page=3)
and Bartholdi, [Proposition 4.2](https://arxiv.org/pdf/math/0012108#page=3).
We rotate a word to begin with the root swap. The weighted estimate
then contracts even when squaring joins the two sections.
-/

public section

open InfiniteBinaryTree InfiniteBinaryTree.TreeAut

namespace Grigorchuk

theorem eval_rotate (u v : Word) : IsConj (eval (u ++ v)) (eval (v ++ u)) := by
  rw [eval_append, eval_append]
  exact isConj_iff.mpr ⟨eval v, by rw [← mul_assoc, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- For a root swap we need the two products in opposite orders. -/
theorem square_phi_swap (x y : TreeAut) :
    (phi x y * swapRoot) ^ 2 = phi (x * y) (y * x) := by
  rw [pow_two, mul_assoc, ← mul_assoc swapRoot, swapRoot_mul_phi_mul_swapRoot, phi_mul]

/-- A common exponent for all words of a given combined section cost
gives twice that exponent for the parent. -/
theorem eval_pow_of_sections (w : Word) {n : ℕ}
    (h : ∀ t, cost t ≤ sectionCost w → eval t ^ n = 1) : eval w ^ (2 * n) = 1 := by
  rw [eval_sections]
  cases he : (sections w).1
  · change (phi _ _ * 1) ^ (2 * n) = 1
    rw [mul_one, mul_comm 2, pow_mul, phi_pow,
      h _ (Nat.le_add_right _ _), h _ (Nat.le_add_left _ _), phi_one, one_pow]
  · change (phi _ _ * swapRoot) ^ (2 * n) = 1
    rw [pow_mul, square_phi_swap, phi_pow, ← eval_append, ← eval_append,
      h _ (by rw [cost_append]; exact le_rfl),
      h _ (by rw [cost_append, Nat.add_comm]; exact le_rfl), phi_one]

private theorem reduced_cases (w : Word) (hw : Reduced w) :
    w = [] ∨ (∃ l, w = [l]) ∨ ∃ u v : Word, w = u ++ .a :: v := by
  rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨x, rfl⟩)
  right
  right
  change x.isA ≠ y.isA ∧ _ at hw
  by_cases hx : x = .a
  · exact ⟨[], y :: t, by rw [hx]; rfl⟩
  have hy : y = .a := by cases x <;> cases y <;> simp_all [Letter.isA]
  exact ⟨[x], t, by rw [hy]; rfl⟩

/-- A uniform exponent for a weighted ball. No minimisation over words is needed. -/
theorem eval_pow_two_of_cost (w : Word) (k : ℕ) (hk : cost w * 5 ^ k < 6 ^ k) :
    eval w ^ (2 ^ k : ℕ) = 1 := by
  induction k generalizing w with
  | zero =>
    simp only [pow_zero, mul_one] at hk
    have hw := (cost_bounds w).1
    rw [List.length_eq_zero_iff.mp (show w.length = 0 by omega), eval_nil, one_pow]
  | succ k ih =>
    have hc := cost_reduce_le w
    rw [← eval_reduce w, pow_succ' 2]
    rcases reduced_cases _ (reduced_reduce w) with h | ⟨l, h⟩ | ⟨u, v, h⟩
    · rw [h, eval_nil, one_pow]
    · rw [h, pow_mul, pow_two]
      simp
    rw [h] at hc ⊢
    apply isConj_one_left.mp
    have hr := (eval_rotate u (.a :: v)).pow (2 * 2 ^ k)
    rw [List.cons_append, eval_cons, ← eval_reduce (v ++ u), ← eval_cons] at hr
    refine hr.trans ?_
    rw [isConj_one_left]
    apply eval_pow_of_sections
    intro t ht
    apply ih
    have hb := sectionCost_rotate u v
    have hm : 6 * cost t ≤ 5 * cost w := by omega
    apply Nat.lt_of_mul_lt_mul_left (a := 6)
    rw [← Nat.mul_assoc]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hm)
    rwa [Nat.mul_comm 5, Nat.mul_assoc, ← pow_succ', ← pow_succ']

theorem eval_pow_two_of_cost_lt (w : Word) (m : ℕ) (h : cost w < 2 ^ m) :
    eval w ^ (2 ^ (4 * m) : ℕ) = 1 := by
  apply eval_pow_two_of_cost
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by decide : 2 * 5 ^ 4 ≤ 6 ^ 4) m

theorem isPGroup : IsPGroup 2 G := by
  rw [isPGroup_iff_pow_pow_eq_one]
  intro g
  obtain ⟨w, hw⟩ := mem_G_iff.mp g.property
  refine ⟨4 * cost w, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, ← hw]
  exact eval_pow_two_of_cost_lt w _ (cost w).lt_two_pow_self

theorem orderOf_eq_pow_two (g : G) : ∃ n : ℕ, orderOf g = 2 ^ n :=
  (IsPGroup.iff_orderOf.mp isPGroup) g

end Grigorchuk
