/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.WordProblem

/-!
# Weighted contraction for Grigorchuk words

**Source.** Laurent Bartholdi, [*The growth of Grigorchuk's torsion group*,
Lemma 4.1 and Proposition 4.2](https://arxiv.org/pdf/math/0012108#page=3).
We use integer weights 3, 3, 2, 1 and the weaker contraction factor 5/6.
The estimate holds on reduced words for both root permutations.
-/

@[expose] public section

namespace Grigorchuk

def Letter.cost : Letter → ℕ
  | .a | .b => 3
  | .c => 2
  | .d => 1

/-- Weighted length of a spelling, before minimising over the group. -/
def cost : Word → ℕ
  | [] => 0
  | x :: w => x.cost + cost w

theorem cost_append (u v : Word) : cost (u ++ v) = cost u + cost v := by
  induction u with
  | nil => simp [cost]
  | cons x u ih => simp [cost, ih, Nat.add_assoc]

theorem cost_bounds (w : Word) : w.length ≤ cost w ∧ cost w ≤ 3 * w.length := by
  induction w with
  | nil => simp [cost]
  | cons x w ih =>
    cases x <;> simp only [cost, Letter.cost, List.length_cons] <;> omega

theorem cost_push_le (x : Letter) (w : Word) : cost (push x w) ≤ x.cost + cost w := by
  cases w with
  | nil => exact le_rfl
  | cons y w =>
    cases x <;> cases y <;> simp [push, Letter.isA, Letter.third, cost, Letter.cost] <;> omega

theorem cost_reduce_le (w : Word) : cost (reduce w) ≤ cost w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih => exact (cost_push_le x _).trans (Nat.add_le_add_left ih _)

/-- Combined cost of the two section words. -/
def sectionCost (w : Word) : ℕ := cost (sections w).2.1 + cost (sections w).2.2

theorem sectionCost_cons (x : Letter) (w : Word) :
    sectionCost (x :: w) = cost x.left + cost x.right + sectionCost w := by
  cases x <;> simp [sectionCost, sections, Letter.isA, Letter.left,
    Letter.right, cost] <;> omega

/-- The unpaired letter at the start can cost us at most one extra a. -/
private theorem contraction_cons {x : Letter} {w : Word} (hw : Reduced (x :: w)) :
    6 * sectionCost (x :: w) ≤ 5 * (cost (x :: w) + if x.isA then 0 else 3) := by
  induction w generalizing x with
  | nil => cases x <;> decide
  | cons y w ih =>
    change x.isA ≠ y.isA ∧ Reduced (y :: w) at hw
    have h := ih hw.2
    rw [sectionCost_cons, cost]
    cases x <;> simp only [Letter.isA, Bool.false_eq_true, ite_true, ite_false, Letter.cost,
      Letter.left, Letter.right, cost] at hw h ⊢ <;> split at h <;> simp_all <;> omega

theorem sectionCost_le {w : Word} (hw : Reduced w) :
    6 * sectionCost w ≤ 5 * (cost w + 3) := by
  cases w with
  | nil => decide
  | cons x w =>
    have h := contraction_cons hw
    split at h <;> omega

/-- Rotating to start with a and reducing the tail removes the additive error. -/
theorem sectionCost_rotate (u v : Word) :
    6 * sectionCost (.a :: reduce (v ++ u)) ≤ 5 * cost (u ++ .a :: v) := by
  have h := sectionCost_le (reduced_reduce (v ++ u))
  have hr := cost_reduce_le (v ++ u)
  rw [cost_append] at hr
  rw [sectionCost_cons, cost_append]
  simp only [Letter.left, Letter.right, cost, Letter.cost]
  omega

end Grigorchuk
