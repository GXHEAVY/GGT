/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.DelayedCursor
import Mathlib.Tactic.FinCases

/-!
# Reading a dihedral diagonal product at a single site

**Source.** Brieussel and Zheng,
[§2.1, pp. 11–14](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11),
place two switches at different offsets. We evaluate the lamp over the
integers before reducing the rotation index modulo its order.
-/

@[expose] public section

namespace DelayedCursor

open RestrictedWreath DihedralGroup Multiplicative

abbrev Word := List (Fin 3 × Bool)

/-- Reflection parity and integer coordinate. -/
abbrev Mark := Bool × ℤ

def reflect (e : ℤ) (v : Mark) : Mark :=
  (!v.1, if v.1 then v.2 - e else e + v.2)

def decode (m : ℕ) (v : Mark) : DihedralGroup m :=
  if v.1 then sr v.2 else r v.2

theorem decode_reflect (m : ℕ) (e : ℤ) (v : Mark) :
    decode m (reflect e v) = sr e * decode m v := by
  obtain ⟨b, z⟩ := v
  cases b <;> simp [reflect, decode]

def offset : Word → ℤ
  | [] => 0
  | (0, b) :: w => (if b then 1 else -1) + offset w
  | (_, _) :: w => offset w

/-- The arguments are distances from the two switch positions to the query. -/
def scan : Word → ℤ → ℤ → Mark
  | [], _, _ => (false, 0)
  | (0, true) :: w, i, j => scan w (i - 1) (j - 1)
  | (0, false) :: w, i, j => scan w (i + 1) (j + 1)
  | (1, _) :: w, i, j => if i = 0 then reflect 1 (scan w i j) else scan w i j
  | (2, _) :: w, i, j => if j = 0 then reflect 0 (scan w i j) else scan w i j

theorem scan_bound (w : Word) (i j : ℤ) : (scan w i j).2.natAbs ≤ w.length := by
  induction w generalizing i j with
  | nil => simp [scan]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    have h₀ := ih i j
    have h₁ := ih (i + 1) (j + 1)
    have h₂ := ih (i - 1) (j - 1)
    fin_cases a
    · cases b
      · exact Nat.le_succ_of_le h₁
      · exact Nat.le_succ_of_le h₂
    · by_cases hi : i = 0
      · simp only [List.length_cons, scan, hi, ↓reduceIte, reflect]
        rw [hi] at h₀
        split <;> omega
      · simpa [scan, hi] using Nat.le_succ_of_le h₀
    · by_cases hj : j = 0
      · simpa [scan, hj, reflect] using Nat.le_succ_of_le h₀
      · simpa [scan, hj] using Nat.le_succ_of_le h₀

variable (p : ℕ → ℕ) (w : Word) (n : ℕ)
local notation "C" => generators p

theorem offset_eq :
    (((C).wordProd w).val n).val.right = ofAdd (offset w) := by
  induction w with
  | nil => simp [offset]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    rw [← List.singleton_append, Group.Generators.wordProd_append]
    change (((C).wordProd [(a, b)]).val n).val.right *
      (((C).wordProd w).val n).val.right = _
    rw [ih, List.singleton_append]
    fin_cases a <;> cases b <;> simp [offset, generators, letter, ofAdd_add, ofAdd_neg]

theorem scan_eq (i : ℤ) :
    (((C).wordProd w).val n).val.left (ofAdd i) =
      decode (2 * p n) (scan w i (i - n)) := by
  induction w generalizing i with
  | nil => simp [scan, decode]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    rw [← List.singleton_append, Group.Generators.wordProd_append]
    let x := ((C).wordProd [(a, b)]).val n
    change x.val.left (ofAdd i) *
      (((C).wordProd w).val n).val.left (x.val.right⁻¹ * ofAdd i) = _
    rw [List.singleton_append]
    generalize ((C).wordProd w).val n = y at ih ⊢
    fin_cases a
    · cases b <;> simp [x, generators, letter, scan, ← ofAdd_neg, ← ofAdd_add,
        ih, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    · have hz : y.val.left 1 = decode (2 * p n) (scan w 0 (-↑n)) := by simpa using ih 0
      by_cases hi : i = 0 <;> cases b <;>
        simp [x, generators, letter, scan, hi, ih, hz, decode_reflect, ofAdd_eq_one]
    · by_cases hi : i = n <;> cases b <;>
        simp [x, generators, letter, scan, sub_eq_zero, hi, ih, decode_reflect]

theorem scan_far_left (i i' j : ℤ) (ha : w.length < i.natAbs) (hb : w.length < i'.natAbs) :
    scan w i j = scan w i' j ∧ (scan w i j = (false, 0) ∨ scan w i j = (true, 0)) := by
  induction w generalizing i i' j with
  | nil => simp [scan]
  | cons a w ih =>
    rw [List.length_cons] at ha hb
    obtain ⟨a, b⟩ := a
    fin_cases a
    · cases b
      · exact ih (i + 1) (i' + 1) (j + 1) (by omega) (by omega)
      · exact ih (i - 1) (i' - 1) (j - 1) (by omega) (by omega)
    · simpa [scan, show i ≠ 0 by omega, show i' ≠ 0 by omega] using
        ih i i' j (by omega) (by omega)
    · obtain ⟨he, ht⟩ := ih i i' j (by omega) (by omega)
      by_cases h : j = 0
      · subst j
        rcases ht with ht | ht <;> simp [scan, ← he, ht, reflect]
      · simpa [scan, h] using And.intro he ht

theorem scan_far_right (i j j' : ℤ) (ha : w.length < j.natAbs) (hb : w.length < j'.natAbs) :
    scan w i j = scan w i j' ∧ (scan w i j = (false, 0) ∨ scan w i j = (true, 1)) := by
  induction w generalizing i j j' with
  | nil => simp [scan]
  | cons a w ih =>
    rw [List.length_cons] at ha hb
    obtain ⟨a, b⟩ := a
    fin_cases a
    · cases b
      · exact ih (i + 1) (j + 1) (j' + 1) (by omega) (by omega)
      · exact ih (i - 1) (j - 1) (j' - 1) (by omega) (by omega)
    · obtain ⟨he, ht⟩ := ih i j j' (by omega) (by omega)
      by_cases h : i = 0
      · subst i
        rcases ht with ht | ht <;> simp [scan, ← he, ht, reflect]
      · simpa [scan, h] using And.intro he ht
    · simpa [scan, show j ≠ 0 by omega, show j' ≠ 0 by omega] using
        ih i j j' (by omega) (by omega)

end DelayedCursor
