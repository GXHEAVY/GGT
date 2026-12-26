/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.DelayedTrace

/-!
# The word problem using only finite approximations to the orders

**Source.** Brieussel and Zheng,
[§2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
use separated switches in a diagonal product. We check a word of length L
at separations up to 2L+1. After that the two switches cannot interact.
At a single site a rotation order exceeding 2L can be replaced by infinity.
-/

@[expose] public section

namespace DelayedCursor

open DihedralGroup Multiplicative

/-- Check whether a reflection parity and integer index give the identity.
Divisibility by zero means that the index itself must be zero. -/
def trivialMark (d : ℕ) (v : Mark) : Bool :=
  !v.1 && decide ((2 * (d : ℤ)) ∣ v.2)

theorem trivialMark_iff (d : ℕ) (v : Mark) :
    trivialMark d v = true ↔ decode (2 * d) v = 1 := by
  obtain ⟨b, z⟩ := v
  cases b <;> simp [trivialMark, decode, -r_zero, one_def, CharP.intCast_eq_zero_iff]

variable (p : ℕ → ℕ) (w : Word)

theorem wordProd_eq_one_iff :
    (generators p).wordProd w = 1 ↔ offset w = 0 ∧
      ∀ n : ℕ, ∀ i : ℤ, trivialMark (p n) (scan w i (i - n)) = true := by
  constructor
  · intro h
    have hx := offset_eq p w 0
    rw [h] at hx
    refine ⟨by simpa using hx.symm, fun n i ↦ ?_⟩
    rw [trivialMark_iff, ← scan_eq p w n i, h]
    rfl
  · rintro ⟨hx, ht⟩
    apply Subtype.ext
    funext n
    apply Subtype.ext
    ext j
    · change (((generators p).wordProd w).val n).val.left (ofAdd j.toAdd) = 1
      rw [scan_eq, ← trivialMark_iff]
      exact ht n _
    · change (((generators p).wordProd w).val n).val.right = 1
      rw [offset_eq, hx, ofAdd_zero]

private theorem exact_at_site (d d' : ℕ) (h : d' = d ∨ d' = 0 ∧ w.length < d)
    (i j : ℤ) :
    trivialMark d' (scan w i j) = trivialMark d (scan w i j) := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  have he : (2 * (d : ℤ)) ∣ (scan w i j).2 ↔ (scan w i j).2 = 0 := by
    refine ⟨fun hd ↦ ?_, fun h₀ ↦ h₀.symm ▸ dvd_zero _⟩
    by_contra hn
    have hh := Int.natAbs_le_of_dvd_ne_zero hd hn
    have hb := scan_bound w i j
    omega
  simp [trivialMark, he]

/-- All positions for a given separation at which a switch could have fired. -/
def sliceTest (d n : ℕ) (w : Word) : Bool :=
  (List.range (2 * w.length + n + 1)).all fun j ↦
    let i := (j : ℤ) - w.length
    trivialMark d (scan w i (i - n))

def test (approx : ℕ → ℕ → ℕ) (w : Word) : Bool :=
  decide (offset w = 0) && (List.range (2 * w.length + 2)).all fun n ↦
    sliceTest (approx n w.length) n w

private theorem sliceTest_iff (d n : ℕ) :
    sliceTest d n w = true ↔ ∀ i : ℤ, trivialMark d (scan w i (i - n)) = true := by
  simp only [sliceTest, List.all_eq_true, List.mem_range]
  refine ⟨fun h i ↦ ?_, fun h j _ ↦ h _⟩
  by_cases hb : -(w.length : ℤ) ≤ i ∧ i ≤ w.length + (n : ℤ)
  · have he := h (i + w.length).toNat (by omega)
    rwa [show ((i + w.length).toNat : ℤ) - w.length = i by omega] at he
  · have hl : w.length < i.natAbs := by omega
    have hr : w.length < (i - n).natAbs := by omega
    have hh := (scan_far_left w i i (i - n) hl hl).2
    have ht := (scan_far_right w i (i - n) (i - n) hr hr).2
    rcases hh with he | he
    · simp [he, trivialMark]
    · simp [he] at ht

private theorem tailTest (h : ∀ i : ℤ, trivialMark (p (2 * w.length + 1))
    (scan w i (i - ↑(2 * w.length + 1))) = true)
    (n : ℕ) (hn : 2 * w.length + 1 ≤ n) (i : ℤ) :
    trivialMark (p n) (scan w i (i - n)) = true := by
  let k := 2 * w.length + 1
  by_cases hi : i ≤ w.length
  · obtain ⟨he, ht⟩ := scan_far_right w i (i - n) (i - k) (by omega) (by unfold k; omega)
    have hh := h i
    rw [← he] at hh
    rcases ht with hf | hf <;> simp [hf, trivialMark] at hh ⊢
  · by_cases hf : i - n < -(w.length : ℤ)
    · have hl : w.length < i.natAbs := by omega
      have hr : w.length < (i - n).natAbs := by omega
      have hh := (scan_far_left w i i (i - n) hl hl).2
      have ht := (scan_far_right w i (i - n) (i - n) hr hr).2
      rcases hh with he | he
      · simp [he, trivialMark]
      · simp [he] at ht
    let j := i - n + k
    obtain ⟨he, ht⟩ := scan_far_left w i j (i - n) (by omega) (by unfold j k; omega)
    have hh := h j
    rw [show j - k = i - n by unfold j; omega, ← he] at hh
    rcases ht with hf | hf <;> simp [hf, trivialMark] at hh ⊢

/-- Check the word problem with an approximation that only has to be exact
when the prescribed order is at most the input length. -/
theorem test_iff (approx : ℕ → ℕ → ℕ)
    (ha : ∀ n L, approx n L = p n ∨ (approx n L = 0 ∧ L < p n)) :
    test approx w = true ↔ (generators p).wordProd w = 1 := by
  rw [wordProd_eq_one_iff, test, Bool.and_eq_true, decide_eq_true_iff]
  simp only [List.all_eq_true, List.mem_range, sliceTest_iff, exact_at_site w _ _ (ha _ _)]
  apply and_congr_right
  intro _
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  by_cases hn : n < 2 * w.length + 2
  · exact h n hn
  · exact tailTest p w (h _ (by omega)) n (by omega)

end DelayedCursor
