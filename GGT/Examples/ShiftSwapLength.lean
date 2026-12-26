/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.ShiftSwapTrace

/-!
# The length of a cycle on consecutive integers

**Source.** J. O. Button,
[proof of Theorem 2.9](https://arxiv.org/pdf/2603.06139#page=11),
uses cycles of prime order in the second Houghton group. For the cycle of
length `n + 2` on consecutive integers we prove that its length in the two
generators is `3 * n + 1`. Each of its nonidentity powers costs at least as much.
-/

@[expose] public section

namespace ShiftSwap

/-- The signed word `(bt)^n b t^(-n)` with `b` the swap and `t` the right shift. -/
def cycleWord : ℕ → List (Bool × Bool)
  | 0 => [(true, true)]
  | n + 1 => [(true, true), (false, true)] ++ cycleWord n ++ [(false, false)]

@[simp] theorem length_cycleWord (n : ℕ) : (cycleWord n).length = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycleWord, List.length_append, List.length_append, ih]
    simp
    omega

private theorem map_formPerm (f : Equiv.Perm ℤ) (v : List ℤ) :
    f * v.formPerm * f⁻¹ = (v.map f).formPerm := by
  induction v with
  | nil => simp
  | cons a v ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [List.formPerm_cons_cons, ← mul_assoc, Equiv.mul_swap_eq_swap_mul,
        mul_assoc, mul_assoc, ← mul_assoc f, ih]
      simp only [List.map_cons, List.formPerm_cons_cons]

private theorem cycle_step (n : ℕ) :
    cycle (n + 2) = letter true * letter false * cycle (n + 1) * (letter false)⁻¹ := by
  rw [mul_assoc, mul_assoc, ← mul_assoc (letter false), cycle, cycle, map_formPerm]
  have he : (List.range (n + 2)).map (Nat.cast : ℕ → ℤ) =
      0 :: (((List.range (n + 1)).map Nat.cast).map (letter false)) := by
    rw [List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, letter]
  rw [he, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.cast_zero, letter, Equiv.coe_addRight, zero_add,
    List.formPerm_cons_cons]

theorem wordProd_cycleWord (n : ℕ) :
    (generators.wordProd (cycleWord n)).val = cycle (n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycleWord, generators.wordProd_append, generators.wordProd_append,
      Subgroup.coe_mul, Subgroup.coe_mul, ih, cycle_step (n + 1)]
    simp [Group.Generators.wordProd_cons, generators]

theorem cycle_pow_eq_one (m : ℕ) : cycle m ^ m = 1 := by
  let v := (List.range m).map (Nat.cast : ℕ → ℤ)
  have hv : v.Nodup := List.nodup_range.map Nat.cast_injective
  simpa [v, cycle] using v.formPerm_pow_length_eq_one_of_nodup hv

private theorem fixes_tail (m k : ℕ) {z : ℤ} (hz : (m : ℤ) ≤ z) :
    (cycle m ^ k) z = z := by
  apply Equiv.Perm.pow_apply_eq_self_of_apply_eq_self
  apply List.formPerm_apply_of_notMem
  intro h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

private theorem cycle_pow_apply {m i k : ℕ} (h : i + k < m) :
    (cycle m ^ k) (i : ℤ) = (i + k : ℕ) := by
  let v := (List.range m).map (Nat.cast : ℕ → ℤ)
  have hv : v.Nodup := List.nodup_range.map Nat.cast_injective
  have hi : i < v.length := by simp [v]; omega
  simpa [v, Nat.mod_eq_of_lt h, cycle] using v.formPerm_pow_apply_getElem hv k i hi

/-- Every nontrivial power moves a point across each cut inside the interval. -/
theorem mem_cuts_of_cycle_pow {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    (w : List (Bool × Bool)) (hw : (generators.wordProd w).val = cycle m ^ k)
    {j : ℕ} (hj : j + 1 < m) : (j : ℤ) ∈ cuts w := by
  have hz : displacement w = 0 := by
    apply displacement_eq_zero w (i := w.length + m + 2) (by omega)
    rw [hw, fixes_tail m k (by omega)]
  by_contra hn
  let i := j + 1 - k
  have hi : i + k < m := by dsimp [i]; omega
  have he := preserves_cut w hn (i : ℤ)
  rw [hw, cycle_pow_apply hi, hz] at he
  dsimp [i] at he
  omega

/-- The swaps at `0, …, n` require at least `n + 1` letters, and reaching
the final cut and coming back requires at least `2 * n` more. -/
theorem length_cycle_pow_ge (n : ℕ) {k : ℕ} (hk : 0 < k) (hkm : k < n + 2) :
    3 * n + 1 ≤ generators.wordLength (generators.wordProd (cycleWord n) ^ k) := by
  obtain ⟨w, hw, he⟩ := generators.exists_isGeodesic (generators.wordProd (cycleWord n) ^ k)
  have hc : (generators.wordProd w).val = cycle (n + 2) ^ k := by
    rw [he, Subgroup.coe_pow, wordProd_cycleWord]
  have hz : displacement w = 0 := by
    apply displacement_eq_zero w (i := w.length + n + 2) (by omega)
    rw [hc, fixes_tail (n + 2) k (by omega)]
  have hs : (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ) ⊆ (cuts w).toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have := Finset.mem_range.mp hi
    exact List.mem_toFinset.mpr (mem_cuts_of_cycle_pow hk hkm w hc (by omega))
  have hbound := (Finset.card_le_card hs).trans (cuts w).toFinset_card_le
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hbound
  have h := length_via_cut w (mem_cuts_of_cycle_pow hk hkm w hc (j := n) (by omega))
  rw [hz] at h
  rw [← he, hw.eq]
  omega

theorem isGeodesic_cycleWord (n : ℕ) : generators.IsGeodesic (cycleWord n) := by
  refine le_antisymm (generators.wordLength_wordProd_le _) ?_
  rw [length_cycleWord]
  simpa using length_cycle_pow_ge n (k := 1) (by omega) (by omega)

theorem wordProd_cycleWord_pow (n : ℕ) : generators.wordProd (cycleWord n) ^ (n + 2) = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, wordProd_cycleWord, cycle_pow_eq_one]
  rfl

end ShiftSwap
