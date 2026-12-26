/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampOrbit
public import GGT.Examples.ShiftSwapLength
public import GGT.Growth.LampProduct

/-!
# The first shortcut can occur at a quadratic window length

**Sources.** J. O. Button,
[proof of Theorem 2.9](https://arxiv.org/pdf/2603.06139#page=11),
gives the cursor generators. Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26), separate lamp
and travel costs. Our periods in a fixed three-generator group have length
`L = 3 * n + 2`, stable length one and first failing window
`L * (L + 4) / 3 + 1`. Thus no fixed multiple of the period length guarantees
a uniformly positive fraction of that length as stable speed.
-/

@[expose] public section

namespace ShiftSwap

open RestrictedWreath.LampOrbit

/-- The shift, the adjacent swap and one unit lamp adjustment. -/
noncomputable def lamps : Group.Generators
    (RestrictedWreath (Multiplicative ℤ) group) (Unit ⊕ Bool) :=
  RestrictedWreath.generators Int.unitStep generators

/-- Adjust once and send the cursor through a cycle of length `n + 2`. -/
def lampPeriod (n : ℕ) := period (cycleWord n)

@[simp] theorem length_lampPeriod (n : ℕ) : (lampPeriod n).length = 3 * n + 2 := by
  rw [lampPeriod, length_period, length_cycleWord]

private theorem cycle_bound (n k : ℕ) (hk : 0 < k) (hkm : k < n + 2) :
    (cycleWord n).length ≤ generators.wordLength (generators.wordProd (cycleWord n) ^ k) := by
  rw [length_cycleWord]
  exact length_cycle_pow_ge n hk hkm

@[simp] theorem stableWordLength_lampPeriod (n : ℕ) :
    lamps.stableWordLength (lamps.wordProd (lampPeriod n)) = 1 := by
  exact stableWordLength_period generators (m := n + 2) (u := cycleWord n)
    (by omega) (by rw [length_cycleWord]; omega) (wordProd_cycleWord_pow n) (cycle_bound n)

theorem lampPeriod_hasLocalPowers_iff (n k : ℕ) :
    lamps.HasLocalPowers k (lampPeriod n) ↔ k ≤ (n + 2) * (lampPeriod n).length := by
  exact hasLocalPowers_iff generators (m := n + 2) (u := cycleWord n)
    (by omega) (by rw [length_cycleWord]; omega) (wordProd_cycleWord_pow n) (cycle_bound n) k

/-- In terms of the period length alone, the last passing window is quadratic. -/
theorem lampPeriod_quadratic (n k : ℕ) :
    lamps.HasLocalPowers k (lampPeriod n) ↔
      k ≤ (lampPeriod n).length * ((lampPeriod n).length + 4) / 3 := by
  rw [lampPeriod_hasLocalPowers_iff, length_lampPeriod,
    show 3 * n + 2 + 4 = (n + 2) * 3 by omega, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0 < 3), Nat.mul_comm (n + 2)]

/-- The example is of infinite order. -/
theorem lampPeriod_infinite_order (n : ℕ) :
    ¬ IsOfFinOrder (lamps.wordProd (lampPeriod n)) := by
  rintro h
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hl := lamps.stableWordLength_le_div (lamps.wordProd (lampPeriod n)) hk.ne'
  norm_num [he] at hl

/-- Given any number of complete periods to test, the ratio of stable speed to
period length can be arbitrarily small despite every tested window being shortest. -/
theorem exists_small_ratio (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, lamps.HasLocalPowers (c * (lampPeriod n).length) (lampPeriod n) ∧
      lamps.stableWordLength (lamps.wordProd (lampPeriod n)) / (lampPeriod n).length < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k + c, (lampPeriod_hasLocalPowers_iff _ _).mpr
    (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  rw [stableWordLength_lampPeriod, length_lampPeriod, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hk
  have h : k ≤ 3 * (k + c) + 2 := by omega
  rw [mul_comm ε]
  exact hk.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hε.le)

/-- The product itself admits no proper root. -/
theorem pow_ne_lampPeriod (n : ℕ) {m : ℕ} (hm : 1 < m)
    (y : RestrictedWreath (Multiplicative ℤ) group) :
    y ^ m ≠ lamps.wordProd (lampPeriod n) := by
  apply RestrictedWreath.pow_ne_of_lampProduct_unitStep _ hm
  rw [lamps, lampPeriod, wordProd_period]
  simp

/-- In particular there is no shorter repeating block in the signed period. -/
theorem replicate_ne_lampPeriod (n : ℕ) {m : ℕ} (hm : 1 < m)
    (v : List ((Unit ⊕ Bool) × Bool)) :
    (List.replicate m v).flatten ≠ lampPeriod n := by
  intro he
  apply pow_ne_lampPeriod n hm (lamps.wordProd v)
  rw [← lamps.wordProd_repeatedWord, he]

end ShiftSwap
