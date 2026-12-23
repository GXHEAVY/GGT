/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Comparison
public import GGT.Growth.Polynomial

/-!
# Growth type and polynomial degree

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.2.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=137).
We compare polynomial degrees by testing a single sufficiently large integer radius.
-/

public section

variable {v w : ℕ → ℕ} {d e : ℕ}

/-- Growth domination forces the same ordering on polynomial degrees. -/
theorem GrowthLE.degree_le (h : GrowthLE v w) (hw : Monotone w) (hp : ∀ r, 0 < w r)
    (hv : HasPolynomialGrowthOfDegree v d) (hk : HasPolynomialGrowthOfDegree w e) :
    d ≤ e := by
  obtain ⟨A, B, hA, hB, h⟩ := h.exists_mul_bound hw hp
  obtain ⟨a, _, _, _, hv⟩ := hv
  obtain ⟨_, b, _, _, hk⟩ := hk
  by_contra! he
  let K := a * (A * (b * B ^ e))
  let r := K + 1
  have hr : 0 < r := Nat.succ_pos _
  have hle : r ^ e * r ≤ r ^ e * K := by
    calc
      _ = r ^ (e + 1) := (pow_succ _ _).symm
      _ ≤ r ^ d := Nat.pow_le_pow_right hr he
      _ ≤ a * v r := (hv r hr).1
      _ ≤ a * (A * w (B * r)) := Nat.mul_le_mul_left _ (h r)
      _ ≤ a * (A * (b * (B * r) ^ e)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (hk _ (Nat.mul_pos hB hr)).2)
      _ = r ^ e * K := by rw [mul_pow]; dsimp [K]; ac_rfl
  exact (Nat.not_succ_le_self K) (Nat.le_of_mul_le_mul_left hle (pow_pos hr e))

theorem GrowthLE.subexponential (h : GrowthLE v w) (hw : Monotone w) (hp : ∀ r, 0 < w r)
    (hk : HasSubexponentialGrowth w) : HasSubexponentialGrowth v := by
  obtain ⟨A, _, _, hB, h⟩ := h.exists_mul_bound hw hp
  exact ((hk.comp_mul hB).const_mul A).mono h

theorem GrowthEquiv.polynomialGrowth (h : GrowthEquiv v w)
    (hv : Monotone v) (hp : ∀ r, 0 < v r) (hw : Monotone w) (hq : ∀ r, 0 < w r)
    (hd : HasPolynomialGrowthOfDegree v d) : HasPolynomialGrowthOfDegree w d := by
  obtain ⟨_, _, hA, hB, h₁⟩ := h.1.exists_mul_bound hw hq
  obtain ⟨_, _, hC, hD, h₂⟩ := h.2.exists_mul_bound hv hp
  exact hd.of_comparison hw hq hA hB hC hD h₁ h₂

/-- A single counting function cannot have two different polynomial degrees. -/
theorem HasPolynomialGrowthOfDegree.unique (hd : HasPolynomialGrowthOfDegree v d)
    (he : HasPolynomialGrowthOfDegree v e) (hv : Monotone v) (hp : ∀ r, 0 < v r) : d = e :=
  le_antisymm ((GrowthLE.refl hv).degree_le hv hp hd he)
    ((GrowthLE.refl hv).degree_le hv hp he hd)
