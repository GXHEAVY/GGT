/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.QuasiIsometry

/-!
# Intermediate growth from a lower bound by a square

**Sources.** Mann, [*How Groups Grow*,
Chapter 10](https://doi.org/10.1017/CBO9781139095129.011),
and Bartholdi, [*The growth of Grigorchuk's torsion group*,
§2](https://arxiv.org/pdf/math/0012108#page=2). Our lower bound requires eventual
domination of every polynomial, even after multiplying it by an arbitrary constant.
-/

@[expose] public section

open Filter

/-- Every polynomial is eventually smaller than the count. -/
def HasSuperpolynomialGrowth (v : ℕ → ℕ) : Prop :=
  ∀ d C : ℕ, ∀ᶠ n in atTop, C * n ^ d < v n

/-- Faster than every polynomial and slower than every exponential of base above one. -/
def HasIntermediateGrowth (v : ℕ → ℕ) : Prop :=
  HasSuperpolynomialGrowth v ∧ HasSubexponentialGrowth v

variable {v w : ℕ → ℕ}

theorem GrowthLE.eventually_pow_lt (h : GrowthLE v w) (hw : Monotone w) (hp : ∀ n, 0 < w n)
    {d : ℕ} (hv : ∀ C : ℕ, ∀ᶠ n in atTop, C * n ^ d < v n) (C : ℕ) :
    ∀ᶠ n in atTop, C * n ^ d < w n := by
  obtain ⟨A, B, _, hB, h⟩ := h.exists_mul_bound hw hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv (A * C * (2 * B) ^ d))
  filter_upwards [eventually_ge_atTop (N * B), eventually_ge_atTop B] with n hn hb
  have hi := hN (n / B) ((Nat.le_div_iff_mul_le hB).mpr hn)
  have hs : n ≤ 2 * B * (n / B) := by
    rw [Nat.mul_assoc, two_mul]
    have := Nat.mod_add_div n B
    have := Nat.mod_lt n hB
    have := Nat.le_mul_of_pos_right B (Nat.div_pos hb hB)
    omega
  apply lt_of_mul_lt_mul_left' (a := A)
  calc
    A * (C * n ^ d) ≤ A * (C * (2 * B * (n / B)) ^ d) :=
      Nat.mul_le_mul_left A (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs d))
    _ = A * C * (2 * B) ^ d * (n / B) ^ d := by rw [mul_pow]; ac_rfl
    _ < v (n / B) := hi
    _ ≤ A * w (B * (n / B)) := h _
    _ ≤ A * w n := Nat.mul_le_mul_left A (hw (Nat.mul_div_le n B))

theorem GrowthLE.superpolynomial (h : GrowthLE v w) (hw : Monotone w) (hp : ∀ n, 0 < w n)
    (hv : HasSuperpolynomialGrowth v) : HasSuperpolynomialGrowth w :=
  fun d ↦ h.eventually_pow_lt hw hp (hv d)

/-- Comparing a square with the original count raises the lower degree
one step at a time, using the linear lower bound on the other factor. -/
theorem HasSuperpolynomialGrowth.of_square (hm : Monotone v) (hl : ∀ n, n < v n)
    (hs : GrowthLE (fun n ↦ v n ^ 2) v) : HasSuperpolynomialGrowth v := by
  intro d
  induction d with
  | zero =>
    intro C
    filter_upwards [eventually_ge_atTop C] with n hn
    simpa using hn.trans_lt (hl n)
  | succ d ih =>
    apply hs.eventually_pow_lt hm (fun n ↦ Nat.zero_lt_of_lt (hl n))
    intro C
    filter_upwards [ih C] with n hn
    rw [pow_succ, ← Nat.mul_assoc, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt hn (hl n)

theorem HasSuperpolynomialGrowth.not_polynomial (h : HasSuperpolynomialGrowth v) (d : ℕ) :
    ¬HasPolynomialGrowthOfDegree v d := by
  rintro ⟨_, C, _, _, hu⟩
  obtain ⟨n, hn, hp⟩ := ((h d C).and (eventually_ge_atTop 1)).exists
  exact hn.not_ge (hu n hp).2

theorem GrowthEquiv.intermediate (h : GrowthEquiv v w) (hv : Monotone v) (hp : ∀ n, 0 < v n)
    (hw : Monotone w) (hq : ∀ n, 0 < w n) (h₀ : HasIntermediateGrowth v) :
    HasIntermediateGrowth w :=
  ⟨h.1.superpolynomial hw hq h₀.1, h.2.subexponential hv hp h₀.2⟩

theorem Group.Generators.intermediate_iff_of_quasiIsometry {G H ι κ : Type*}
    [Group G] [Group H] [Finite ι] [Finite κ] (P : Generators G ι) (Q : Generators H κ)
    {f : G → H} (hf : P.IsQuasiIsometry Q f) :
    HasIntermediateGrowth P.wordGrowth ↔ HasIntermediateGrowth Q.wordGrowth := by
  have h := P.growthEquiv_of_quasiIsometry Q hf
  exact ⟨h.intermediate P.wordGrowth_mono P.wordGrowth_pos Q.wordGrowth_mono Q.wordGrowth_pos,
    h.symm.intermediate Q.wordGrowth_mono Q.wordGrowth_pos P.wordGrowth_mono P.wordGrowth_pos⟩
