/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Comparison
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General growth functions and the order on growth types

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 5.2.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=137).
Increasing means nondecreasing, so step functions are allowed. The preorder
on these maps is affine domination. Mathlib's antisymmetrization quotients
by mutual domination.
-/

@[expose] public section

open NNReal

/-- A generalised growth function, with no continuity condition. -/
structure GrowthFunction where
  /-- Values on nonnegative real radii. -/
  val : ℝ≥0 → ℝ≥0
  /-- Larger radii do not decrease the value. -/
  mono : Monotone val

namespace GrowthFunction

noncomputable section

instance : CoeFun GrowthFunction (fun _ ↦ ℝ≥0 → ℝ≥0) := ⟨val⟩

/-- The constants rescale both input and output, and both are strictly positive. -/
def DominatedBy (f g : GrowthFunction) : Prop :=
  ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ ∀ r, f r ≤ a * g (a * r + b) + b

theorem DominatedBy.refl (f : GrowthFunction) : f.DominatedBy f := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun r ↦ ?_⟩
  simp only [one_mul]
  exact (f.mono le_self_add).trans le_self_add

theorem DominatedBy.trans {f g h : GrowthFunction} (hfg : f.DominatedBy g)
    (hgh : g.DominatedBy h) : f.DominatedBy h := by
  obtain ⟨a, b, ha, hb, H⟩ := hfg
  obtain ⟨c, d, hc, hd, K⟩ := hgh
  refine ⟨a * c, c * b + d + (a * d + b), by positivity, by positivity, fun r ↦ ?_⟩
  refine (H r).trans ((add_le_add_left (mul_le_mul_of_nonneg_left (K _) ha.le) b).trans ?_)
  rw [mul_add a, ← mul_assoc, add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (h.mono ?_) (by positivity)) le_add_self
  rw [mul_add, ← mul_assoc, mul_comm c a, add_assoc]
  exact add_le_add_right le_self_add _

instance : Preorder GrowthFunction where
  le := DominatedBy
  le_refl := DominatedBy.refl
  le_trans _ _ _ := DominatedBy.trans

/-- The step extension of an integer count. -/
def step {v : ℕ → ℕ} (h : Monotone v) : GrowthFunction where
  val r := v ⌊(r : ℝ)⌋₊
  mono := fun _ _ hr ↦ Nat.cast_le.mpr (h (Nat.floor_mono (NNReal.coe_le_coe.mpr hr)))

/-- Affine comparison of the step functions agrees with comparison on integers. -/
theorem step_le_step {v w : ℕ → ℕ} (hv : Monotone v) (hw : Monotone w) :
    step hv ≤ step hw ↔ GrowthLE v w := by
  rw [GrowthLE.iff_real hw]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a, b, ha, hb, fun r hr ↦ ?_⟩
    simpa [step]
      using! NNReal.coe_le_coe.mpr (h ⟨r, hr⟩)
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨⟨a, ha.le⟩, ⟨b, hb.le⟩, ha, hb, fun r ↦ NNReal.coe_le_coe.mp ?_⟩
    simpa [step]
      using! h r r.coe_nonneg

/-- The monomial of any nonnegative real degree, including degree zero. -/
def monomial (a : ℝ≥0) : GrowthFunction where
  val r := r ^ (a : ℝ)
  mono := fun _ _ h ↦ NNReal.rpow_le_rpow h a.coe_nonneg

/-- The natural exponential function on nonnegative radii. -/
def exponential : GrowthFunction where
  val r := ⟨Real.exp r, (Real.exp_pos _).le⟩
  mono := fun _ _ h ↦ Real.exp_le_exp.mpr h

end

end GrowthFunction

/-- A growth type is a class under mutual affine domination. -/
abbrev GrowthType := Antisymmetrization GrowthFunction (· ≤ ·)

/-- Pass from a representative to its growth type. -/
def GrowthFunction.type (f : GrowthFunction) : GrowthType :=
  toAntisymmetrization (· ≤ ·) f

theorem GrowthFunction.type_eq_iff {f g : GrowthFunction} :
    f.type = g.type ↔ f ≤ g ∧ g ≤ f :=
  toAntisymmetrization_eq _ _ _

theorem GrowthFunction.step_type_eq_iff {v w : ℕ → ℕ} (hv : Monotone v) (hw : Monotone w) :
    (step hv).type = (step hw).type ↔ GrowthEquiv v w := by
  rw [type_eq_iff, step_le_step, step_le_step]
  rfl

namespace GrowthFunction

theorem type_le_iff {f g : GrowthFunction} : f.type ≤ g.type ↔ f ≤ g := Iff.rfl

theorem mono_pow (d : ℕ) : Monotone (fun n : ℕ ↦ n ^ d) :=
  fun _ _ h ↦ Nat.pow_le_pow_left h _

/-- Rounding down the radius preserves the type of each integral power. -/
theorem step_pow_type (d : ℕ) : (step (mono_pow d)).type = (monomial d).type := by
  apply type_eq_iff.mpr
  constructor
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun r ↦ ?_⟩
    simp only [one_mul, step, monomial, NNReal.coe_natCast, NNReal.rpow_natCast, Nat.cast_pow]
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d) le_self_add
    exact le_trans (show (⌊(r : ℝ)⌋₊ : ℝ≥0) ≤ r by
      exact NNReal.coe_le_coe.mp (by simpa using Nat.floor_le r.coe_nonneg)) le_self_add
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun r ↦ ?_⟩
    simp only [one_mul, step, monomial, NNReal.coe_natCast, NNReal.rpow_natCast, Nat.cast_pow,
      NNReal.coe_add, NNReal.coe_one, Nat.floor_add_one r.coe_nonneg]
    refine le_trans (pow_le_pow_left₀ zero_le ?_ d) le_self_add
    exact NNReal.coe_le_coe.mp (by simpa using (Nat.lt_floor_add_one (r : ℝ)).le)

/-- Increasing the exponent can only enlarge the growth type.
Shifting the radius by one avoids reversing the comparison below one. -/
theorem monomial_mono {a b : ℝ≥0} (h : a ≤ b) : (monomial a).type ≤ (monomial b).type := by
  refine type_le_iff.mpr ⟨1, 1, zero_lt_one, zero_lt_one, fun r ↦ ?_⟩
  simp only [one_mul]
  exact ((monomial a).mono le_self_add).trans
    ((NNReal.rpow_le_rpow_of_exponent_le le_add_self (NNReal.coe_le_coe.mpr h)).trans le_self_add)

end GrowthFunction

namespace GrowthType

open GrowthFunction

/-- The type of the natural exponential. -/
def IsExponential (t : GrowthType) : Prop := t = exponential.type

/-- Bounded above by a power with a nonnegative real exponent. -/
def IsPolynomial (t : GrowthType) : Prop := ∃ a : ℝ≥0, t ≤ (monomial a).type

/-- Intermediate in the sense of Löh's Definition 5.2.5. -/
def IsIntermediate (t : GrowthType) : Prop := ¬ t.IsExponential ∧ ¬ t.IsPolynomial

theorem isPolynomial_iff (t : GrowthType) :
    t.IsPolynomial ↔ ∃ d : ℕ, t ≤ (monomial d).type := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨d, hd⟩ := exists_nat_gt a
    exact ⟨d, ha.trans (monomial_mono hd.le)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, hd⟩

end GrowthType
