/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.General
public import GGT.Growth.Intermediate
public import GGT.Metric.GroupInvariant

/-!
# Growth types of finitely generated groups

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 5.2.5 and Corollary 5.2.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140).
We compare our integer estimates with the general classes. The stronger
asymptotic criterion for intermediate growth is used in one direction.
-/

@[expose] public section

open GrowthFunction Filter NNReal

variable {v : ℕ → ℕ}

/-- Two-sided polynomial bounds give exactly the monomial growth type. -/
theorem HasPolynomialGrowthOfDegree.growthType {d : ℕ} (h : HasPolynomialGrowthOfDegree v d)
    (hv : Monotone v) : (step hv).type = (monomial d).type := by
  rw [← step_pow_type, step_type_eq_iff]
  obtain ⟨a, b, ha, hb, h⟩ := h
  constructor
  · refine GrowthLE.of_bound (mono_pow d) (M := b) (B := 1) Nat.one_pos fun r ↦ ?_
    rw [one_mul]
    exact (hv (Nat.le_succ r)).trans (h (r + 1) (Nat.succ_pos _)).2
  · refine GrowthLE.of_bound hv (M := a) (B := 1) Nat.one_pos fun r ↦ ?_
    rw [one_mul]
    exact (mono_pow d (Nat.le_succ r)).trans (h (r + 1) (Nat.succ_pos _)).1

/-- An eventual strict lower bound against every polynomial excludes even
domination by a power of nonintegral degree. -/
theorem HasSuperpolynomialGrowth.not_isPolynomial (h : HasSuperpolynomialGrowth v)
    (hv : Monotone v) : ¬ (step hv).type.IsPolynomial := by
  intro hp
  obtain ⟨d, hd⟩ := (GrowthType.isPolynomial_iff _).mp hp
  rw [← step_pow_type, type_le_iff, step_le_step] at hd
  obtain ⟨a, b, _, _, hab⟩ := hd
  let C := a * (a + b) ^ d + b
  obtain ⟨r, hr, hlt⟩ := ((eventually_ge_atTop 1).and (h d C)).exists
  have hb := Nat.le_mul_of_pos_right b hr
  have hle : a * r + b ≤ (a + b) * r := by rw [add_mul]; omega
  have hp : b ≤ b * r ^ d := Nat.le_mul_of_pos_right b (pow_pos hr _)
  refine hlt.not_ge ((hab r).trans ?_)
  dsimp only [C]
  rw [add_mul, mul_assoc, ← mul_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)) hp

/-- Rounding exponential values up by at most one gives an integer test function. -/
private theorem exponential_test :
    ∃ w : ℕ → ℕ, ∃ hw : Monotone w, step hw ≤ exponential ∧ ¬ HasSubexponentialGrowth w := by
  let w (n : ℕ) := ⌊Real.exp n⌋₊ + 1
  have hw : Monotone w := fun _ _ h ↦ Nat.add_le_add_right
    (Nat.floor_mono (Real.exp_le_exp.mpr (Nat.cast_le.mpr h))) _
  refine ⟨w, hw, ⟨1, 1, zero_lt_one, zero_lt_one, fun r ↦ ?_⟩, ?_⟩
  · simp only [one_mul]
    apply NNReal.coe_le_coe.mp
    simp only [step, w, exponential, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_natCast]
    refine add_le_add_left ((Nat.floor_le (Real.exp_pos _).le).trans ?_) _
    exact Real.exp_le_exp.mpr <| (Nat.floor_le r.coe_nonneg).trans
      (le_add_of_nonneg_right zero_le_one)
  · intro h
    obtain ⟨n, hn⟩ := (HasSubexponentialGrowth.iff_eventually_lt_pow.mp h (Real.exp 1)
      (Real.one_lt_exp_iff.mpr zero_lt_one)).exists
    rw [← Real.exp_natCast_mul, mul_one] at hn
    exact (Nat.lt_floor_add_one (Real.exp n)).not_ge (by simpa [w] using hn.le)

/-- Subexponential growth rules out the exponential class. -/
theorem HasSubexponentialGrowth.not_isExponential (h : HasSubexponentialGrowth v)
    (hv : Monotone v) (hp : ∀ n, 0 < v n) : ¬ (step hv).type.IsExponential := by
  intro he
  obtain ⟨_, hw, hle, hn⟩ := exponential_test
  have hcomp := hle.trans (type_eq_iff.mp he).2
  exact hn (((step_le_step hw hv).mp hcomp).subexponential hv hp h)

/-- The two strict asymptotic estimates imply the definition by exclusion. -/
theorem HasIntermediateGrowth.isIntermediate (h : HasIntermediateGrowth v)
    (hv : Monotone v) (hp : ∀ n, 0 < v n) : (step hv).type.IsIntermediate :=
  ⟨h.2.not_isExponential hv hp, h.1.not_isPolynomial hv⟩

namespace Group

variable {G ι : Type*} [Group G]

/-- The common class of all word growth functions. -/
noncomputable def growthType (G : Type*) [Group G] [FG G] : GrowthType :=
  let P := (fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)).choose_spec.some
  (step P.wordGrowth_mono).type

theorem Generators.growthType_eq [FG G] (P : Generators G ι) [Finite ι] :
    growthType G = (step P.wordGrowth_mono).type := by
  let Q := (fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)).choose_spec.some
  exact (step_type_eq_iff Q.wordGrowth_mono P.wordGrowth_mono).mpr
    (Q.growthEquiv_of_quasiIsometry P (Q.isQuasiIsometry_id P))

theorem growthType_invariant : IsQuasiIsometryInvariant growthType := by
  intro G H _ _ _ _ h
  obtain ⟨_, _, P, Q, _, hf⟩ := h
  rw [P.growthType_eq, Q.growthType_eq, step_type_eq_iff]
  exact P.growthEquiv_of_quasiIsometry Q hf

end Group
