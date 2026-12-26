/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Morse
import Mathlib.Tactic.Linarith

/-!
# From local geodesics to global estimates

**Source.** Touikan,
[Theorem 3.8.4](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
treats geodesic metric spaces. Here we use a four-point argument on integer-indexed
sequences with a Gromov product error δ. A window of 2r with r > 4δ gives a
multiplicative bound of two with no additive error.
-/

@[expose] public section

namespace Metric.HasGromovProductBound

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {r n : ℕ}

/-- Progress over the previous block forces progress over the next one. -/
private theorem advance (h : HasGromovProductBound X δ) {o x y z : X} {s : ℝ}
    (hs : 4 * δ < s) (hx : dist x y = s) (hy : dist y z = s)
    (hz : dist x z = 2 * s) (hp : 2 * dist o x + s ≤ 2 * dist o y) :
    2 * dist o y + s ≤ 2 * dist o z := by
  have he := hasGromovProductBound_iff_four_point.mp h o x y z
  rw [← sub_le_iff_le_add, le_max_iff] at he
  rcases he with he | he <;> linarith [h.nonneg o]

/-- Any two indices in a locally distance-preserving sequence are separated by
at most twice the distance between their images. -/
theorem local_geodesic_bound (h : HasGromovProductBound X δ) (hr : 4 * δ < r)
    (f : ℕ → X) (hl : ∀ i j : ℕ, i ≤ j → j ≤ n → j - i ≤ 2 * r →
      dist (f i) (f j) = ↑(j - i)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    (↑(j - i) : ℝ) ≤ 2 * dist (f i) (f j) := by
  have hr' : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r by linarith [h.nonneg (f i)])
  suffices (↑(j - i) : ℝ) ≤ 2 * dist (f i) (f j) ∧
      (i + r ≤ j → 2 * dist (f i) (f (j - r)) + r ≤ 2 * dist (f i) (f j)) from this.1
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hs : j - i ≤ 2 * r
    · rw [hl i j hij hj hs]
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) (j - i)]
      · intro hij'
        rw [hl i (j - r) (by omega) (by omega) (by omega)]
        rw [show j - i = (j - r - i) + r by omega, Nat.cast_add]
        linarith [Nat.cast_nonneg (α := ℝ) r]
    obtain ⟨ha, hb⟩ := ih (j - r) (by omega) (by omega) (by omega)
    have hx := hl (j - r - r) (j - r) (by omega) (by omega) (by omega)
    have hy := hl (j - r) j (by omega) hj (by omega)
    have hz := hl (j - r - r) j (by omega) hj (by omega)
    rw [show j - r - (j - r - r) = r by omega] at hx
    rw [show j - (j - r) = r by omega] at hy
    rw [show j - (j - r - r) = 2 * r by omega, Nat.cast_mul, Nat.cast_ofNat] at hz
    have hp := h.advance hr hx hy hz (hb (by omega))
    refine ⟨?_, fun _ ↦ hp⟩
    rw [show j - i = (j - r - i) + r by omega, Nat.cast_add]
    exact (add_le_add_left ha _).trans hp

end Metric.HasGromovProductBound

namespace SimpleGraph

open Metric

variable {V : Type*} {D : SimpleGraph V} {δ : ℝ} {r n : ℕ} {f : ℕ → V}

/-- A sequence through time n whose short subsegments realise distance. -/
def IsLocalGeodesic (D : SimpleGraph V) (k n : ℕ) (f : ℕ → V) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → j - i ≤ k → D.dist (f i) (f j) = j - i

theorem Connected.local_geodesic_bound (c : D.Connected)
    (h : let := c.vertexMetric; HasGromovProductBound V δ) (hr : 4 * δ < r)
    (hl : D.IsLocalGeodesic (2 * r) n f) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    j - i ≤ 2 * D.dist (f i) (f j) := by
  let := c.vertexMetric
  have h' : (↑(j - i) : ℝ) ≤ 2 * (D.dist (f i) (f j) : ℝ) :=
    h.local_geodesic_bound hr f
      (fun a b hab hb hk ↦ congrArg Nat.cast (hl a b hab hb hk)) hij hj
  exact_mod_cast h'

theorem Connected.isQuasiGeodesic_of_local (c : D.Connected)
    (h : let := c.vertexMetric; HasGromovProductBound V δ) (hr : 4 * δ < r)
    (hl : D.IsLocalGeodesic (2 * r) n f) : D.IsQuasiGeodesic 2 n f := by
  let := c.vertexMetric
  have hr' : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r by linarith [h.nonneg (f 0)])
  constructor
  · intro i hi
    rw [hl i (i + 1) (by omega) hi (by omega)]
    omega
  · intro i j hi hj
    by_cases hji : j ≤ i
    · have := c.local_geodesic_bound h hr hl hji hi
      rw [dist_comm]
      omega
    · omega

end SimpleGraph
