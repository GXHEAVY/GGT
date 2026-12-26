/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Lattice
public import GGT.Metric.WordComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Comparing Euclidean space and the integer lattice

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=120).
Use the cube generating family, round down each coordinate and compare the
supremum and Euclidean metrics. All bounds include dimension zero.
-/

@[expose] public section

noncomputable section

open Metric Multiplicative WithLp

namespace IntLattice

variable {n : ℕ}

/-- Cast every coordinate to a real number. -/
def realCoordinates (x : Lattice n) (i : Fin n) : ℝ := x.toAdd i

theorem coordinates_quasiIsometry (n : ℕ) : (cube n).QuasiIsometryTo realCoordinates := by
  let := (cube n).normedGroup
  refine ⟨⟨1, 1, le_rfl, zero_le_one, fun x y ↦ ?_⟩, 1, zero_le_one, fun y ↦ ?_⟩
  · rw [one_mul, one_mul]
    let k := (cube n).wordLength (x⁻¹ * y)
    have bounds (r : ℕ) : k ≤ r ↔ dist (realCoordinates x) (realCoordinates y) ≤ r := by
      rw [dist_pi_le_iff (Nat.cast_nonneg _)]
      unfold k
      rw [cube_wordLength_le_iff]
      apply forall_congr'
      intro i
      rw [dist_comm, Real.dist_eq, abs_le]
      change (-(r : ℤ) ≤ -x.toAdd i + y.toAdd i ∧ -x.toAdd i + y.toAdd i ≤ r) ↔
        -(r : ℝ) ≤ (y.toAdd i : ℝ) - x.toAdd i ∧ (y.toAdd i : ℝ) - x.toAdd i ≤ r
      rw [sub_eq_neg_add]
      norm_cast
    constructor
    · exact ((bounds k).mp le_rfl).trans (le_add_of_nonneg_right zero_le_one)
    · have hk := (bounds _).mpr (Nat.le_ceil (dist (realCoordinates x) (realCoordinates y)))
      exact (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one dist_nonneg).le
  · refine ⟨ofAdd (fun i ↦ ⌊y i⌋), (dist_pi_le_iff zero_le_one).mpr ?_⟩
    intro i
    rw [dist_comm, Real.dist_eq]
    change |y i - (⌊y i⌋ : ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (y i)]

/-- The canonical map from the integer lattice into Euclidean space. -/
def euclidean (x : Lattice n) : EuclideanSpace ℝ (Fin n) := toLp 2 (realCoordinates x)

theorem euclidean_quasiIsometry (n : ℕ) : (cube n).QuasiIsometryTo euclidean := by
  let : PseudoMetricSpace (Lattice n) := (cube n).normedGroup.toMetricSpace.toPseudoMetricSpace
  have h : QuasiIsometry (realCoordinates (n := n)) := coordinates_quasiIsometry n
  suffices QuasiIsometry (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) from this.comp h
  obtain ⟨K, hk⟩ : ∃ K, LipschitzWith K (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    ⟨_, PiLp.lipschitzWith_toLp _ _⟩
  refine ⟨⟨max 1 K.val, 0, le_max_left _ _, le_rfl, fun x y ↦ ?_⟩, 0, le_rfl,
    fun y ↦ ⟨ofLp y, by simp⟩⟩
  rw [add_zero, add_zero]
  refine ⟨(hk.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg), ?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  exact (PiLp.dist_apply_le (toLp 2 x) (toLp 2 y) i).trans
    (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))

theorem quasiIsometricTo_euclidean (n : ℕ) :
    Group.QuasiIsometricTo (Lattice n) (EuclideanSpace ℝ (Fin n)) :=
  (cube n).quasiIsometricTo_iff.mpr ⟨_, euclidean_quasiIsometry n⟩

end IntLattice
