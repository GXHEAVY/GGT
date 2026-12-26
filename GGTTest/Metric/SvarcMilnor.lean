/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.ProperSvarcMilnor

/-!
# From geodesics to group comparisons

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Example 4.3.2 and Definition 4.3.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=106),
[Proposition 4.4.1 and Corollary 4.4.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111).
We check the real line and the generator-independent conclusion.
-/

open Metric Group MulAction

example : GeodesicSpace ℝ := by
  intro x y
  rcases le_total x y with h | h
  · refine ⟨y - x, sub_nonneg.mpr h, fun t ↦ x + t.val, Isometry.of_dist_eq ?_, ?_, ?_⟩
    · intro s t
      simp [Subtype.dist_eq, Real.dist_eq]
    · simp
    · simp
  · refine ⟨x - y, sub_nonneg.mpr h, fun t ↦ x - t.val, Isometry.of_dist_eq ?_, ?_, ?_⟩
    · intro s t
      simp [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    · simp
    · simp

variable {X G : Type*} [MetricSpace X] [Nonempty X] [Group G] [MulAction G X]
  [IsIsometricSMul G X]

example {c b : ℝ} (hq : QuasiGeodesicSpace X c b) (hb : 0 < b) {B : Set X}
    (cover : ∀ y : X, ∃ (g : G) (x : X), x ∈ B ∧ g • x = y)
    (hB : Bornology.IsBounded B) (hf : (overlap G B (2 * b)).Finite) :
    Subgroup.closure (overlap G B (2 * b)) = ⊤ ∧ QuasiIsometricTo G X := by
  obtain ⟨_, P, hp, ho⟩ := hq.svarc_milnor hb cover hB hf
  have := hf.to_subtype
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨by simpa [hp] using P.closure_eq_top, P.quasiIsometricTo_iff.mpr ⟨_, ho x⟩⟩

example [ProperSpace X] [ProperlyDiscontinuousSMul G X] [CompactSpace (orbitRel.Quotient G X)]
    (h : GeodesicSpace X) : FG G ∧ QuasiIsometricTo G X := by
  obtain ⟨hfg, horb⟩ := h.svarc_milnor G
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp hfg
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨hfg, P.quasiIsometricTo_iff.mpr ⟨_, horb P x⟩⟩
