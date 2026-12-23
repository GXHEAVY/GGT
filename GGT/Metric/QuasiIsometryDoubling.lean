/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.BallGrowth

/-!
# Quasi-isometries preserve the doubling condition for nonamenability

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Proposition 38 and footnote 4](https://arxiv.org/pdf/1603.04212#page=22).
Use the corrected uniform local finiteness hypothesis on both spaces.
-/

@[expose] public section

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- Closed balls at each integer radius have a uniform finite size bound. -/
def UniformlyLocallyFinite (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ x : X, (closedBall x r).Finite ∧ (closedBall x r).ncard ≤ M

/-- Doubling by a fixed neighbourhood, unrelated to a metric covering number. -/
def HasDoublingCondition (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ r : ℕ, ∀ s : Finset X, ∃ t : Finset X, 2 * s.card ≤ t.card ∧
    ∀ y ∈ t, ∃ x ∈ s, dist x y ≤ r

/-- Iterating the doubling radius gives any fixed amplification factor. -/
theorem HasDoublingCondition.amplify (h : HasDoublingCondition X) (k : ℕ) :
    ∃ R : ℕ, ∀ s : Finset X, ∃ t : Finset X, k * s.card ≤ t.card ∧
      ∀ y ∈ t, ∃ x ∈ s, dist x y ≤ R := by
  obtain ⟨r, hr⟩ := h
  have aux (n : ℕ) (s : Finset X) : ∃ t : Finset X, 2 ^ n * s.card ≤ t.card ∧
      ∀ y ∈ t, ∃ x ∈ s, dist x y ≤ (↑(n * r : ℕ) : ℝ) := by
    induction n with
    | zero => exact ⟨s, by simp, fun y hy ↦ ⟨y, hy, by simp⟩⟩
    | succ n ih =>
      obtain ⟨t, ht, hd⟩ := ih
      obtain ⟨u, hu, he⟩ := hr t
      refine ⟨u, ?_, fun z hz ↦ ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left _ ht).trans hu
      · obtain ⟨y, hy, hyz⟩ := he z hz
        obtain ⟨x, hx, hxy⟩ := hd y hy
        refine ⟨x, hx, ?_⟩
        rw [Nat.succ_mul, Nat.cast_add]
        exact (dist_triangle _ y _).trans (add_le_add hxy hyz)
  refine ⟨k * r, fun s ↦ ?_⟩
  obtain ⟨t, ht, hd⟩ := aux k s
  exact ⟨t, (Nat.mul_le_mul_right _ k.lt_two_pow_self.le).trans ht, hd⟩

/-- The size of every finite set is controlled by its image, independently of
the diameter and location of the set. -/
theorem QuasiIsometricEmbedding.card_le_mul_image [DecidableEq Y]
    (hf : QuasiIsometricEmbedding f) (hx : UniformlyLocallyFinite X) :
    ∃ M : ℕ, 0 < M ∧ ∀ s : Finset X, s.card ≤ M * (s.image f).card := by
  obtain ⟨C, _, _, hd⟩ := hf.ball_bounds
  obtain ⟨M, hm⟩ := hx C
  refine ⟨M + 1, Nat.succ_pos _, fun s ↦ ?_⟩
  have h : Set.MapsTo f (s : Set X) (s.image f : Set Y) := fun _ hx ↦ Finset.mem_image_of_mem _ hx
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  apply h.ncard_le_mul_of_fibres s.finite_toSet (s.image f).finite_toSet
  intro y hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  refine (Set.ncard_le_ncard ?_ (hm x).1).trans (Nat.le_succ_of_le (hm x).2)
  exact fun z hz ↦ mem_closedBall.mpr (hd z x hz.2)

/-- Pull a sufficiently large expansion of the image back along a coarse inverse. -/
theorem QuasiIsometry.doubling_of_target (hf : QuasiIsometry f)
    (hx : UniformlyLocallyFinite X) (hy : UniformlyLocallyFinite Y)
    (h : HasDoublingCondition Y) : HasDoublingCondition X := by
  classical
  obtain ⟨u, hu, R, hR⟩ := hf.exists_quasiInverse
  obtain ⟨M, _, hM⟩ := hf.1.card_le_mul_image hx
  obtain ⟨N, hn, hN⟩ := hu.1.card_le_mul_image hy
  obtain ⟨r, hr⟩ := h.amplify (N * (2 * M))
  obtain ⟨A, B, ha, _, hd⟩ := hu.1
  obtain ⟨k, hk⟩ := exists_nat_gt (R + (A * r + B))
  refine ⟨k, fun s ↦ ?_⟩
  obtain ⟨t, ht, hdist⟩ := hr (s.image f)
  refine ⟨t.image u, ?_, fun z hz ↦ ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hn
    refine (Nat.mul_le_mul_left N (Nat.mul_le_mul_left 2 (hM s))).trans ?_
    rw [← mul_assoc 2, ← mul_assoc N]
    exact ht.trans (hN t)
  · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w, hw, hwy⟩ := hdist y hy'
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hw
    refine ⟨x, hx', (dist_triangle _ (u (f x)) _).trans (le_trans ?_ hk.le)⟩
    rw [dist_comm x]
    exact add_le_add (hR x y).1 ((hd _ _).1.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hwy (zero_le_one.trans ha)) _))

theorem QuasiIsometry.doubling_iff (hf : QuasiIsometry f)
    (hx : UniformlyLocallyFinite X) (hy : UniformlyLocallyFinite Y) :
    HasDoublingCondition X ↔ HasDoublingCondition Y := by
  obtain ⟨_, hu, _⟩ := hf.exists_quasiInverse
  exact ⟨hu.doubling_of_target hy hx, hf.doubling_of_target hx hy⟩

end Metric
