/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Growth.WordSphere
public import GGT.Manifold.HyperbolicPacking
public import GGT.Manifold.VolumeGrowth
import Mathlib.Tactic.Linarith

/-!
# Exponential volume growth of hyperbolic covers

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145).
Transfer a separated row into a word ball using a quasi-inverse orbit map.
The upper bound holds for all finite generating families.
-/

public section

open Group Metric GrowthFunction NNReal Set

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

theorem step_le_exponential : step P.wordGrowth_mono ≤ exponential := by
  let a : ℝ≥0 := P.wordGrowth 1
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ P.wordGrowth 1 from P.wordGrowth_pos 1)
  refine ⟨a, 1, zero_lt_one.trans_le ha, zero_lt_one, fun r ↦ ?_⟩
  refine le_trans ?_ (le_add_right (le_mul_of_one_le_left' ha))
  apply NNReal.coe_le_coe.mp
  simp only [step, exponential, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_one]
  have he : (P.wordGrowth 1 : ℝ) ≤ Real.exp a := by
    change (a : ℝ) ≤ Real.exp a
    linarith [Real.add_one_le_exp a]
  calc
    _ ≤ (P.wordGrowth 1 : ℝ) ^ ⌊(r : ℝ)⌋₊ := by exact_mod_cast P.wordGrowth_le_pow _
    _ ≤ Real.exp a ^ ⌊(r : ℝ)⌋₊ := pow_le_pow_left₀ (by positivity) he _
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, mul_comm]
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (Nat.floor_le r.coe_nonneg) a.coe_nonneg).trans
        (le_add_of_nonneg_right zero_le_one)

theorem exponential_le_step_of_hyperbolic {d : ℕ} {u : HyperbolicSpace (d + 2) → G}
    (hu : let := P.normedGroup; QuasiIsometricEmbedding u) :
    exponential ≤ step P.wordGrowth_mono := by
  let := P.normedGroup
  obtain ⟨A, B, ha, hb, h⟩ := hu
  obtain ⟨C, hc, o, hp⟩ := HalfSpace.packing d hb
  have ha' : 0 < A := zero_lt_one.trans_le ha
  let a : ℝ≥0 := ⟨2 * A, by positivity⟩
  let b : ℝ≥0 := ⟨A * C + B + 1, by positivity⟩
  have h1 : 1 ≤ a := NNReal.coe_le_coe.mp (by change (1 : ℝ) ≤ 2 * A; linarith)
  refine ⟨a, b, zero_lt_one.trans_le h1, by change 0 < A * C + B + 1; positivity, fun r ↦ ?_⟩
  obtain ⟨p, hnear, hfar⟩ := hp r r.coe_nonneg
  have hinj : Function.Injective (u ∘ p) := by
    have hne : ∀ i j, i < j → u (p i) ≠ u (p j) := by
      intro i j hij he
      have ht := (h (p i) (p j)).2
      rw [he, dist_self, mul_zero, zero_add] at ht
      exact (hfar i j hij).not_ge ht
    intro i j he
    exact le_antisymm (le_of_not_gt fun h ↦ hne j i h he.symm)
      (le_of_not_gt fun h ↦ hne i j h he)
  let m := ⌊((a * r + b : ℝ≥0) : ℝ)⌋₊
  have hm : MapsTo (u ∘ p) univ (closedBall (u o) (m : ℝ)) := by
    intro i _
    apply mem_closedBall.mpr
    have ht : 2 * A * (r : ℝ) + (A * C + B + 1) < (m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact (h _ _).1.trans (by linarith [mul_le_mul_of_nonneg_left (hnear i) ha'.le])
  have hn := ncard_le_ncard_of_injOn _ hm hinj.injOn (P.finite_word_closedBall _ _)
  rw [ncard_univ, Nat.card_fin, P.ncard_word_closedBall] at hn
  refine le_trans ?_ (le_add_right (le_mul_of_one_le_left' h1))
  apply NNReal.coe_le_coe.mp
  simp only [step, exponential, NNReal.coe_natCast]
  exact (Nat.lt_floor_add_one (Real.exp r)).le.trans (by exact_mod_cast hn)

end Group.Generators

namespace Metric.RiemannianCover

variable {M : Type*} [MetricSpace M] [CompactSpace M] {n : ℕ} (C : RiemannianCover n M)

theorem ballVolumes_le_exponential (x : C.space) : C.ballVolumes x ≤ exponential := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (C.fundamental_fg (C.proj x))
  rw [← type_le_iff, C.ballVolumes_type x _ P, type_le_iff]
  exact P.step_le_exponential

theorem hyperbolic_exponential (hn : 2 ≤ n) (h : C.IsHyperbolic) (x : C.space) :
    (C.ballVolumes x).type.IsExponential := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨_, P, f, hf⟩ := C.hyperbolic_comparison h (C.proj x)
  let := P.normedGroup
  obtain ⟨u, hu, _⟩ := QuasiIsometry.exists_quasiInverse (show QuasiIsometry f from hf)
  rw [GrowthType.IsExponential, C.ballVolumes_type x _ P, type_eq_iff]
  exact ⟨P.step_le_exponential, P.exponential_le_step_of_hyperbolic (u := u) hu.1⟩

end Metric.RiemannianCover
