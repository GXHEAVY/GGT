/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Quasiconvex
public import GGT.Ends.GateSequence

/-!
# Detecting a boundary class by unbounded projections

**Sources.** Dey and Kapovich, [§2.5, Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11),
test accumulation in a quasiconvex limit set in a hyperbolic group.
We start with a Gromov sequence, allow infinite vertex degrees and
use near-minimisers chosen separately at each index. For the detour
bound compare Gouëzel, [§10, p. 66](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=66).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {S : Set V} {o : V}
    {C Q A : ℕ} {u v : ℕ → V} {r : D.GromovSeq o}

theorem IsGromovSequence.shares_of_diagonal (hr : D.IsGromovSequence o u)
    (c : D.Connected) (ht : D.HasThinTriangles C)
    (hv : ∀ k : ℕ, ∃ N, ∀ j ≥ N, 2 * k + D.dist (u j) (v j) <
      D.dist o (u j) + D.dist o (v j)) : D.SharesProducts o u v := by
  let := c.vertexMetric
  let δ : ℝ := 3 * (C : ℝ) + 1
  have hb : Metric.HasGromovProductBound V δ := c.bound_of_hasThinTriangles ht
  rw [c.sharesProducts_iff]
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (t + δ)
  obtain ⟨N, hN⟩ := hv k
  obtain ⟨K, hK⟩ := (c.sharesProducts_iff.mp hr) (t + δ)
  refine ⟨max N K, fun i hi j hj ↦ ?_⟩
  have he : (k : ℝ) < Metric.gromovProduct o (u j) (v j) := by
    rw [Metric.gromovProduct_eq]
    change (k : ℝ) < ((D.dist o (u j) : ℝ) + D.dist o (v j) - D.dist (u j) (v j)) / 2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_sub_iff_add_lt, mul_comm]
    exact_mod_cast hN j ((le_max_left _ _).trans hj)
  have h₁ := hK i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr (lt_min h₁ (hk.trans he)))
    (hb o (u i) (u j) (v j))

namespace IsQuasiconvex

variable (hq : D.IsQuasiconvex Q S) (c : D.Connected) (ht : D.HasThinTriangles C)
    (hp : ∀ n, D.IsNearMinimizer A S (r.val n) (v n))

include hq c ht hp

private theorem high_of_far (i k : ℕ)
    (hi : k + D.dist o (v 0) + (2 * (A + Q + 2 * C) + 1) < D.dist o (v i)) :
    2 * k + D.dist (r.val i) (v i) < D.dist o (r.val i) + D.dist o (v i) := by
  have he := hq.detour c ht (hp i) (hp 0).1
  have ha := c.dist_triangle (u := r.val i) (v := o) (w := v 0)
  have hb := c.dist_triangle (u := o) (v := v 0) (w := v i)
  rw [dist_comm (u := r.val i) (v := o)] at ha
  rw [dist_comm (u := v 0) (v := v i)] at hb
  omega

theorem escapes_of_represented (hr : (GromovBoundary.mk r).Represented S) :
    ∀ k : ℕ, ∃ N, ∀ i ≥ N, k < D.dist o (v i) := by
  obtain ⟨s, hs, ha⟩ := hr
  have he := (GromovBoundary.exact_iff c ht).mp hs.symm
  intro k
  obtain ⟨N, hN⟩ := he (k + (2 * (A + Q + 2 * C) + 1))
  refine ⟨N, fun i hi ↦ ?_⟩
  have hd := hq.detour c ht (hp i) (ha N)
  have hx := hN i hi N le_rfl
  have ha' := c.dist_triangle (u := o) (v := v i) (w := r.val i)
  have hb := c.dist_triangle (u := o) (v := v i) (w := s.val N)
  rw [dist_comm (u := v i) (v := r.val i)] at ha'
  omega

theorem shares_of_represented (hr : (GromovBoundary.mk r).Represented S) :
    D.SharesProducts o r.val v := by
  apply IsGromovSequence.shares_of_diagonal r.property c ht
  intro k
  obtain ⟨N, hN⟩ := hq.escapes_of_represented c ht hp hr
    (k + D.dist o (v 0) + (2 * (A + Q + 2 * C) + 1))
  exact ⟨N, fun i hi ↦ hq.high_of_far c ht hp i k (hN i hi)⟩

theorem represented_iff_unbounded :
    (GromovBoundary.mk r).Represented S ↔ ∀ k : ℕ, ∃ i, k < D.dist o (v i) := by
  constructor
  · intro hr k
    obtain ⟨N, hN⟩ := hq.escapes_of_represented c ht hp hr k
    exact ⟨N, hN N le_rfl⟩
  intro hu
  let L := D.dist o (v 0) + (2 * (A + Q + 2 * C) + 1)
  have late (n : ℕ) : ∃ j, n ≤ j ∧ n + L < D.dist o (v j) := by
    let a (i : ℕ) := D.dist o (v i)
    obtain ⟨j, hj⟩ := hu (max (n + L) ((Finset.range n).sup a))
    refine ⟨j, ?_, (lt_of_le_of_lt (le_max_left _ _) hj)⟩
    by_contra! h
    exact hj.not_ge ((Finset.le_sup (f := a) (Finset.mem_range.mpr h)).trans (le_max_right _ _))
  choose f hf he using late
  have hr : D.SharesProducts o r.val (r.val ∘ f) := by
    intro k
    obtain ⟨N, hN⟩ := r.property k
    exact ⟨N, fun i hi j hj ↦ hN _ hi _ (hj.trans (hf j))⟩
  have hr' : D.IsGromovSequence o (r.val ∘ f) := hr.symm.trans hr c ht
  have hm : D.SharesProducts o (r.val ∘ f) (v ∘ f) := by
    apply hr'.shares_of_diagonal c ht
    refine fun k ↦ ⟨k, fun j hj ↦ hq.high_of_far c ht hp (f j) k ?_⟩
    have := he j
    unfold L at this
    omega
  exact ⟨⟨_, hm.symm.trans hm c ht⟩, GromovBoundary.sound (hr.trans hm c ht).symm,
    fun _ ↦ (hp _).1⟩

theorem projected_iff :
    D.IsGromovSequence o v ↔ (GromovBoundary.mk r).Represented S := by
  refine ⟨fun h ↦ (hq.represented_iff_unbounded c ht hp).mpr fun k ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h k
    have := hN N le_rfl N le_rfl
    rw [dist_self] at this
    exact ⟨N, by omega⟩
  · have he := hq.shares_of_represented c ht hp h
    exact he.symm.trans he c ht

end IsQuasiconvex
end SimpleGraph
