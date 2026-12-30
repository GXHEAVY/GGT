/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProperRay
public import GGT.Ends.CoarseProjection

/-!
# Boundary accumulation of an arbitrary sequence

**Source.** Dey and Kapovich,
[Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11),
use unbounded nearest projections to detect accumulation in a
quasiconvex limit set. We use locally finite graphs with uniformly
thin triangles and allow a fixed additive error in the minimum.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {S T : Set V} {o : V}
    {Q C A : ℕ} {r v : ℕ → V}

/-- A subsequence of the input has class represented in S. -/
def AccumulatesIn (D : SimpleGraph V) (o : V) (r : ℕ → V) (S : Set V) : Prop :=
  ∃ (f : ℕ → ℕ) (h : D.IsGromovSequence o (r ∘ f)), StrictMono f ∧
    (GromovBoundary.mk (D := D) (o := o) ⟨_, h⟩).Represented S

theorem IsQuasiconvex.accumulates_iff [D.LocallyFinite] (hq : D.IsQuasiconvex Q S)
    (c : D.Connected) (ht : D.HasThinTriangles C) (o : V)
    (hp : ∀ i, D.IsNearMinimizer A S (r i) (v i)) :
    D.AccumulatesIn o r S ↔ ∀ k : ℕ, ∃ i, k < D.dist o (v i) := by
  constructor
  · rintro ⟨f, hf, _, he⟩ k
    have hh : ∀ i, D.IsNearMinimizer A S ((r ∘ f) i) ((v ∘ f) i) := fun i ↦ hp _
    obtain ⟨j, hj⟩ := (hq.represented_iff_unbounded c ht (r := ⟨_, hf⟩) hh).mp he k
    exact ⟨f j, hj⟩
  intro hu
  obtain ⟨f, _, hf, _, _, hv, _⟩ := c.subsequence_ray hu
  have hm : D.SharesProducts o (v ∘ f) (r ∘ f) := by
    apply hv.shares_of_diagonal c ht
    intro k
    obtain ⟨N, hN⟩ := hv.escapes (k + D.dist o (v 0) + (2 * (A + Q + 2 * C) + 1))
    refine ⟨N, fun i hi ↦ ?_⟩
    have he := hq.detour c ht (hp (f i)) (hp 0).1
    have ha := c.dist_triangle (u := r (f i)) (v := o) (w := v 0)
    have hb := c.dist_triangle (u := o) (v := v 0) (w := v (f i))
    rw [dist_comm (u := r (f i)) (v := o)] at ha
    rw [dist_comm (u := v 0) (v := v (f i))] at hb
    have := hN i hi
    simp only [Function.comp_apply] at this ⊢
    rw [dist_comm (u := v (f i)) (v := r (f i))]
    omega
  exact ⟨f, hm.symm.trans hm c ht, hf, ⟨_, hv⟩, GromovBoundary.sound hm, fun i ↦ (hp _).1⟩

theorem IsQuasiconvex.common_iff_unbounded [D.LocallyFinite] (hq : D.IsQuasiconvex Q S)
    (c : D.Connected) (ht : D.HasThinTriangles C) (o : V)
    {p : V → V} (hp : ∀ x ∈ T, D.IsNearMinimizer A S x (p x)) :
    (∃ b : D.GromovBoundary o, b.Represented T ∧ b.Represented S) ↔
      ∀ k : ℕ, ∃ x ∈ T, k < D.dist o (p x) := by
  constructor
  · rintro ⟨_, ⟨r, rfl, hr⟩, hs⟩ k
    have he : ∀ i, D.IsNearMinimizer A S (r.val i) ((p ∘ r.val) i) := fun i ↦ hp _ (hr i)
    obtain ⟨i, hi⟩ := (hq.represented_iff_unbounded c ht he).mp hs k
    exact ⟨_, hr i, hi⟩
  intro hu
  choose r hr he using hu
  have hh : ∀ i, D.IsNearMinimizer A S (r i) ((p ∘ r) i) := fun i ↦ hp _ (hr i)
  obtain ⟨f, hf, _, hs⟩ := (hq.accumulates_iff c ht o hh).mpr fun k ↦ ⟨k, he k⟩
  exact ⟨GromovBoundary.mk ⟨_, hf⟩, ⟨_, rfl, fun i ↦ hr (f i)⟩, hs⟩

end SimpleGraph
