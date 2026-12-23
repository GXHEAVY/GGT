/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Doubling

/-!
# Vertex expansion from doubling

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorems 32 and 51, §53](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
We count external boundary vertices and use an upper bound for balls
at the doubling radius.
-/

@[expose] public section

namespace SimpleGraph

open Set

variable {V : Type*} {D : SimpleGraph V}

/-- A uniform positive lower bound for the external vertex isoperimetric ratio. -/
def HasVertexExpansion (D : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ s : Finset V, s.card ≤ (D.externalBoundary s).ncard * k

namespace Connected

variable (c : D.Connected)

include c

/-- An outside point near the set is at least one step closer to its boundary. -/
theorem exists_boundary_of_dist {s : Set V} {x y : V} (hx : x ∈ s) (hy : y ∉ s) :
    ∃ z ∈ D.externalBoundary s, D.dist z y < D.dist x y := by
  suffices ∀ r, D.dist x y ≤ r → ∃ z ∈ D.externalBoundary s, D.dist z y < r from
    this _ le_rfl
  intro r hd
  induction r generalizing x with
  | zero => exact (hy (c.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd) ▸ hx)).elim
  | succ r ih =>
    have step (z : V) (hz : z ∈ s) (hle : D.dist z y ≤ r) :
        ∃ u ∈ D.externalBoundary s, D.dist u y < r + 1 := by
      obtain ⟨u, hu, h⟩ := ih hz hle
      exact ⟨u, hu, Nat.lt_succ_of_lt h⟩
    rcases (c.dist_le_succ_iff x y r).mp hd with h | ⟨z, hz, ha⟩
    · exact step x hx h
    by_cases he : z ∈ s
    · exact step z he hz
    exact ⟨z, mem_externalBoundary.mpr ⟨⟨x, hx, ha.symm⟩, he⟩, Nat.lt_succ_of_le hz⟩

variable [D.LocallyFinite]

/-- Use the number of points in open balls of radius r for the constant. -/
theorem expansion_of_doublesAt {r M : ℕ} (h : D.DoublesAt r)
    (hm : ∀ x, {y | D.dist y x < r}.ncard ≤ M) (s : Finset V) :
    s.card ≤ (D.externalBoundary s).ncard * M := by
  classical
  obtain ⟨t, ht, hd⟩ := h s
  have hf := finite_externalBoundary (D := D) (fun _ ↦ Set.toFinite _) s.finite_toSet
  let B := hf.toFinset
  have fin (x : V) : {y | D.dist y x < r}.Finite :=
    (c.finite_closedBall x r).subset fun _ hy ↦ Nat.le_of_lt hy
  let L := fun x ↦ (fin x).toFinset
  have hsub : t ⊆ s ∪ B.biUnion L := by
    intro y hy
    by_cases hys : y ∈ s
    · exact Finset.mem_union_left _ hys
    obtain ⟨x, hx, hxy⟩ := hd y hy
    obtain ⟨z, hz, hzy⟩ := c.exists_boundary_of_dist (s := s) hx hys
    rw [dist_comm] at hzy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hf.mem_toFinset.mpr hz,
      (fin z).mem_toFinset.mpr (hzy.trans_le hxy)⟩)
  have hL : (B.biUnion L).card ≤ B.card * M := by
    apply Finset.card_biUnion_le_card_mul
    intro x _
    rw [show (L x).card = _ from (ncard_eq_toFinset_card _ (fin x)).symm]
    exact hm x
  have he : (D.externalBoundary s).ncard = B.card := ncard_eq_toFinset_card _ hf
  rw [he]
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- On a graph with uniform ball bounds, positive vertex expansion and
doubling at some fixed distance are equivalent. -/
theorem hasVertexExpansion_iff (hm : ∀ r : ℕ, ∃ M, ∀ x, {y | D.dist y x ≤ r}.ncard ≤ M) :
    D.HasVertexExpansion ↔ ∃ r, D.DoublesAt r := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, c.doublesAt_of_expansion hk h⟩
  · rintro ⟨r, h⟩
    obtain ⟨M, hM⟩ := hm r
    refine ⟨M + 1, Nat.succ_pos _, c.expansion_of_doublesAt h fun x ↦ ?_⟩
    exact (ncard_le_ncard (fun y hy ↦ Nat.le_of_lt hy) (c.finite_closedBall x r)).trans
      (Nat.le_succ_of_le (hM x))

end Connected

end SimpleGraph
