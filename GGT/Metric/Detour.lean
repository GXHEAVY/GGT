/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Rips

/-!
# Dyadic subdivision and detours

**Source.** Hensel, Przytycki and Webb,
[Lemma 4.3](https://arxiv.org/pdf/1301.5577#page=4).
We use shortest walks in a graph with thin triangles in place of unicorn
paths. Each subdivision costs the triangle constant.
-/

public section

namespace SimpleGraph.Connected

variable {V : Type*} {D : SimpleGraph V} (c : D.Connected) {C R k a b : ℕ} {x y z : V}

include c

/-- Follow a chain of at most 2^k steps, each of length at most 2R + 1.
Every vertex between the endpoints is within kC + R of a chain vertex. -/
theorem near_chain (h : D.HasThinTriangles C) (f : ℕ → V)
    (hab : a ≤ b) (hlen : b ≤ a + 2 ^ k)
    (hstep : ∀ i, a ≤ i → i < b → D.dist (f i) (f (i + 1)) ≤ 2 * R + 1)
    (hz : z ∈ D.vertexInterval (f a) (f b)) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ D.dist z (f i) ≤ k * C + R := by
  induction k generalizing a b z with
  | zero =>
    have hd : D.dist (f a) (f b) ≤ 2 * R + 1 := by
      rcases hab.eq_or_lt with he | hl
      · simp [he]
      · have he : a + 1 = b := by simp at hlen; omega
        simpa only [he] using hstep a le_rfl hl
    rw [c.mem_vertexInterval, dist_comm (u := f a) (v := z)] at hz
    by_cases ha : D.dist z (f a) ≤ R
    · exact ⟨a, le_rfl, hab, by simpa⟩
    · exact ⟨b, hab, le_rfl, by simp; omega⟩
  | succ k ih =>
    let m := min b (a + 2 ^ k)
    have hm : a ≤ m := le_min hab (Nat.le_add_right _ _)
    have hm' : m ≤ b := min_le_left _ _
    obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist (f a) (f m)
    obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist (f b) (f m)
    obtain ⟨w, hw, hd⟩ := h hz hp hq
    have hsub : ∃ i, a ≤ i ∧ i ≤ b ∧ D.dist w (f i) ≤ k * C + R := by
      rcases hw with hwp | hwq
      · obtain ⟨i, hi, hj, he⟩ := ih hm (min_le_right _ _)
          (fun i hi hj ↦ hstep i hi (hj.trans_le hm')) (c.mem_vertexInterval_of_shortest hp hwp)
        exact ⟨i, hi, hj.trans hm', he⟩
      · have hn : b ≤ m + 2 ^ k := by
          rw [pow_succ] at hlen
          unfold m
          omega
        have hw' := c.mem_vertexInterval_of_shortest hq hwq
        rw [vertexInterval_comm] at hw'
        obtain ⟨i, hi, hj, he⟩ := ih hm' hn (fun i hi hj ↦ hstep i (hm.trans hi) hj) hw'
        exact ⟨i, hm.trans hi, hj, he⟩
    obtain ⟨i, hi, hj, he⟩ := hsub
    refine ⟨i, hi, hj, c.dist_triangle.trans ((Nat.add_le_add hd he).trans ?_)⟩
    rw [Nat.succ_mul]
    omega

/-- A walk of length at most 2^k passes within kC of every vertex of every
shortest route with the same endpoints. -/
theorem near_walk (h : D.HasThinTriangles C) (w : D.Walk x y)
    (hlen : w.length ≤ 2 ^ k) (hz : z ∈ D.vertexInterval x y) :
    ∃ v ∈ w.support, D.dist z v ≤ k * C := by
  have hs (i : ℕ) (_ : 0 ≤ i) (hi : i < w.length) :
      D.dist (w.getVert i) (w.getVert (i + 1)) ≤ 2 * 0 + 1 :=
    (dist_eq_one_iff_adj.mpr (w.adj_getVert_succ hi)).le
  obtain ⟨i, _, _, he⟩ := c.near_chain (k := k) h w.getVert (Nat.zero_le w.length)
    (by simpa using hlen) hs (by simpa using hz)
  exact ⟨_, w.getVert_mem_support i, he⟩

/-- Avoiding a closed ball around a vertex of a shortest route requires
exponentially many steps in the number of triangle constants avoided. -/
theorem pow_lt_length_of_avoids (h : D.HasThinTriangles C) {w : D.Walk x y}
    (hz : z ∈ D.vertexInterval x y) (ha : ∀ v ∈ w.support, k * C < D.dist z v) :
    2 ^ k < w.length := by
  by_contra! hn
  obtain ⟨v, hv, he⟩ := c.near_walk h w hn hz
  exact (ha v hv).not_ge he

end SimpleGraph.Connected
