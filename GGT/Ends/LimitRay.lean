/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.LimitSet

/-!
# Geodesic representatives near a quasiconvex subset

**Source.** Compare the thin triangle argument in Minasyan,
[Lemma 9.1, pp. 42–43](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
after Swenson. We first bound the distance to a single subset
at any sufficiently large fixed depth on paths to late terms.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {S : Set V} {o : V} {C Q : ℕ}
    {r : D.GromovSeq o}

namespace IsQuasiconvex

variable (hq : D.IsQuasiconvex Q S) (c : D.Connected) (ht : D.HasThinTriangles C)

include hq c ht

theorem near_prefix {a x y z : V} (ha : a ∈ S) (hy : y ∈ S)
    (hz : z ∈ D.vertexInterval o x) (hd : D.dist o a + 2 * C < D.dist o z)
    (he : 2 * (D.dist o z + C) + D.dist x y < D.dist o x + D.dist o y) :
    ∃ u ∈ S, D.dist z u ≤ 2 * C + Q := by
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist o y
  obtain ⟨q, hq'⟩ := c.exists_walk_length_eq_dist x y
  obtain ⟨w, hw | hw, hzw⟩ := ht hz hp hq'
  · obtain ⟨b, hb⟩ := c.exists_walk_length_eq_dist o a
    obtain ⟨d, hd', hs⟩ := hq y hy a ha
    obtain ⟨v, hv | hv, hwv⟩ := ht (c.mem_vertexInterval_of_shortest hp hw) hb hd'
    · have h₁ := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hb hv)
      have h₂ := c.dist_triangle (u := o) (v := v) (w := w)
      have h₃ := c.dist_triangle (u := o) (v := w) (w := z)
      rw [dist_comm (u := v) (v := w)] at h₂
      rw [dist_comm (u := w) (v := z)] at h₃
      omega
    obtain ⟨u, hu, htu⟩ := hs v hv
    exact ⟨u, hu, c.dist_triangle.trans (Nat.add_le_add
      (c.dist_triangle.trans (Nat.add_le_add hzw hwv)) htu) |>.trans (by omega)⟩
  have h₁ := c.high_product (c.mem_vertexInterval_of_shortest hq' hw) he
  have h₂ := c.dist_triangle (u := o) (v := z) (w := w)
  omega

theorem near_at_depth (hr : (GromovBoundary.mk r).Represented S) :
    ∃ M, ∀ n : ℕ, M ≤ n → ∃ N, ∀ i ≥ N, ∀ z ∈ D.vertexInterval o (r.val i),
      D.dist o z = n → ∃ u ∈ S, D.dist z u ≤ 2 * C + Q := by
  obtain ⟨s, hs, ha⟩ := hr
  have he := (GromovBoundary.exact_iff c ht).mp hs.symm
  refine ⟨D.dist o (s.val 0) + 2 * C + 1, fun n hn ↦ ?_⟩
  obtain ⟨N, hN⟩ := he (n + C)
  refine ⟨N, fun i hi z hz hd ↦ hq.near_prefix c ht (ha 0) (ha N) hz (by omega) ?_⟩
  rw [hd]
  exact hN i hi N le_rfl

theorem represented_iff_near_ray (ha : ∀ i, D.Adj (r.val i) (r.val (i + 1)))
    (hd : ∀ i, D.dist o (r.val i) = i) :
    (GromovBoundary.mk r).Represented S ↔
      ∃ M, ∀ n ≥ M, ∃ u ∈ S, D.dist (r.val n) u ≤ 2 * C + Q := by
  constructor
  · intro h
    obtain ⟨M, hm⟩ := hq.near_at_depth c ht h
    refine ⟨M, fun n hn ↦ ?_⟩
    obtain ⟨N, hN⟩ := hm n hn
    refine hN (max N n) (le_max_left _ _) _ (c.mem_vertexInterval.mpr ?_) (hd n)
    have := c.dist_on_ray ha hd n (max N n)
    rw [hd, hd]
    omega
  rintro ⟨M, hM⟩
  choose t ht' he using fun n ↦ hM (n + M) (Nat.le_add_left M n)
  have hs : D.SharesProducts o r.val t := by
    apply r.property.shares_of_diagonal c ht
    intro k
    refine ⟨k + (M + 2 * C + Q) + 1, fun j hj ↦ ?_⟩
    have h₁ := c.dist_on_ray ha hd j (j + M)
    have h₂ := c.dist_triangle (u := r.val j) (v := r.val (j + M)) (w := t j)
    have h₃ := c.dist_triangle (u := o) (v := t j) (w := r.val j)
    rw [dist_comm (u := t j), hd] at h₃
    have := he j
    rw [hd]
    omega
  exact ⟨⟨_, hs.symm.trans hs c ht⟩, GromovBoundary.sound hs.symm, ht'⟩

end IsQuasiconvex
end SimpleGraph
