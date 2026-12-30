/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallBall

/-!
# Gate projections and directions outside balls

**Source.** Fioravanti, [proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30),
gives the rule on halfspaces. We show that any nonprincipal image determines
the same ambient ball direction. We also test a gate directly on components.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}
    {s : Set V} {p : V → V} {o : V}

/-- Every vertex on the path to a distant gate avoids the smaller ball. -/
theorem IsGate.mem_of_far (c : D.Connected) (hp : ∀ x, D.IsGate s x (p x))
    {m : ℕ} {x : V} {C : D.ComponentCompl {z | D.dist z o ≤ m}}
    (h : m + D.dist (p o) o < D.dist (p x) o) : x ∈ C ↔ p x ∈ C := by
  have far (y : V) (hy : y ∈ D.vertexInterval x (p x)) :
      y ∉ {z | D.dist z o ≤ m} := by
    intro hk
    have hg := (hp x).of_mem_interval c hy
    have hd := hg.dist_le (hp o) c
    have ht := c.dist_triangle (u := p x) (v := p o) (w := o)
    change D.dist y o ≤ m at hk
    omega
  obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist x (p x)
  have avoid (y : V) (hy : y ∈ q.support) := far y (c.mem_vertexInterval_of_shortest hq hy)
  constructor
  · intro hx
    by_contra hn
    obtain ⟨y, hy, hk⟩ := q.reverse.meets_cut hn hx
    exact avoid y (by simpa using hy) hk
  · intro hx
    by_contra hn
    obtain ⟨y, hy, hk⟩ := q.meets_cut hn hx
    exact avoid y hy hk

theorem IsGate.mapsBallEnd_iff (c : D.Connected) (hp : ∀ x, D.IsGate s x (p x))
    (a : D.BallEnd o) :
    MapsBallEnd p a a ↔
      ∀ m : ℕ, ∃ n, ∀ x ∈ (a.part n).supp, m < D.dist (p x) o := by
  constructor
  · intro h m
    obtain ⟨n, hn⟩ := h m
    exact ⟨n, fun _ hx ↦ a.far _ (hn hx)⟩
  · intro h m
    obtain ⟨n, hn⟩ := h (m + D.dist (p o) o)
    refine ⟨max n m, fun x hx ↦ ?_⟩
    exact (IsGate.mem_of_far c hp (hn x (a.nested (le_max_left _ _) hx))).mp
      (a.nested (le_max_right _ _) hx)

namespace WallDual.Boundary

theorem toBallEnd_gateRow (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (o : V) {b d : Boundary W} (hs : s.Nonempty) (hc : D.IsIntervalConvex s)
    (he : gateRow W s b.val = d.val) :
    b.toBallEnd h g o = d.toBallEnd h g o := by
  choose p hp using fun x ↦ (g.existsUnique_gate hs hc x).exists
  apply b.toBallEnd_eq h g
  intro m
  obtain ⟨F, hf⟩ := d.tendsToBall h g o (m + D.dist (p o) o)
  refine ⟨F, fun x hx ↦ ?_⟩
  have hz : p x ∈ d.sector F := by
    intro i hi
    change i ∈ W (p x) ↔ i ∈ d.val
    rw [← gateRow_vertex h g.connected (hp x), ← he]
    exact gateRow_congr (hx i hi)
  have hu := hf hz
  exact (IsGate.mem_of_far g.connected hp ((d.toBallEnd h g o).far _ hu)).mpr
    ((d.toBallEnd h g o).nested (Nat.le_add_right _ _) hu)

end WallDual.Boundary
end SimpleGraph
