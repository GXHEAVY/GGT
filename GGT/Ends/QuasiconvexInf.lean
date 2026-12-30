/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.SubgroupLimit

/-!
# Quasiconvexity of intersections of subgroups

**Source.** Minasyan, [Definition 3.1](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=15)
and [Lemma 3.9](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=19),
attributes the subgroup theorem to Short. The all-geodesics
version needs no hyperbolicity. We also provide a conversion from
the convention with one shortest path per pair.
-/

@[expose] public section

open SimpleGraph Set

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {Q C : ℕ} {S : Set V}

/-- Every vertex of every interval between points of S lies within Q of S. -/
def IsIntervalQuasiconvex (D : SimpleGraph V) (Q : ℕ) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ D.vertexInterval x y, ∃ u ∈ S, D.dist z u ≤ Q

theorem IsIntervalQuasiconvex.isQuasiconvex (h : D.IsIntervalQuasiconvex Q S)
    (c : D.Connected) : D.IsQuasiconvex Q S := by
  intro x hx y hy
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  exact ⟨w, hw, fun z hz ↦ h x hx y hy z (c.mem_vertexInterval_of_shortest hw hz)⟩

theorem IsQuasiconvex.interval (h : D.IsQuasiconvex Q S) (c : D.Connected)
    (ht : D.HasThinTriangles C) :
    D.IsIntervalQuasiconvex (C + Q) S := by
  intro x hx y hy z hz
  obtain ⟨w, hw, ha⟩ := h x hx y hy
  have he : (Walk.nil : D.Walk y y).length = D.dist y y := by simp
  obtain ⟨v, hv | hv, hd⟩ := ht hz hw he
  · obtain ⟨u, hu, hu'⟩ := ha v hv
    exact ⟨u, hu, c.dist_triangle.trans (Nat.add_le_add hd hu')⟩
  · have : v = y := by simpa using hv
    exact ⟨v, this.symm ▸ hy, hd.trans (Nat.le_add_right _ _)⟩

end SimpleGraph

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]
    {H K : Subgroup G} {Q R C : ℕ}

theorem intervalQuasiconvex_inf
    (hh : (mulCayley (range P.val)).IsIntervalQuasiconvex Q H)
    (hk : (mulCayley (range P.val)).IsIntervalQuasiconvex R K) :
    ∃ B, (mulCayley (range P.val)).IsIntervalQuasiconvex B (↑(H ⊓ K) : Set G) := by
  obtain ⟨B, hb⟩ := P.near_inf H K Q R
  refine ⟨B, fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨t, ht, hd⟩ := hb z (hh x hx.1 y hy.1 z hz) (hk x hx.2 y hy.2 z hz)
  exact ⟨t, ht, dist_comm.trans_le hd⟩

theorem quasiconvex_inf (ht : (mulCayley (range P.val)).HasThinTriangles C)
    (hh : (mulCayley (range P.val)).IsQuasiconvex Q H)
    (hk : (mulCayley (range P.val)).IsQuasiconvex R K) :
    ∃ B, (mulCayley (range P.val)).IsQuasiconvex B (↑(H ⊓ K) : Set G) := by
  obtain ⟨B, hb⟩ := P.intervalQuasiconvex_inf
    (hh.interval P.mulCayley_connected ht) (hk.interval P.mulCayley_connected ht)
  exact ⟨B, hb.isQuasiconvex P.mulCayley_connected⟩

end Group.Generators
