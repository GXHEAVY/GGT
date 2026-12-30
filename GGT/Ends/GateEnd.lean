/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallEnd
public import GGT.Metric.GateWalls

/-!
# Projecting a boundary choice towards a convex set

**Source.** Fioravanti, [Lemma 4.8 and proof](https://arxiv.org/pdf/1708.01005#page=26)
and [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29), extends projection
to the completion. See the [proof of Lemma 4.17](https://arxiv.org/pdf/1708.01005#page=30)
for the halfspace rule. We work with finite tests on wall coordinates in median graphs.
A projection that remains nonprincipal preserves the ambient graph end.
-/

@[expose] public section

open Set Opposite

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {s : Set V} {x y a : V}

namespace WallDual

/-- Retain a choice if the requested side meets the target. Otherwise reverse it. -/
def gateRow (W : V → Set ι) (s : Set V) (r : Set ι) : Set ι :=
  {i | i ∈ r ↔ ∃ v ∈ s, v ∈ side W r i}

theorem agree_gateRow (W : V → Set ι) (s : Set V) (r : Set ι) (i : ι) :
    (i ∈ gateRow W s r ↔ i ∈ r) ↔ ∃ v ∈ s, v ∈ side W r i := by
  simp only [gateRow, mem_ofPred_eq]
  by_cases hi : i ∈ r <;> simp [hi]

/-- Matching a single input bit suffices to match the output bit. -/
theorem gateRow_congr {r t : Set ι} {i : ι} (he : i ∈ r ↔ i ∈ t) :
    i ∈ gateRow W s r ↔ i ∈ gateRow W s t := by
  simp only [gateRow, side, mem_ofPred_eq, he]

theorem gateRow_vertex (h : D.IsWallMap W) (c : D.Connected) (p : D.IsGate s x a) :
    gateRow W s (W x) = W a := by
  ext i
  have hp := p.agree_iff h c i
  simp only [gateRow, side, mem_ofPred_eq]
  rw [show (∃ b ∈ s, (i ∈ W b ↔ i ∈ W x)) ↔ (i ∈ W x ↔ i ∈ W a) from
    ⟨fun ⟨b, hb, he⟩ ↦ hp.mpr ⟨b, hb, he.symm⟩,
     fun he ↦ ⟨a, p.1, he.symm⟩⟩]
  tauto

theorem gateRow_finite (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hc : D.IsIntervalConvex s) {r : Set ι} (hr : Consistent W r)
    (F : Finset ι) : ∃ a ∈ s, ∀ i ∈ F, a ∈ side W (gateRow W s r) i := by
  obtain ⟨x, hx⟩ := g.finite_helly (fun i ↦ (side_halfspace h g.connected r i).1) hr F
  obtain ⟨a, ha, _⟩ := g.existsUnique_gate hs hc x
  refine ⟨a, ha.1, fun i hi ↦ ?_⟩
  change i ∈ W a ↔ i ∈ gateRow W s r
  rw [← gateRow_vertex h g.connected ha]
  exact gateRow_congr (hx i hi)

theorem gateRow_consistent (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hc : D.IsIntervalConvex s) {r : Set ι} (hr : Consistent W r) :
    Consistent W (gateRow W s r) := by
  classical
  intro i j
  obtain ⟨x, _, hx⟩ := gateRow_finite h g hs hc hr {i, j}
  exact ⟨x, hx i (by simp), hx j (by simp)⟩

theorem gateRow_eq_vertex (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hc : D.IsIntervalConvex s) {r : Set ι} (hr : Consistent W r)
    (he : gateRow W s r = W x) : x ∈ s := by
  obtain ⟨a, ha, _⟩ := g.existsUnique_gate hs hc x
  suffices W x = W a from (h.injective g.connected this).symm ▸ ha.1
  ext i
  obtain ⟨y, hy, hy'⟩ := gateRow_finite h g hs hc hr {i}
  have hw := hy' i (Finset.mem_singleton_self _)
  rw [he] at hw
  exact (ha.agree_iff h g.connected i).mpr ⟨y, hy, Iff.symm hw⟩

namespace Boundary

variable {b d : Boundary W}

theorem gateRow_fixed_iff (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hc : D.IsIntervalConvex s) :
    gateRow W s b.val = b.val ↔ b.Adherent s := by
  constructor
  · intro he F
    obtain ⟨x, hx, ha⟩ := gateRow_finite h g hs hc b.property.1 F
    rw [he] at ha
    exact ⟨x, hx, ha⟩
  · intro ha
    ext i
    obtain ⟨x, hx, hi⟩ := ha {i}
    exact (agree_gateRow _ _ _ _).mpr ⟨x, hx, hi i (Finset.mem_singleton_self _)⟩

theorem toEnd_gateRow (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hc : D.IsIntervalConvex s) (he : gateRow W s b.val = d.val) :
    b.toEnd h g = d.toEnd h g := by
  classical
  choose p hp using fun x ↦ (g.existsUnique_gate hs hc x).exists
  apply b.toEnd_eq h g
  intro K
  obtain ⟨F, hf⟩ := d.tendsTo_toEnd h g (K ∪ K.image p)
  refine ⟨F, fun x hx ↦ ?_⟩
  have hz : p x ∈ d.sector F := by
    intro i hi
    change i ∈ W (p x) ↔ i ∈ d.val
    rw [← gateRow_vertex h g.connected (hp x), ← he]
    exact gateRow_congr (hx i hi)
  have hu := hf hz
  have hv : p x ∈ ((d.toEnd h g).val (op K)).supp :=
    end_subset (d.toEnd h g) (show K ⊆ K ∪ K.image p from Finset.subset_union_left) hu
  by_contra hn
  obtain ⟨q, hq⟩ := g.connected.exists_walk_length_eq_dist x (p x)
  obtain ⟨y, hy, hk⟩ := q.meets_cut hn hv
  have ha := (hp x).of_mem_interval g.connected
    (g.connected.mem_vertexInterval_of_shortest hq hy)
  have heq : p y = p x := (g.existsUnique_gate hs hc y).unique (hp y) ha
  exact hu.choose (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hk, heq⟩))

theorem exists_fixed_iff [D.LocallyFinite] (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hc : D.IsIntervalConvex s) (e : D.end) :
    (∃ b : Boundary W, b.toEnd h g = e ∧ gateRow W s b.val = b.val) ↔
      ∀ K : Finset V, ∃ x ∈ s, x ∈ (e.val (op K)).supp := by
  simp only [gateRow_fixed_iff h g hs hc, exists_adherent_iff h g s e]

end Boundary
end WallDual
end SimpleGraph
