/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.GateSequence
public import GGT.Ends.WallFibre
public import GGT.Ends.WallLimit
public import GGT.Ends.GateEnd

/-!
# When a gate preserves a Gromov class

**Sources.** Fioravanti, [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29),
extends the gate to the closure. Compare Oyakawa,
[Lemma 5.3](https://arxiv.org/pdf/2509.04613v2#page=21),
for the hyperbolic quotient. We test for representatives in a subset
and compare the gate of a wall choice with its ambient class.
-/

@[expose] public section

open Set Filter
open scoped symmDiff

namespace SimpleGraph.WallDual.Boundary

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}
    {b d : Boundary W} {S : Set V} {C : ℕ}

theorem represented_iff_adherent (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (x : D.GromovBoundary o) :
    x.Represented S ↔ ∃ b : Boundary W, b.toGromov h g o = x ∧ b.Adherent S := by
  classical
  constructor
  · rintro ⟨r, rfl, hr⟩
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have hu : U.toFilter ≤ atTop := Ultrafilter.of_le _
    obtain ⟨b, hb⟩ := exists_limit h g r U hu
    refine ⟨b, toGromov_eq_of_limit h g hu hb, fun F ↦ ?_⟩
    obtain ⟨n, hn⟩ := (hb F).exists
    exact ⟨r.val n, hr n, hn⟩
  · rintro ⟨b, rfl, hb⟩
    obtain ⟨s, hs, _⟩ := b.exists_samples h g o ∅
    choose F hk hf _ using hs
    choose r hr ht using fun n ↦ hb ((Finset.range (n + 1)).biUnion F)
    have ha : b.Samples o r := by
      intro k
      refine ⟨F k, hk k, hf k, (eventually_ge_atTop k).mono fun n hn i hi ↦ ht n i ?_⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hi⟩
    exact ⟨⟨r, ha.gromov h g⟩, (toGromov_eq h g ha).symm, hr⟩

theorem toGromov_gateRow (h : D.IsWallMap W) (g : D.IsMedianGraph) (hs : S.Nonempty)
    (he : gateRow W S b.val = d.val) (o : V) : b.toGromov h g o = d.toGromov h g o := by
  apply toGromov_eq_of_infinite h g
  intro hf
  obtain ⟨p, hp⟩ := hs
  apply d.infinite_diff h g o
  refine (hf.union (h.count (g.connected p o)).1).subset ?_
  intro i hi
  by_cases hb : i ∈ b.val ∆ W o
  · exact Or.inl ⟨hb, hi⟩
  right
  by_contra hn
  have ht : i ∈ W p ↔ i ∈ b.val := by
    rw [mem_symmDiff] at hn hb
    tauto
  have hh := (agree_gateRow W S b.val i).mpr ⟨p, hp, ht⟩
  rw [he] at hh
  rw [mem_symmDiff] at hi hb
  tauto

theorem gateRow_notMem_iff_represented (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : S.Nonempty) (hc : D.IsIntervalConvex S) (ht : D.HasThinTriangles C) (o : V) :
    gateRow W S b.val ∉ range W ↔ (b.toGromov h g o).Represented S := by
  rw [represented_iff_adherent h g]
  constructor
  · intro hn
    let d : Boundary W := ⟨_, gateRow_consistent h g hs hc b.property.1, hn⟩
    exact ⟨d, (toGromov_gateRow h g hs rfl o).symm, fun F ↦
      gateRow_finite h g hs hc b.property.1 F⟩
  · rintro ⟨d, he, hd⟩ ⟨x, hx⟩
    have hf := (toGromov_eq_iff h g ht).mp he
    apply d.infinite_diff h g x
    refine hf.subset ?_
    intro i hi
    by_contra hn
    have heq : i ∈ d.val ↔ i ∈ b.val := by rw [mem_symmDiff] at hn; tauto
    have hu := gateRow_congr (W := W) (s := S) heq
    rw [(gateRow_fixed_iff h g hs hc).mpr hd, ← hx] at hu
    rw [mem_symmDiff] at hi
    tauto

end SimpleGraph.WallDual.Boundary
