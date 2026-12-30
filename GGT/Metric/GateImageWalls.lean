/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GateImage
public import GGT.Metric.GateWalls
public import GGT.Metric.Semicube

/-!
# Projecting twice with exact wall coordinates

**Source.** Behrstock, Hagen and Sisto,
[proof of Lemma 2.6, pp. 1745–1746](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=15),
identify the hyperplanes crossing an image in a CAT(0) cube complex.
We use their argument for graph labels. It gives an ambient version of
the two steps in Dress and Scharlau,
[proof of Theorem (c), p. 117](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=126).
Compare the sign rule in Knauer and Marc,
[Lemma 4.6](https://www.ub.edu/comb/koljaknauer/topegraphs_rev2dcg.pdf#page=18).
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {s t : Set V}
  {x y a b : V} {i : ι}

/-- Both values of the label occur on the set. -/
def wallCuts (W : V → Set ι) (s : Set V) (i : ι) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, i ∈ W x ∆ W y

theorem IsGate.agree_of_cut (p : D.IsGate s x a) (h : D.IsWallMap W) (c : D.Connected)
    (hi : wallCuts W s i) : i ∈ W x ↔ i ∈ W a := by
  obtain ⟨u, hu, v, hv, ei⟩ := hi
  rw [p.agree_iff h c]
  by_cases e : i ∈ W x ↔ i ∈ W u
  · exact ⟨u, hu, e⟩
  rw [mem_symmDiff] at ei
  exact ⟨v, hv, by tauto⟩

/-- The forward implication uses only the gates witnessing image membership. -/
theorem IsWallMap.cuts_of_gateImage (h : D.IsWallMap W) (c : D.Connected)
    (hi : wallCuts W (D.gateImage s t) i) : wallCuts W s i ∧ wallCuts W t i := by
  obtain ⟨a, ⟨x, hx, p⟩, b, ⟨y, hy, q⟩, e⟩ := hi
  have hs : wallCuts W s i := ⟨a, p.1, b, q.1, e⟩
  refine ⟨hs, x, hx, y, hy, ?_⟩
  rwa [mem_symmDiff, p.agree_of_cut h c hs, q.agree_of_cut h c hs, ← mem_symmDiff]

theorem IsWallMap.cuts_gateImage_iff (h : D.IsWallMap W) (c : D.Connected)
    (hg : ∀ x ∈ t, ∃ a, D.IsGate s x a) :
    wallCuts W (D.gateImage s t) i ↔ wallCuts W s i ∧ wallCuts W t i := by
  refine ⟨h.cuts_of_gateImage c, ?_⟩
  rintro ⟨hs, x, hx, y, hy, e⟩
  obtain ⟨a, p⟩ := hg x hx
  obtain ⟨b, q⟩ := hg y hy
  refine ⟨a, ⟨x, hx, p⟩, b, ⟨y, hy, q⟩, ?_⟩
  rwa [mem_symmDiff, ← p.agree_of_cut h c hs, ← q.agree_of_cut h c hs, ← mem_symmDiff]

/-- No assumption about gates at other inputs is needed. -/
theorem IsWallMap.gateImage_two_steps (h : D.IsWallMap W) (c : D.Connected)
    (q : D.IsGate t x b) (p : D.IsGate s b a) : D.IsGate (D.gateImage s t) x a := by
  have ha : a ∈ D.gateImage s t := ⟨b, q.1, p⟩
  refine ⟨ha, fun z hz ↦ (h.mem_vertexInterval_iff c).mpr (Set.disjoint_left.mpr ?_)⟩
  intro i hi ei
  have ⟨hs, ht⟩ := h.cuts_of_gateImage c ⟨a, ha, z, hz, ei⟩
  have := (q.agree_of_cut h c ht).trans (p.agree_of_cut h c hs)
  rw [mem_symmDiff] at hi
  tauto

theorem IsMedianGraph.gateImage_two_steps (g : D.IsMedianGraph)
    (q : D.IsGate t x b) (p : D.IsGate s b a) : D.IsGate (D.gateImage s t) x a :=
  (g.isWallMap_edgeSides x).gateImage_two_steps g.connected q p

end SimpleGraph
