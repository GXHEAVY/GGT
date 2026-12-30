/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Median
public import GGT.Metric.Walls

/-!
# Majority coordinates for graph medians

**Source.** Gregor, *Hypercube problems*,
[Lecture 5, Proposition 7](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=4)
uses coordinatewise majority in a finite cube. We work with a supplied wall map,
allow infinitely many labels and test whether the majority lies in the image.
-/

@[expose] public section

namespace SimpleGraph

open Set
open scoped symmDiff

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {x y z m n : V}

/-- Labels present in at least two of the three sets. -/
def wallMajority (a b c : Set ι) : Set ι := (a ∩ b) ∪ (b ∩ c) ∪ (c ∩ a)

theorem IsWallMap.isMedianVertex_iff (h : D.IsWallMap W) (c : D.Connected) :
    D.IsMedianVertex x y z m ↔ W m = wallMajority (W x) (W y) (W z) := by
  simp only [IsMedianVertex, h.mem_vertexInterval_iff c, Set.disjoint_left,
    Set.ext_iff, wallMajority, mem_union, mem_inter_iff, Set.symmDiff_def, mem_sdiff]
  constructor
  · rintro ⟨a, b, d⟩ i
    specialize a (a := i)
    specialize b (a := i)
    specialize d (a := i)
    grind
  · intro e
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;> specialize e i <;> grind

theorem IsWallMap.median_unique (h : D.IsWallMap W) (c : D.Connected)
    (hm : D.IsMedianVertex x y z m) (hn : D.IsMedianVertex x y z n) : m = n :=
  h.injective c <| ((h.isMedianVertex_iff c).mp hm).trans ((h.isMedianVertex_iff c).mp hn).symm

/-- The image must realise each majority. Uniqueness follows from the wall metric. -/
theorem IsWallMap.isMedianGraph_iff (h : D.IsWallMap W) (c : D.Connected) :
    D.IsMedianGraph ↔ ∀ x y z, wallMajority (W x) (W y) (W z) ∈ range W := by
  constructor
  · intro g x y z
    obtain ⟨m, hm, _⟩ := g.median x y z
    exact ⟨m, (h.isMedianVertex_iff c).mp hm⟩
  · intro hc
    refine ⟨c, fun x y z ↦ ?_⟩
    obtain ⟨m, hm⟩ := hc x y z
    have p := (h.isMedianVertex_iff c).mpr hm
    exact ⟨m, p, fun _ q ↦ h.median_unique c q p⟩

end SimpleGraph
