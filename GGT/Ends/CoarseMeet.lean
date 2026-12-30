/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.CoarseContainment

/-!
# Greatest lower bounds for coarse containment

**Source.** Bowditch, [§15, p. 69](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70),
defines binary coarse intersection by stabilisation and states
its preservation by quasi-isometric embeddings. We use the order
property and compare it to stabilisation for finite families.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V W ι : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {S T : Set V}
    {F : ι → Set V} {G : ι → Set W}

/-- A greatest lower bound for containment up to a bounded neighbourhood. -/
def IsCoarseIntersection (D : SimpleGraph V) (F : ι → Set V) (S : Set V) : Prop :=
  ∀ X, D.CoarselyContained X S ↔ ∀ i, D.CoarselyContained X (F i)

/-- The intersection of the closed neighbourhoods of a fixed radius. -/
def commonNeighbourhood (D : SimpleGraph V) (F : ι → Set V) (r : ℕ) : Set V :=
  {x | ∀ i, ∃ y ∈ F i, D.dist x y ≤ r}

theorem coarselyContained_all_iff [Finite ι] {X : Set V} :
    (∀ i, D.CoarselyContained X (F i)) ↔ ∃ r, X ⊆ D.commonNeighbourhood F r := by
  constructor
  · intro h
    choose r hr using h
    obtain ⟨R, hR⟩ := (finite_range r).bddAbove
    refine ⟨R, fun x hx i ↦ ?_⟩
    obtain ⟨y, hy, he⟩ := hr i x hx
    exact ⟨y, hy, he.trans (hR (mem_range_self i))⟩
  rintro ⟨r, hr⟩ i
  exact ⟨r, fun x hx ↦ hr hx i⟩

theorem isCoarseIntersection_iff [Finite ι] (c : D.Connected) :
    D.IsCoarseIntersection F S ↔
      ∃ r, ∀ s ≥ r, D.CoarselyEqual S (D.commonNeighbourhood F s) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := coarselyContained_all_iff.mp
      ((h S).mp (.of_subset (Set.Subset.refl _)))
    refine ⟨r, fun s hs ↦ ⟨.of_subset ?_, (h _).mpr ?_⟩⟩
    · intro x hx i
      obtain ⟨y, hy, he⟩ := hr hx i
      exact ⟨y, hy, he.trans hs⟩
    exact fun i ↦ ⟨s, fun _ hx ↦ hx i⟩
  rintro ⟨r, hr⟩ X
  constructor
  · intro h i
    exact (h.trans (hr r le_rfl).1 c).trans ⟨r, fun _ hx ↦ hx i⟩ c
  intro h
  obtain ⟨s, hs⟩ := coarselyContained_all_iff.mp h
  refine CoarselyContained.trans (.of_subset ?_) (hr (max r s) (le_max_left _ _)).2 c
  intro x hx i
  obtain ⟨y, hy, he⟩ := hs hx i
  exact ⟨y, hy, he.trans (le_max_right _ _)⟩

theorem IsCoarseIntersection.image [Nonempty ι] (h : D.IsCoarseIntersection F S)
    (c : D.Connected) (d : E.Connected) {f : V → W}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f)
    (hg : ∀ i, E.CoarselyEqual (f '' F i) (G i)) :
    E.IsCoarseIntersection G (f '' S) := by
  intro Y
  constructor
  · intro hy i
    have hs := (h S).mp (.of_subset (Set.Subset.refl _)) i
    exact (hy.trans ((c.coarselyContained_image_iff d hf).mpr hs) d).trans (hg i).1 d
  intro hy
  have hY (i) := (hy i).trans (hg i).2 d
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨R, hR⟩ := hY i
  let X := {x | ∃ y ∈ Y, E.dist y (f x) ≤ R}
  have hyx : E.CoarselyContained Y (f '' X) := by
    refine ⟨R, fun y hy' ↦ ?_⟩
    obtain ⟨_, ⟨x, _, rfl⟩, he⟩ := hR y hy'
    exact ⟨_, ⟨x, ⟨y, hy', he⟩, rfl⟩, he⟩
  have hxy : E.CoarselyContained (f '' X) Y := by
    refine ⟨R, ?_⟩
    rintro _ ⟨x, ⟨y, hy', he⟩, rfl⟩
    exact ⟨y, hy', dist_comm.trans_le he⟩
  refine hyx.trans ((c.coarselyContained_image_iff d hf).mpr ((h X).mpr ?_)) d
  exact fun j ↦ (c.coarselyContained_image_iff d hf).mp (hxy.trans (hY j) d)

theorem IsCoarseIntersection.unique (h : D.IsCoarseIntersection F S)
    (g : D.IsCoarseIntersection F T) : D.CoarselyEqual S T :=
  ⟨(g S).mpr ((h S).mp (.of_subset (Set.Subset.refl _))),
    (h T).mpr ((g T).mp (.of_subset (Set.Subset.refl _)))⟩

end SimpleGraph
