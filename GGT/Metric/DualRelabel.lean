/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallRelabel
public import GGT.Metric.DualDistance

/-!
# Separating walls and changes of labels

**Source.** Nica, [§4, pp. 303–304](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7),
counts a pair of complementary halfspaces once. Compare
[Proposition 4.11, p. 307](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=11)
for extending morphisms. We treat the identity on a connected graph
with two exact coordinate systems and possibly different basepoints.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.WallDual

variable {V ι κ : Type*} {D : SimpleGraph V} {W : V → Set ι} {U : V → Set κ}
  {s t : Set ι}

theorem mem_diff_iff_side_notMem (ht : Consistent W t) (s : Set ι) (i : ι) :
    i ∈ s ∆ t ↔ side W s i ∉ chosen W t := by
  rw [mem_symmDiff]
  obtain ⟨x, hx, _⟩ := ht i i
  constructor
  · intro hi hm
    obtain ⟨y, hy, hy'⟩ :=
      ht.meet_chosen ⟨x⟩ hm (side_mem_chosen W t i)
    change (i ∈ W y ↔ i ∈ s) at hy
    change (i ∈ W y ↔ i ∈ t) at hy'
    tauto
  · intro hn
    by_contra hi
    have he : i ∈ s ↔ i ∈ t := by tauto
    have hs : side W s i = side W t i := by
      ext y
      simp [side, he]
    exact hn (hs.symm ▸ side_mem_chosen W t i)

/-- Keep the side selected by the first choice on each disputed wall.
This works even for infinitely many disputed walls. -/
theorem bijOn_diff (h : D.IsWallMap W) (c : D.Connected)
    (hs : Consistent W s) (ht : Consistent W t) :
    BijOn (side W s) (s ∆ t) (chosen W s \ chosen W t) := by
  refine ⟨fun i hi ↦ ⟨side_mem_chosen _ _ _, (mem_diff_iff_side_notMem ht s i).mp hi⟩,
    ?_, ?_⟩
  · intro i hi j _ he
    obtain ⟨x, hx, _⟩ := hs i i
    obtain ⟨y, hy, _⟩ := ht i i
    refine eq_of_side_eq h c he ⟨x, hx⟩ ⟨y, ?_⟩
    rw [mem_symmDiff] at hi
    change (i ∈ W y ↔ i ∈ t) at hy
    change ¬ (i ∈ W y ↔ i ∈ s)
    tauto
  · rintro A ⟨rfl | ⟨i, rfl⟩, hn⟩
    · exact (hn (.inl rfl)).elim
    · exact ⟨i, (mem_diff_iff_side_notMem ht s i).mpr hn, rfl⟩

noncomputable def diffEquiv (h : D.IsWallMap W) (k : D.IsWallMap U)
    (c : D.Connected) (hs : Consistent W s) (ht : Consistent W t) :
    ↥(s ∆ t) ≃ ↥(relabel W U s ∆ relabel W U t) := by
  refine (bijOn_diff h c hs ht).equiv.trans ?_
  have hnew := bijOn_diff k c (hs.relabel h k c) (ht.relabel h k c)
  rw [chosen_relabel h k c hs, chosen_relabel h k c ht] at hnew
  exact hnew.equiv.symm

theorem finite_diff_relabel (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (hs : Consistent W s) (ht : Consistent W t) :
    (relabel W U s ∆ relabel W U t).Finite ↔ (s ∆ t).Finite := by
  rw [(bijOn_diff k c (hs.relabel h k c) (ht.relabel h k c)).finite_iff_finite,
    chosen_relabel h k c hs, chosen_relabel h k c ht,
    (bijOn_diff h c hs ht).finite_iff_finite]

/-- Using semicubes based at p, the positive coordinates are exactly
the selected sides of the walls separating the choice from p. -/
theorem relabel_edgeSides (h : D.IsWallMap W) (c : D.Connected)
    (hs : Consistent W s) (p : V) :
    relabel W (D.edgeSides p) s = side W s '' (s ∆ W p) := by
  have k := h.isWallMap_edgeSides c p
  have hp : Consistent W (W p) := (principal h c p p).property.1
  have hq : D.edgeSides p p = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hm ↦ hm.2.1 hm.1
  have hd := (bijOn_diff k c (hs.relabel h k c) (hp.relabel h k c)).image_eq
  rw [chosen_relabel h k c hs, chosen_relabel h k c hp,
    relabel_vertex h k c p, hq] at hd
  simp only [symmDiff_def, sdiff_empty, empty_sdiff, union_empty] at hd
  rw [(bijOn_diff h c hs hp).image_eq, ← hd]
  symm
  refine (image_congr (g := id) ?_).trans (image_id _)
  intro A ha
  obtain ⟨x, hx, _⟩ := hs.relabel h k c A A
  have hmem : A ∈ D.edgeSides p x := (show A ∈ D.edgeSides p x ↔ _ from hx).mpr ha
  ext y
  change (A ∈ D.edgeSides p y ↔ A ∈ relabel W (D.edgeSides p) s) ↔ y ∈ A
  rw [iff_true_intro ha, iff_true]
  exact ⟨fun hm ↦ hm.1, fun hy ↦ ⟨hy, hmem.2⟩⟩

variable {o : V}

def moveVertex (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (p : V) (a : Vertex W o) : Vertex U p := by
  refine ⟨relabel W U a.val, a.property.1.relabel h k c, ?_⟩
  have hf := finite_diff a (principal h c o p)
  have hp : Consistent W (W p) := (principal h c o p).property.1
  have hm := (finite_diff_relabel h k c a.property.1 hp).mpr hf
  rwa [relabel_vertex h k c] at hm

theorem dist_moveVertex (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (p : V) (a b : Vertex W o) :
    (graph U p).dist (moveVertex h k c p a) (moveVertex h k c p b) = (graph W o).dist a b := by
  rw [dist_eq k c, dist_eq h c]
  exact (ncard_congr' (diffEquiv h k c a.property.1 b.property.1)).symm

/-- The isomorphism carries the principal copy of every vertex to itself. -/
def changeIso (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected) (o p : V) :
    graph W o ≃g graph U p where
  toFun := moveVertex h k c p
  invFun := moveVertex k h c o
  left_inv a := Subtype.ext (relabel_relabel h k c a.property.1)
  right_inv b := Subtype.ext (relabel_relabel k h c b.property.1)
  map_rel_iff' := by
    intro a b
    change (graph U p).Adj (moveVertex h k c p a) (moveVertex h k c p b) ↔ (graph W o).Adj a b
    rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, dist_moveVertex h k c]

theorem changeIso_principal (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (o p x : V) : changeIso h k c o p (principal h c o x) = principal k c p x :=
  Subtype.ext (relabel_vertex h k c x)

end SimpleGraph.WallDual
