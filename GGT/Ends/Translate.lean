/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Map
public import GGT.GroupAction.GraphOrbit

/-!
# Translating finite cuts into prescribed components

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§21.A](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246).
We give the finite-cut geometry for the argument excluding isolated ends.
-/

public section

namespace SimpleGraph

open Set MulAction

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}

/-- A graph map that avoids the target cut on one component sends that
component into the component containing any one of its images. -/
theorem ComponentCompl.mapsTo_of_mem {K : Set V} {L : Set W}
    {C : D.ComponentCompl K} {U : E.ComponentCompl L} {f : V → W}
    (ha : ∀ ⦃x y⦄, D.Adj x y → E.Adj (f x) (f y)) (ho : ∀ x ∈ C, f x ∉ L)
    {x : V} (hx : x ∈ C) (hu : f x ∈ U) : MapsTo f C.supp U.supp := by
  intro y hy
  have step (a b : V) (hb : b ∉ K) (h : D.Adj a b) (hm : a ∈ C ∧ f a ∈ U) :
      b ∈ C ∧ f b ∈ U := by
    have hc := mem_of_adj a b hm.1 hb h
    exact ⟨hc, mem_of_adj _ _ hm.2 (ho b hc) (ha h)⟩
  have he := eq_of_mem (fun v ↦ v ∈ C ∧ f v ∈ U)
    (fun a b ha hb h ↦ propext ⟨step a b hb h, step b a ha h.symm⟩) hx hy
  exact (he.mp ⟨hx, hu⟩).2

/-- A component outside a second cut, disjoint from the first cut, stays on
the same side of the first cut as the entire second cut. -/
theorem ComponentCompl.subset_of_cut_subset (c : D.Connected) {K L : Set V}
    {C : D.ComponentCompl K} {U : D.ComponentCompl L}
    (hne : L.Nonempty) (hl : L ⊆ C.supp) (ho : Disjoint U.supp K) : U.supp ⊆ C.supp := by
  obtain ⟨⟨x, y⟩, hx, hy, h⟩ := exists_adj_boundary_pair c.preconnected hne U
  have out : ∀ x ∈ U, x ∉ K := fun _ hx ↦ Set.disjoint_left.mp ho hx
  exact mapsTo_of_mem (f := id) (fun _ _ h ↦ h) out hx
    (mem_of_adj y x (hl hy) (out x hx) h.symm)

namespace InvariantUnder

variable {G : Type*} [Group G] [MulAction G V] (ha : D.InvariantUnder G)

include ha

/-- Translating the cut sends any component onto a component. -/
theorem exists_smul_component (g : G) {S L : Set V} (he : ∀ x, g • x ∈ L ↔ x ∈ S)
    (C : D.ComponentCompl S) :
    ∃ U : D.ComponentCompl L, ∀ x, g • x ∈ U ↔ x ∈ C := by
  obtain ⟨x, hx⟩ := C.nonempty
  have ho : ∀ y ∈ C, g • y ∉ L := fun y hy ↦ mt (he y).mp hy.choose
  let U := D.componentComplMk (ho x hx)
  have hu : g • x ∈ U := D.componentComplMk_mem _
  have h₁ := ComponentCompl.mapsTo_of_mem (f := (g • ·))
    (fun a b h ↦ (ha g a b).mpr h) ho hx hu
  have ho' : ∀ y ∈ U, g⁻¹ • y ∉ S := by
    intro y hy h
    exact hy.choose (by simpa using (he _).mpr h)
  have h₂ := ComponentCompl.mapsTo_of_mem (f := (g⁻¹ • ·)) (U := C)
    (fun a b h ↦ (ha g⁻¹ a b).mpr h) ho' hu (by simpa using hx)
  refine ⟨U, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ h₁ hy⟩⟩
  have h : g⁻¹ • g • y ∈ C := h₂ hy
  rw [inv_smul_smul] at h
  exact h

/-- Put a translate of a given finite set deep in an infinite component.
The old cut then lies in a single component outside the translate. -/
theorem exists_deep_translate [Finite (orbitRel.Quotient G V)] (c : D.Connected)
    [D.LocallyFinite] {K : Finset V} {C : D.ComponentCompl K}
    (hi : C.supp.Infinite) (S : Finset V) :
    ∃ (g : G) (L : Finset V) (B : D.ComponentCompl L),
      (∀ x, g • x ∈ L ↔ x ∈ S) ∧ (L : Set V) ⊆ C.supp ∧ (K : Set V) ⊆ B.supp := by
  classical
  obtain ⟨o⟩ := c.nonempty
  obtain ⟨R, hR⟩ := ha.exists_radius o
  obtain ⟨r, hr⟩ := ((K ∪ S).finite_toSet.image (fun z ↦ D.dist z o)).bddAbove
  obtain ⟨x, hx, hf⟩ := hi.exists_notMem_finite (c.finite_closedBall o (3 * r + R))
  change ¬D.dist x o ≤ 3 * r + R at hf
  obtain ⟨g, hg⟩ := hR x
  let L := S.image (g • ·)
  have near (z : V) (hz : z ∈ (L : Set V)) : D.dist z x ≤ r + R := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    apply c.dist_triangle (v := g • o) |>.trans
    rw [ha.dist_smul]
    exact Nat.add_le_add (hr (mem_image_of_mem _ (Finset.mem_union_right K hy))) hg
  have far (z : V) (hz : z ∈ (L : Set V)) : r < D.dist z o := by
    have h := near z hz
    rw [dist_comm] at h
    have := c.dist_triangle (u := x) (v := z) (w := o)
    omega
  have out : o ∉ (L : Set V) := fun h ↦ by simpa using far o h
  refine ⟨g, L, D.componentComplMk out, fun y ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp [L, Finset.mem_image]
  · apply c.mem_of_dist_le hx (near z hz)
    intro y hy
    have h : D.dist y o ≤ r := hr (mem_image_of_mem _ (Finset.mem_union_left S hy))
    have ht := c.dist_triangle (u := x) (v := y) (w := o)
    rw [dist_comm (u := x) (v := y)] at ht
    omega
  · exact c.mem_of_dist_le (D.componentComplMk_mem out)
      (hr (mem_image_of_mem _ (Finset.mem_union_left S hz))) far

end InvariantUnder

end SimpleGraph
