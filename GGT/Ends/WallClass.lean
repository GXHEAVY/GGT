/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.CommonWalls

/-!
# A Gromov class for every wall choice

**Sources.** Beyrer and Fioravanti, [§2.4, p. 18](https://arxiv.org/pdf/1810.08087#page=18),
give the product formula. Compare Oyakawa,
[Lemma 5.3](https://arxiv.org/pdf/2509.04613v2#page=21),
for a ray map in the hyperbolic case. We use finite requests and the
generated equivalence of Gromov sequences, without hyperbolicity.
-/

@[expose] public section

open Filter Set
open scoped symmDiff

namespace SimpleGraph.WallDual.Boundary

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}
    {b d : Boundary W} {r s : D.GromovSeq o}

private theorem shared (h : D.IsWallMap W) (g : D.IsMedianGraph) {u v : ℕ → V}
    (e : ∀ k : ℕ, ∃ F : Finset ι, k < F.card ∧ (F : Set ι) ⊆ b.val ∆ W o ∧
      (F : Set ι) ⊆ d.val ∆ W o ∧ ∀ᶠ n in atTop, u n ∈ b.sector F ∧ v n ∈ d.sector F) :
    D.SharesProducts o u v := by
  intro k
  obtain ⟨F, hk, hf, hd, ht⟩ := e k
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have := h.common_bound g (sector_diff hf (hN i hi).1) (sector_diff hd (hN j hj).2)
  omega

theorem Samples.eq (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hr : b.Samples o r.val) (hs : b.Samples o s.val) :
    GromovBoundary.mk r = GromovBoundary.mk s := by
  classical
  choose F hF hf hu using hr
  choose G hG hg hv using hs
  obtain ⟨t, ht⟩ := b.realize h g fun k ↦ F k ∪ G k
  have ft (k : ℕ) : ∀ᶠ n in atTop, t n ∈ b.sector (F k) :=
    (ht k).mono fun _ hx i hi ↦ hx i (Finset.mem_union_left _ hi)
  have gt (k : ℕ) : ∀ᶠ n in atTop, t n ∈ b.sector (G k) :=
    (ht k).mono fun _ hx i hi ↦ hx i (Finset.mem_union_right _ hi)
  have he : b.Samples o t := fun k ↦ ⟨F k, hF k, hf k, ft k⟩
  refine Eq.trans (b := GromovBoundary.mk ⟨t, he.gromov h g⟩)
    (GromovBoundary.sound ?_) (GromovBoundary.sound ?_)
  · exact shared (b := b) (d := b) h g fun k ↦ ⟨F k, hF k, hf k, hf k, (hu k).and (ft k)⟩
  · exact shared (b := b) (d := b) h g fun k ↦ ⟨G k, hG k, hg k, hg k, (gt k).and (hv k)⟩

noncomputable def toGromov (b : Boundary W) (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (o : V) : D.GromovBoundary o :=
  GromovBoundary.mk (b.exists_samples h g o ∅).choose

theorem toGromov_eq (h : D.IsWallMap W) (g : D.IsMedianGraph) (hr : b.Samples o r.val) :
    b.toGromov h g o = GromovBoundary.mk r :=
  Samples.eq h g (b.exists_samples h g o ∅).choose_spec.1 hr

theorem toBallEnd_toGromov (b : Boundary W) (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (o : V) : (b.toGromov h g o).toBallEnd g.connected = b.toBallEnd h g o := by
  obtain ⟨r, hr, _⟩ := b.exists_samples h g o ∅
  rw [toGromov_eq h g hr]
  apply (r.property.exists_ballEnd g.connected).unique (GromovBoundary.reaches g.connected r)
  intro k
  obtain ⟨F, hk, hf, ht⟩ := hr k
  obtain ⟨G, hg⟩ := b.tendsToBall h g o k
  obtain ⟨x, hx, hy⟩ := b.sectors_meet h g F G
  filter_upwards [ht] with n hn
  apply g.connected.mem_of_product (hg hy)
  have := h.common_bound g (sector_diff hf hn) (sector_diff hf hx)
  omega

theorem toGromov_eq_of_infinite (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hi : ((b.val ∆ W o) ∩ (d.val ∆ W o)).Infinite) :
    b.toGromov h g o = d.toGromov h g o := by
  choose F hf hk using fun k ↦ hi.exists_subset_card_eq (k + 1)
  obtain ⟨u, hu⟩ := b.realize h g F
  obtain ⟨v, hv⟩ := d.realize h g F
  have hs : b.Samples o u := fun k ↦
    ⟨F k, by rw [hk]; omega, (hf k).trans inter_subset_left, hu k⟩
  have ht : d.Samples o v := fun k ↦
    ⟨F k, by rw [hk]; omega, (hf k).trans inter_subset_right, hv k⟩
  rw [toGromov_eq (r := ⟨u, hs.gromov h g⟩) h g hs,
    toGromov_eq (r := ⟨v, ht.gromov h g⟩) h g ht]
  apply GromovBoundary.sound
  exact shared (b := b) (d := d) h g fun k ↦ ⟨F k, by rw [hk]; omega,
    (hf k).trans inter_subset_left, (hf k).trans inter_subset_right, (hu k).and (hv k)⟩

theorem toGromov_eq_of_finite (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hf : (b.val ∆ d.val).Finite) (o : V) : b.toGromov h g o = d.toGromov h g o := by
  apply toGromov_eq_of_infinite h g
  intro he
  apply b.infinite_diff h g o
  refine (he.union hf).subset ?_
  intro i hi
  simp only [mem_union, mem_inter_iff, mem_symmDiff] at hi ⊢
  tauto

end SimpleGraph.WallDual.Boundary
