/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.Deck
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Proper and cocompact actions on covering spaces

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119).
Near any pair of points at most one translating element can move the first
point near the second. Compactness turns this local statement into finiteness.
-/

@[expose] public section

open Set Topology MulAction

namespace IsQuotientCoveringMap

variable {E M G : Type*} [TopologicalSpace E] [TopologicalSpace M] [Group G] [MulAction G E]
  {p : E → M} (hp : IsQuotientCoveringMap p G)

include hp

theorem compact_orbits [CompactSpace M] : CompactSpace (orbitRel.Quotient G E) := by
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  let q := Quotient.mk (orbitRel G E)
  have he : q ∘ s ∘ p = q := by
    funext x
    exact Quotient.sound (orbitRel_apply.mpr (hp.apply_eq_iff_mem_orbit.mp (hs (p x))))
  have hc : Continuous (q ∘ s) :=
    hp.toIsQuotientMap.continuous_iff.mpr (by
      rw [Function.comp_assoc, he]
      exact continuous_quot_mk)
  have hsurj : Function.Surjective (q ∘ s) := by
    rintro ⟨x⟩
    exact ⟨p x, congrFun he x⟩
  exact hsurj.compactSpace hc

variable [T2Space M]

/-- A neighbourhood of a pair of points intersects at most one action graph. -/
theorem local_unique (x y : E) :
    ∃ W ∈ 𝓝 (x, y), {g : G | ∃ z : E, (z, g • z) ∈ W}.Subsingleton := by
  by_cases he : p y = p x
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he
    obtain ⟨U, hu, hd⟩ := hp.disjoint x
    let W := U ×ˢ ((g⁻¹ • ·) ⁻¹' U)
    have ht : W ∈ 𝓝 (x, g • x) := by
      rw [nhds_prod_eq]
      refine Filter.prod_mem_prod hu ((hp.continuous_const_smul g⁻¹).continuousAt ?_)
      simpa using hu
    have hh (h : G) (z : E) (hz : (z, h • z) ∈ W) : h = g := by
      have hk := hd (g⁻¹ * h) ⟨_, ⟨z, hz.1, rfl⟩, by simpa only [mul_smul] using
        (show g⁻¹ • h • z ∈ U from hz.2)⟩
      exact (inv_mul_eq_one.mp hk).symm
    refine ⟨W, ht, ?_⟩
    rintro h ⟨z, hz⟩ k ⟨w, hw⟩
    exact (hh h z hz).trans (hh k w hw).symm
  · have ho := isOpen_ne_fun (hp.continuous.comp (continuous_snd (X := E)))
      (hp.continuous.comp continuous_fst)
    refine ⟨_, ho.mem_nhds (x := (x, y)) he, ?_⟩
    rintro g ⟨z, hz⟩
    exact (hz (hp.map_smul g)).elim

theorem proper_action : ProperlyDiscontinuousSMul G E where
  finite_disjoint_inter_image {K L} hk hl := by
    let hits (W : Set (E × E)) := {g : G | ∃ z : E, (z, g • z) ∈ W}
    have hf : (hits (K ×ˢ L)).Finite := by
      refine (hk.prod hl).induction_on (p := fun A ↦ (hits A).Finite)
        (by simp [hits]) ?_ ?_ ?_
      · rintro A B hab hb
        exact hb.subset fun g ⟨z, hz⟩ ↦ ⟨z, hab hz⟩
      · intro A B ha hb
        refine (ha.union hb).subset ?_
        rintro g ⟨z, hz | hz⟩
        · exact Or.inl ⟨z, hz⟩
        · exact Or.inr ⟨z, hz⟩
      · rintro ⟨x, y⟩ _
        obtain ⟨W, hw, hs⟩ := hp.local_unique x y
        exact ⟨W, mem_nhdsWithin_of_mem_nhds hw, hs.finite⟩
    refine hf.subset ?_
    rintro g ⟨_, ⟨z, hz, rfl⟩, ht⟩
    exact ⟨z, hz, ht⟩

end IsQuotientCoveringMap
