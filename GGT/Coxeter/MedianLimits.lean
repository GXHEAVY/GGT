/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Median
public import GGT.Coxeter.TypeA2

/-!
# Limits of the right-angled median calculation

**Source.** [Gaetz and Gao, Proposition 5.1](https://escholarship.org/content/qt0hz0g20z/qt0hz0g20z.pdf#page=12)
assume right angles. We test the formula on the two length-two prefixes of
the type A₂ braid. We also check the effect of adding a generator.
-/

@[expose] public section

open SimpleGraph Set

namespace CoxeterSystem

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

theorem inter_braid :
    cs.leftInversions (cs.wordProd [0, 1]) ∩ cs.leftInversions (cs.wordProd [1, 0]) =
      {cs.wordProd [0, 1, 0]} := by
  obtain ⟨_, he, hs, ht⟩ := cs.reduced_braid_A₂
  have hne : cs.simple 0 ≠ cs.simple 1 := by
    intro h
    have hl := cs.length_sts
    simp [wordProd_cons, h, length_simple] at hl
  have h₁ : cs.IsReduced [0, 1] := hs.take 2
  have h₂ : cs.IsReduced [1, 0] := ht.take 2
  rw [cs.leftInversions_wordProd h₁, cs.leftInversions_wordProd h₂]
  simp only [wordProd_cons, wordProd_nil, mul_one, ← mul_assoc] at he ⊢
  ext t
  simp only [mem_inter_iff, mem_ofPred_eq, leftInvSeq, List.map_nil, List.map_cons,
    MulAut.conj_apply, inv_simple, List.mem_cons, List.not_mem_nil, or_false, mem_singleton_iff]
  grind

theorem inter_braid_missing :
    cs.leftInversions (cs.wordProd [0, 1]) ∩ cs.leftInversions (cs.wordProd [1, 0]) ∉
      range cs.leftInversions := by
  rw [cs.inter_braid]
  rintro ⟨m, hm⟩
  have h : cs.length m = 1 := by rw [← cs.ncard_leftInversions, hm, ncard_singleton]
  obtain ⟨i, rfl⟩ := cs.length_eq_one_iff.mp h
  rw [cs.leftInversions_simple, singleton_eq_singleton_iff] at hm
  have he := cs.length_sts
  rw [← hm, cs.length_simple] at he
  contradiction

theorem weakMeet_braid (v : W) :
    cs.WeakPrefix v (cs.wordProd [0, 1]) ∧ cs.WeakPrefix v (cs.wordProd [1, 0]) ↔
      cs.WeakPrefix v 1 := by
  rw [WeakPrefix, WeakPrefix, WeakPrefix, ← subset_inter_iff, cs.leftInversions_one]
  constructor
  · intro h
    by_contra hn
    obtain ⟨t, ht, _⟩ := not_subset.mp hn
    apply cs.inter_braid_missing
    refine ⟨v, h.antisymm ?_⟩
    rw [cs.inter_braid] at h ⊢
    exact singleton_subset_iff.mpr ((mem_singleton_iff.mp (h ht)) ▸ ht)
  · exact fun h ↦ h.trans (empty_subset _)

theorem not_median_A₂ : ¬ (mulCayley (range cs.simple)).IsMedianGraph := by
  intro g
  obtain ⟨m, hm, _⟩ := g.median (cs.wordProd [0, 1]) (cs.wordProd [1, 0]) 1
  exact cs.inter_braid_missing ⟨m, (cs.isMedianVertex_one_iff _ _ _).mp hm⟩

end CoxeterSystem

namespace SimpleGraph

theorem IsMedianGraph.no_triangle {V : Type*} {D : SimpleGraph V} (g : D.IsMedianGraph)
    {x y z : V} (e : D.Adj x y) (f : D.Adj y z) (h : D.Adj x z) : False := by
  obtain ⟨m, ⟨hm, hx, hy⟩, _⟩ := g.median x y z
  rw [g.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr e, dist_comm (u := x)] at hm
  rw [g.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr h.symm] at hx
  rw [g.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr f.symm] at hy
  omega

/-- Adding a two-letter shortcut closes a triangle at the identity. -/
theorem not_median_insert_mul {W : Type*} [Group W] {s t : W} {S : Set W}
    (hs : s ∈ S) (ht : t ∈ S) (h : s ≠ 1) (k : t ≠ 1) (l : s * t ≠ 1) :
    ¬ (mulCayley (insert (s * t) S)).IsMedianGraph := by
  intro g
  apply g.no_triangle (x := 1) (y := s) (z := s * t)
  · exact (mulCayley_adj' _ _ _).mpr ⟨Ne.symm h, s, mem_insert_of_mem _ hs, Or.inl (one_mul _)⟩
  · exact (mulCayley_adj' _ _ _).mpr ⟨by simpa using k, t, mem_insert_of_mem _ ht,
      Or.inl rfl⟩
  · exact (mulCayley_adj' _ _ _).mpr ⟨Ne.symm l, _, mem_insert _ _, Or.inl (one_mul _)⟩

end SimpleGraph
