/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallDual

/-!
# Distance and majority in the dual graph

**Source.** Nica, [Lemma 4.3 and Proposition 4.5, pp. 303–305](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7).
One bit per wall counts a changed wall once. We derive the median property
using the general wall majority criterion.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.WallDual

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}

private theorem count_le {a b : Vertex W o} (p : (graph W o).Walk a b) :
    (a.val ∆ b.val).ncard ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a d b e p ih =>
    rw [Walk.length_cons]
    obtain ⟨i, hi⟩ := e
    have he : a.val ∆ b.val = (a.val ∆ d.val) ∆ (d.val ∆ b.val) := by
      rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    have hn := ncard_le_ncard (s := (a.val ∆ d.val) ∆ (d.val ∆ b.val))
      symmDiff_subset_union ((finite_diff a d).union (finite_diff d b))
    have hu := ncard_union_le (a.val ∆ d.val) (d.val ∆ b.val)
    rw [he]
    rw [hi, ncard_singleton] at hu
    rw [hi] at hn ⊢
    omega

theorem walk_length (h : D.IsWallMap W) (c : D.Connected) (a b : Vertex W o) :
    ∃ p : (graph W o).Walk a b, p.length = (a.val ∆ b.val).ncard := by
  induction hn : (a.val ∆ b.val).ncard using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases he : a = b
    · subst a
      exact ⟨.nil, by simp_all⟩
    obtain ⟨d, e, hd⟩ := step h c a b he
    obtain ⟨p, hp⟩ := ih (d.val ∆ b.val).ncard (by omega) d rfl
    exact ⟨.cons e p, by rw [Walk.length_cons, hp, hd, hn]⟩

theorem connected (h : D.IsWallMap W) (c : D.Connected) (o : V) :
    (graph W o).Connected where
  preconnected a b := ⟨(walk_length h c a b).choose⟩
  nonempty := ⟨principal h c o o⟩

theorem dist_eq (h : D.IsWallMap W) (c : D.Connected) (a b : Vertex W o) :
    (graph W o).dist a b = (a.val ∆ b.val).ncard := by
  obtain ⟨p, hp⟩ := walk_length h c a b
  obtain ⟨q, hq⟩ := (connected h c o).exists_walk_length_eq_dist a b
  exact le_antisymm ((dist_le p).trans_eq hp) ((count_le q).trans_eq hq)

theorem dist_principal (h : D.IsWallMap W) (c : D.Connected) (o x y : V) :
    (graph W o).dist (principal h c o x) (principal h c o y) = D.dist x y :=
  (dist_eq h c _ _).trans (h.dist_eq c x y).symm

theorem majority_consistent {a b d : Set ι} (ha : Consistent W a)
    (hb : Consistent W b) (hd : Consistent W d) :
    Consistent W (wallMajority a b d) := by
  intro i j
  obtain ⟨x, hx, hx'⟩ := ha i j
  obtain ⟨y, hy, hy'⟩ := hb i j
  obtain ⟨z, hz, hz'⟩ := hd i j
  by_contra hn
  have nx := fun h k ↦ hn ⟨x, h, k⟩
  have ny := fun h k ↦ hn ⟨y, h, k⟩
  have nz := fun h k ↦ hn ⟨z, h, k⟩
  simp only [side, mem_ofPred_eq, wallMajority, mem_union, mem_inter_iff] at *
  grind

theorem isMedianGraph (h : D.IsWallMap W) (c : D.Connected) (o : V) :
    (graph W o).IsMedianGraph := by
  have hw : (graph W o).IsWallMap (fun v ↦ v.val) :=
    (connected h c o).isWallMap_iff.mpr (dist_eq h c)
  apply (hw.isMedianGraph_iff (connected h c o)).mpr
  intro a b d
  refine ⟨⟨_, majority_consistent a.property.1 b.property.1 d.property.1, ?_⟩, rfl⟩
  apply ((a.property.2.union b.property.2).union d.property.2).subset
  intro i
  simp only [wallMajority, mem_symmDiff, mem_inter_iff, mem_union]
  tauto

end SimpleGraph.WallDual
