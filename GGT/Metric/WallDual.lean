/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Halfspace
import Mathlib.Order.Preorder.Finite

/-!
# Consistent choices of sides and the dual graph

**Source.** Nica, [Definition 4.2 and Lemma 4.3, pp. 303–304](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7).
We store one bit per wall and impose pairwise intersection on the chosen
sides. The input is a connected graph with a specified wall map.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.WallDual

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}

/-- Repeated indices test nonemptiness as well. -/
def Consistent (W : V → Set ι) (s : Set ι) : Prop :=
  ∀ i j, (side W s i ∩ side W s j).Nonempty

/-- Stay in the component differing on finitely many walls from o. -/
def Vertex (W : V → Set ι) (o : V) :=
  {s : Set ι // Consistent W s ∧ (s ∆ W o).Finite}

def principal (h : D.IsWallMap W) (c : D.Connected) (o x : V) : Vertex W o :=
  ⟨W x, fun _ _ ↦ ⟨x, Iff.rfl, Iff.rfl⟩, (h.count (c x o)).1⟩

def graph (W : V → Set ι) (o : V) : SimpleGraph (Vertex W o) where
  Adj a b := ∃ i, a.val ∆ b.val = {i}
  symm := ⟨by rintro a b ⟨i, hi⟩; exact ⟨i, (symmDiff_comm _ _).trans hi⟩⟩
  loopless := ⟨by intro a; simp⟩

theorem finite_diff (a b : Vertex W o) : (a.val ∆ b.val).Finite :=
  a.property.2.symmDiff_congr.mpr (by rw [symmDiff_comm]; exact b.property.2)

private theorem flip_consistent (h : D.IsWallMap W) (c : D.Connected)
    (a b : Vertex W o) {i : ι}
    (hi : MinimalFor (· ∈ a.val ∆ b.val) (side W a.val) i) :
    Consistent W (a.val ∆ {i}) := by
  have hd := hi.1
  have same (j : ι) (hj : j ≠ i) : side W (a.val ∆ {i}) j = side W a.val j := by
    ext
    simp [side, mem_symmDiff, hj]
  have flip : side W (a.val ∆ {i}) i = side W b.val i := by
    ext
    simp only [side, mem_ofPred_eq, mem_symmDiff, mem_singleton_iff] at hd ⊢
    tauto
  have meet (j : ι) (hj : j ≠ i) : (side W b.val i ∩ side W a.val j).Nonempty := by
    obtain ⟨x, hx, hx'⟩ := b.property.1 i j
    by_contra hn
    have sub : side W a.val j ⊆ side W a.val i := by
      intro y hy
      have hny : y ∉ side W b.val i := fun hby ↦ hn ⟨y, hby, hy⟩
      simp only [side, mem_ofPred_eq, mem_symmDiff] at hd hny ⊢
      tauto
    have hdj : j ∈ a.val ∆ b.val := by
      have hnx : x ∉ side W a.val j := fun ha ↦ hn ⟨x, hx, ha⟩
      simp only [side, mem_ofPred_eq, mem_symmDiff] at hnx hx' ⊢
      tauto
    apply hj
    apply eq_of_side_eq h c (sub.antisymm (hi.2 hdj sub))
    · exact (a.property.1 j j).mono inter_subset_left
    · exact ⟨x, fun ha ↦ hn ⟨x, hx, ha⟩⟩
  intro j k
  by_cases hj : j = i
  · subst j
    rw [flip]
    by_cases hk : k = i
    · subst k
      rw [flip]
      exact b.property.1 i i
    · rw [same k hk]
      exact meet k hk
  rw [same j hj]
  by_cases hk : k = i
  · subst k
    rw [flip, inter_comm]
    exact meet j hj
  rw [same k hk]
  exact a.property.1 j k

/-- Exchange one minimal chosen side among the disagreements. -/
theorem step (h : D.IsWallMap W) (c : D.Connected) (a b : Vertex W o) (hab : a ≠ b) :
    ∃ d, (graph W o).Adj a d ∧ (d.val ∆ b.val).ncard + 1 = (a.val ∆ b.val).ncard := by
  have hf := finite_diff a b
  have hn : (a.val ∆ b.val).Nonempty :=
    ne_empty_iff_nonempty.mp fun he ↦ hab (Subtype.ext (Set.symmDiff_eq_empty.mp he))
  obtain ⟨i, hi⟩ := hf.exists_minimalFor (side W a.val) _ hn
  have hfin : ((a.val ∆ {i}) ∆ W o).Finite := by
    rw [symmDiff_comm a.val, symmDiff_assoc]
    exact (finite_singleton i).symmDiff a.property.2
  refine ⟨⟨_, flip_consistent h c a b hi, hfin⟩, ⟨i, symmDiff_symmDiff_cancel_left _ _⟩, ?_⟩
  have he : (a.val ∆ {i}) ∆ b.val = (a.val ∆ b.val) \ {i} := by
    have hd := hi.1
    ext j
    by_cases hj : j = i
    · subst j
      simp only [mem_symmDiff, mem_sdiff, mem_singleton_iff] at hd ⊢
      tauto
    · simp [mem_symmDiff, hj]
  exact (congrArg (fun s : Set ι ↦ s.ncard + 1) he).trans (ncard_sdiff_singleton_add_one hi.1 hf)

end SimpleGraph.WallDual
