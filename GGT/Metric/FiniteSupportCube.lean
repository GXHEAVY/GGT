/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.MedianDepth
public import Mathlib.Data.Finset.SymmDiff

/-!
# A sharp example on finite subsets

**Source.** Ovchinnikov, [§2, pp. 2–3](https://arxiv.org/pdf/0704.0010#page=2),
uses finite subsets of an arbitrary set for the hypercube. We compute each
round of median generation from the subsets of size at most two.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace FiniteSupportCube

def graph (ι : Type*) [DecidableEq ι] : SimpleGraph (Finset ι) where
  Adj x y := (x ∆ y).card = 1
  symm := ⟨fun {x y} h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨by simp⟩

variable {ι : Type*} [DecidableEq ι] {x y z : Finset ι}

theorem walk (x y : Finset ι) :
    ∃ p : (graph ι).Walk x y, p.length = (x ∆ y).card := by
  induction hn : (x ∆ y).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : x = y
    · subst x
      exact ⟨.nil, by simp_all⟩
    obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr he
    let w := x ∆ {i}
    have hw : (graph ι).Adj x w := by
      change (x ∆ (x ∆ {i})).card = 1
      rw [symmDiff_symmDiff_cancel_left, Finset.card_singleton]
    have heq : w ∆ y = (x ∆ y).erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp only [w, Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton] at hi ⊢
        tauto
      · simp [w, Finset.mem_symmDiff, hj]
    have hcard : (w ∆ y).card + 1 = n := by
      rw [heq, Finset.card_erase_add_one hi, hn]
    obtain ⟨p, hp⟩ := ih (w ∆ y).card (by omega) w rfl
    exact ⟨.cons hw p, by rw [SimpleGraph.Walk.length_cons, hp, hcard]⟩

theorem connected (ι : Type*) [DecidableEq ι] : (graph ι).Connected where
  preconnected x y := ⟨(walk x y).choose⟩
  nonempty := ⟨∅⟩

theorem card_le_length (p : (graph ι).Walk x y) : (x ∆ y).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x w y h p ih =>
    have he : x ∆ y = (x ∆ w) ∆ (w ∆ y) := by
      rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    have hle := (Finset.card_le_card (Finset.symmDiff_subset_union
      (s := x ∆ w) (t := w ∆ y))).trans (Finset.card_union_le _ _)
    rw [he, SimpleGraph.Walk.length_cons]
    change (x ∆ w).card = 1 at h
    omega

theorem distance (x y : Finset ι) : (graph ι).dist x y = (x ∆ y).card := by
  obtain ⟨p, hp⟩ := walk x y
  obtain ⟨q, hq⟩ := (connected ι).exists_walk_length_eq_dist x y
  exact le_antisymm ((dist_le p).trans_eq hp) ((card_le_length q).trans_eq hq)

theorem walls (ι : Type*) [DecidableEq ι] :
    (graph ι).IsWallMap (fun x ↦ (x : Set ι)) := by
  apply (connected ι).isWallMap_iff.mpr
  intro x y
  rw [distance, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

theorem median_iff {m : Finset ι} : (graph ι).IsMedianVertex x y z m ↔
    ∀ i, i ∈ m ↔ (i ∈ x ∧ i ∈ y) ∨ (i ∈ z ∧ i ∈ x) ∨ (i ∈ z ∧ i ∈ y) := by
  rw [(walls ι).isMedianVertex_iff (connected ι), Set.ext_iff]
  simp only [wallMajority, Set.mem_union, Set.mem_inter_iff, Finset.mem_coe]
  exact forall_congr' fun _ ↦ by tauto

theorem median (ι : Type*) [DecidableEq ι] : (graph ι).IsMedianGraph := by
  apply ((walls ι).isMedianGraph_iff (connected ι)).mpr
  intro a b c
  exact ⟨(a ∩ b) ∪ (b ∩ c) ∪ (c ∩ a), by simp [wallMajority, Set.union_assoc]⟩

theorem weight {m : Finset ι} (hm : (graph ι).IsMedianVertex x y z m) :
    2 * m.card ≤ x.card + y.card + z.card := by
  have ha : m ⊆ x ∪ y := by
    intro i hi
    have := (median_iff.mp hm i).mp hi
    rw [Finset.mem_union]
    tauto
  have hb : m ⊆ (x ∩ y) ∪ z := by
    intro i hi
    have := (median_iff.mp hm i).mp hi
    rw [Finset.mem_union, Finset.mem_inter]
    tauto
  have := Finset.card_le_card ha
  have := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
  have := Finset.card_union_add_card_inter x y
  omega

def sparse (ι : Type*) : Set (Finset ι) := {x | x.card ≤ 2}

theorem round_iff (k : ℕ) (m : Finset ι) :
    m ∈ (graph ι).medianRound (sparse ι) k ↔ m.card ≤ medianCapacity k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [medianCapacity]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, hm⟩
      have := weight hm
      rw [ih] at ha hb hc
      omega
    · intro h
      obtain ⟨a, b, c, ha, hb, hc, he⟩ := median_cover m h
      exact ⟨a, (ih a).mpr ha, b, (ih b).mpr hb, c, (ih c).mpr hc, median_iff.mpr he⟩

end FiniteSupportCube
