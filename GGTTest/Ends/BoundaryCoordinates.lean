/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BoundaryCoordinates
public import GGT.Examples.LineWallEnds
public import GGT.Tree.WallEnds

/-!
# Reversing the thresholds and adding a constant

**Source.** Ovchinnikov, [Proposition 5.1 and Lemma 5.1](https://arxiv.org/pdf/0704.0010#page=14),
compares coordinates after deleting constants and identifies unordered cuts.
Our test retains the constant and changes the sign at every active label.
-/

@[expose] public section

namespace BoundaryChecks

open SimpleGraph WallDual PeriodicLine Set
open scoped symmDiff

def padded (x : ℤ) : Set (Option ℤ) := {a | ∀ i, a = some i → x ≤ i}

theorem padded_exact : line.IsWallMap padded := by
  intro x y a
  obtain ⟨i, hi, hd⟩ := isWallMap_thresholds a
  have test (z : ℤ) (j : ℤ) : some j ∈ padded x ∆ padded z ↔ j ∈ thresholds x ∆ thresholds z := by
    simp only [mem_symmDiff, padded, thresholds, mem_ofPred_eq, Option.some.injEq,
      forall_eq']
    omega
  refine ⟨some i, ?_, fun z hz ↦ (test z i).mpr (hd z hz)⟩
  ext j
  cases j with
  | none => simp [padded, mem_symmDiff]
  | some j => rw [test, hi, mem_singleton_iff, mem_singleton_iff, Option.some.injEq]

example : (Boundary.equiv isWallMap_thresholds padded_exact connected forwardChoice).val =
    {none} := by
  change relabel thresholds padded univ = {none}
  ext j
  cases j with
  | none =>
    simp only [mem_singleton_iff, iff_true]
    exact Or.inl (eq_univ_of_forall fun x ↦ by simp [labelSide, padded])
  | some j =>
    simp only [mem_singleton_iff, reduceCtorEq, iff_false]
    change labelSide padded (some j) ∉ chosen thresholds univ
    rintro (he | ⟨i, hi⟩)
    · have hm : j + 1 ∈ labelSide padded (some j) := he.symm ▸ mem_univ _
      simp [labelSide, padded] at hm
    · have hm : max i j + 1 ∈ side thresholds univ i := by
        simp [side, thresholds]
        omega
      rw [hi] at hm
      simp [labelSide, padded] at hm
      omega

example (o : ℤ) (b : Boundary thresholds) :
    (Boundary.equiv isWallMap_thresholds (isTree.isWallMap_edgeWalls o) connected b).toEnd
      (isTree.isWallMap_edgeWalls o) isTree.isMedianGraph =
      b.toEnd isWallMap_thresholds isTree.isMedianGraph :=
  Boundary.toEnd_equiv _ _ _ _

end BoundaryChecks
