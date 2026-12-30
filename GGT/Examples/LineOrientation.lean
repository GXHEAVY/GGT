/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LineAutomorphisms
public import GGT.Tree.Median
public import GGT.Metric.DualGates

/-!
# A consistent choice beyond every integer

**Source.** [Nica, §4, pp. 303–304](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7)
restricts the dual to almost principal ultrafilters. We test that restriction
on the unit-step integer line by choosing every forward tail.
-/

@[expose] public section

open SimpleGraph Set
open scoped symmDiff

namespace PeriodicLine

def thresholds (x : ℤ) : Set ℤ := {i | i < x}

theorem isWallMap_thresholds : line.IsWallMap thresholds := by
  intro x y e
  have hd (u v : ℤ) : line.dist u v = (v - u).natAbs := geodesic.dist u v
  rw [line_adj] at e
  refine ⟨min x y, ?_, ?_⟩
  · ext i
    simp only [mem_symmDiff, thresholds, mem_ofPred_eq, mem_singleton_iff]
    omega
  · intro z hz
    rw [hd, hd] at hz
    simp only [mem_symmDiff, thresholds, mem_ofPred_eq]
    omega

theorem forward_consistent : WallDual.Consistent thresholds univ := by
  intro i j
  refine ⟨max i j + 1, ?_, ?_⟩ <;> simp [WallDual.side, thresholds] <;> omega

theorem forward_missing : (univ : Set ℤ) ∉ range thresholds := by
  rintro ⟨x, hx⟩
  have ht : x ∈ thresholds x := hx.symm ▸ mem_univ x
  exact (lt_irrefl x) ht

theorem forward_infinite (o : ℤ) : (univ ∆ thresholds o).Infinite := by
  intro hf
  obtain ⟨x, hx⟩ := WallDual.principal_surjective isWallMap_thresholds isTree.isMedianGraph o
    ⟨univ, forward_consistent, hf⟩
  exact forward_missing ⟨x, congrArg Subtype.val hx⟩

end PeriodicLine
