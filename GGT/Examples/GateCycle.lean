/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GateWalls
public import GGT.Metric.RootedMedian
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# A unique nearest point which is not a gate

**Source.** [Behrstock, Hagen and Sisto, §2.1, p. 1743](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=13)
describe gates in CAT(0) cube complexes. This example tests the limit of
the wall formula for a convex arc of an eight-cycle.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace GateCycle

def code (x : Fin 8) : Finset (Fin 4) :=
  match x.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {0, 1}
  | 3 => {0, 1, 2}
  | 4 => {0, 1, 2, 3}
  | 5 => {1, 2, 3}
  | 6 => {2, 3}
  | _ => {3}

def walls (x : Fin 8) : Set (Fin 4) := ↑(code x)

def arc : Set (Fin 8) := {x | x.val ≤ 3}

private def neighbours (x : Fin 8) : Finset (Fin 8) := {x - 1, x + 1}

theorem certified : (cycleGraph 8).Connected ∧ (cycleGraph 8).IsWallMap walls := by
  apply walls_of_layers code neighbours
  · decide +kernel
  · decide +kernel

private def cost (x y : Fin 8) := (code x ∆ code y).card

private theorem distance (x y : Fin 8) : (cycleGraph 8).dist x y = cost x y := by
  rw [certified.2.dist_eq certified.1]
  unfold cost walls
  rw [← Finset.coe_symmDiff, Set.ncard_coe_finset]

theorem convex : (cycleGraph 8).IsIntervalConvex arc := by
  intro a ha b hb x hx
  rw [certified.1.mem_vertexInterval, distance, distance, distance] at hx
  have check : ∀ a b x : Fin 8, a.val ≤ 3 → b.val ≤ 3 →
      cost a x + cost x b = cost a b → x.val ≤ 3 := by decide +kernel
  exact check a b x ha hb hx

theorem nearest : 3 ∈ arc ∧
    ∀ b ∈ arc, (cycleGraph 8).dist 5 b ≤ (cycleGraph 8).dist 5 3 → b = 3 := by
  simp only [arc, Set.mem_ofPred_eq, distance]
  decide +kernel

theorem forced : forcedWalls walls 5 arc = {3} := by
  ext i
  change (∀ b : Fin 8, b.val ≤ 3 → i ∈ walls 5 ∆ walls b) ↔ i = 3
  simp only [walls, ← Finset.coe_symmDiff, Finset.mem_coe]
  revert i
  decide +kernel

theorem distance_two : (cycleGraph 8).dist 5 3 = 2 := by
  rw [distance]
  decide +kernel

theorem no_gate : ¬ ∃ a, (cycleGraph 8).IsGate arc 5 a := by
  rintro ⟨a, ha⟩
  have he := nearest.2 a ha.1 (ha.nearest certified.1 3 nearest.1)
  subst a
  have hd := ha.dist_eq_forcedWalls certified.2 certified.1
  rw [distance_two, forced, Set.ncard_singleton] at hd
  contradiction

end GateCycle
