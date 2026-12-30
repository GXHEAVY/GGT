/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.MedianRounds
import GGT.Examples.SquareSlopes

/-!
# Two rounds in four coordinates

**Source.** Bandelt, Chepoi and Eppstein,
[paragraph after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10).
Check explicit majority steps and extreme label sets.
-/

open SimpleGraph IntegerGrid MedianRounds

example : ¬ OneRound 1 := by
  rintro ⟨_, ha, _, hb, _, hc, hm⟩
  exact no_single ha hb hc hm

example : ∃ a b c, OneRound a ∧ OneRound b ∧ OneRound c ∧
    (graph (Fin 4)).IsMedianVertex a b c 1 := by
  refine ⟨![1, 1, 1, 0], ![1, 1, 0, 1], ![1, 0, 1, 1], ?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 1, 0, 0], ?_, ![1, 0, 1, 0], ?_, ![0, 1, 1, 0], ?_, ?_⟩ <;>
      simp [sparse, Fin.forall_fin_succ, IsMedianVertex, (steps _).connected.mem_vertexInterval,
        (steps _).dist, taxi, Fin.sum_univ_succ]
  · refine ⟨![1, 1, 0, 0], ?_, ![1, 0, 0, 1], ?_, ![0, 1, 0, 1], ?_, ?_⟩ <;>
      simp [sparse, Fin.forall_fin_succ, IsMedianVertex, (steps _).connected.mem_vertexInterval,
        (steps _).dist, taxi, Fin.sum_univ_succ]
  · refine ⟨![1, 0, 1, 0], ?_, ![1, 0, 0, 1], ?_, ![0, 0, 1, 1], ?_, ?_⟩ <;>
      simp [sparse, Fin.forall_fin_succ, IsMedianVertex, (steps _).connected.mem_vertexInterval,
        (steps _).dist, taxi, Fin.sum_univ_succ]
  · simp [IsMedianVertex, (steps _).connected.mem_vertexInterval, (steps _).dist,
      taxi, Fin.sum_univ_succ]

example : ¬ (graph (Fin 0)).MedianClosure ∅ 0 := by
  rw [(isMedianGraph _).medianClosure_iff]
  have hu : (graph (Fin 0)).IsHalfspace Set.univ := by simp [IsHalfspace, IsIntervalConvex]
  intro h
  obtain ⟨_, hfalse, _⟩ := h _ _ hu hu (Set.mem_univ _) (Set.mem_univ _)
  exact hfalse

open WallpaperP4 IntegerSlopes

example : ∀ x : Row, (graph (Fin 4)).MedianClosure (Set.range (coords forms)) x :=
  (WallDual.realizesPairs_iff_medianClosure _ (steps _).isWallMap (isMedianGraph _)).mp
    (pairs forms four_pairs)
