/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.MedianClosure
public import GGT.Metric.IntegerGrid
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Pair witnesses without a single median

**Source.** Bandelt, Chepoi and Eppstein,
[discussion before Proposition 6](https://arxiv.org/pdf/0905.4537#page=10),
distinguish generation from taking one median. We test this distinction
on binary rows of length four in the integer grid.
-/

@[expose] public section

open SimpleGraph IntegerGrid

namespace MedianRounds

abbrev Row := Fin 4 → ℤ

def sparse : Set Row :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ 2}

def OneRound (x : Row) : Prop :=
  ∃ a ∈ sparse, ∃ b ∈ sparse, ∃ c ∈ sparse, (graph (Fin 4)).IsMedianVertex a b c x

theorem generated : (graph (Fin 4)).MedianClosure sparse 1 := by
  have h0 : (0 : Row) ∈ sparse := by simp [sparse]
  refine ((steps _).isWallMap.medianClosure_iff (isMedianGraph _) ⟨_, h0⟩).mpr ?_
  rintro ⟨i, a⟩ ⟨j, b⟩
  let v : Row := fun k ↦ if k = i ∨ k = j then 1 else 0
  refine ⟨v, ?_, by simp [axisWalls, v], by simp [axisWalls, v]⟩
  refine ⟨fun k ↦ by unfold v; split <;> simp, ?_⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem no_single {x y z : Row} (hx : x ∈ sparse) (hy : y ∈ sparse) (hz : z ∈ sparse) :
    ¬ (graph (Fin 4)).IsMedianVertex x y z 1 := by
  intro hm
  have h := ((steps _).isWallMap.isMedianVertex_iff (steps _).connected).mp hm
  simp only [Function.comp_apply, id_eq] at h
  have hcount (i : Fin 4) : 2 ≤ x i + y i + z i := by
    have hi : (i, (0 : ℤ)) ∈ wallMajority (axisWalls x) (axisWalls y) (axisWalls z) := by
      rw [← h]
      exact (show (0 : ℤ) < 1 from zero_lt_one)
    simp only [wallMajority, Set.mem_union, Set.mem_inter_iff, axisWalls, Set.mem_ofPred_eq] at hi
    have := hx.1 i
    have := hy.1 i
    have := hz.1 i
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcount i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have := hx.2
  have := hy.2
  have := hz.2
  omega

end MedianRounds
