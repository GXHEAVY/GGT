/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.IntegerGrid
public import GGT.Metric.DualRestriction
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The dual of the generalised diamond graph

**Source.** Nica, [Example 4.12, p. 308](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12),
identifies the dual of the honeycomb with the cubic grid. We use any
finite set of at least three coordinates.
-/

@[expose] public section

open SimpleGraph WallDual

namespace IntegerGrid

variable {ι : Type*} [Fintype ι]

theorem realizesPairs (hn : 2 < Fintype.card ι) :
    RealizesPairs axisWalls (Subtype.val : layers ι → ι → ℤ) := by
  classical
  rintro x ⟨i, a⟩ ⟨j, b⟩
  have hlt : ({i, j} : Finset ι).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt (Finset.card_le_two) hn
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  let y := Function.update x k (x k - ∑ l, x l)
  have hy : y ∈ layers ι := by
    left
    unfold y
    rw [sum_update]
    omega
  refine ⟨⟨y, hy⟩, ?_, ?_⟩
  · change a < y i ↔ a < x i
    simp [y, Ne.symm hk.1]
  · change b < y j ↔ b < x j
    simp [y, Ne.symm hk.2]

/-- With only two coordinates one cannot make both entries positive. -/
theorem not_realizesPairs_two :
    ¬ RealizesPairs axisWalls (Subtype.val : layers (Fin 2) → Fin 2 → ℤ) := by
  intro hp
  obtain ⟨x, hx, hy⟩ := hp (fun _ ↦ 1) (0, 0) (1, 0)
  have h0 : 0 < x.val 0 := hx.mpr (show (0 : ℤ) < 1 from zero_lt_one)
  have h1 : 0 < x.val 1 := hy.mpr (show (0 : ℤ) < 1 from zero_lt_one)
  have hs := x.property
  simp only [layers, Set.mem_ofPred_eq, Fin.sum_univ_two] at hs
  omega

noncomputable def dualIso (hn : 2 < Fintype.card ι) (o : layers ι) :
    WallDual.graph (axisWalls ∘ Subtype.val) o ≃g graph ι :=
  (realizesPairs hn).completion (steps ι).isWallMap (isMedianGraph ι) o

theorem dualIso_principal (hn : 2 < Fintype.card ι) (o v : layers ι) :
    dualIso hn o (principal (diamond_steps ι).isWallMap (diamond_steps ι).connected o v) = v.val :=
  (realizesPairs hn).completion_principal (steps ι).isWallMap (isMedianGraph ι)
    (diamond_steps ι).isWallMap (diamond_steps ι).connected o v

end IntegerGrid
