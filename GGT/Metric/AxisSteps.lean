/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Walls

/-!
# Testing integer coordinates by steps towards a target

**Source.** Eppstein, [§2, pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2),
states the distance formula for generalised diamond graphs. The
[proof of Theorem 1](https://arxiv.org/pdf/0807.2218#page=4) uses coordinate
thresholds as cuts. We isolate a sufficient test on arbitrary graphs.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {F : V → ι → ℤ}

/-- A unit step in one coordinate. -/
def AxisStep (x y : ι → ℤ) : Prop :=
  ∃ i, ((x i + 1 = y i ∨ y i + 1 = x i) ∧ ∀ j, j ≠ i → x j = y j)

def axisWalls (x : ι → ℤ) : Set (ι × ℤ) := {p | p.2 < x p.1}

variable [Fintype ι]

def taxi (x y : ι → ℤ) : ℕ := ∑ i, (x i - y i).natAbs

theorem taxi_split {x y : ι → ℤ} (z : ι → ℤ) {i : ι}
    (he : ∀ j, j ≠ i → x j = y j) :
    taxi x z + (y i - z i).natAbs = taxi y z + (x i - z i).natAbs := by
  classical
  have ha : ∑ j ∈ Finset.univ.erase i, (x j - z j).natAbs =
      ∑ j ∈ Finset.univ.erase i, (y j - z j).natAbs :=
    Finset.sum_congr rfl fun j hj ↦ by rw [he j (Finset.mem_erase.mp hj).1]
  unfold taxi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha,
    ← Finset.add_sum_erase _ (fun j ↦ (y j - z j).natAbs) (Finset.mem_univ i)]
  omega

/-- Edges are unit steps and some outgoing step decreases the distance to
each distinct target. -/
structure HasAxisSteps (D : SimpleGraph V) (F : V → ι → ℤ) : Prop where
  step : ∀ ⦃x y⦄, D.Adj x y → AxisStep (F x) (F y)
  closer : ∀ ⦃x y⦄, x ≠ y → ∃ z, D.Adj x z ∧ taxi (F z) (F y) < taxi (F x) (F y)

namespace HasAxisSteps

variable (h : D.HasAxisSteps F)

include h

theorem walk (x y : V) : ∃ p : D.Walk x y, p.length ≤ taxi (F x) (F y) := by
  induction hn : taxi (F x) (F y) using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : x = y
    · subst y
      exact ⟨.nil, Nat.zero_le _⟩
    obtain ⟨z, a, hz⟩ := h.closer he
    obtain ⟨p, hp⟩ := ih _ (hz.trans_eq hn) z rfl
    exact ⟨.cons a p, by rw [Walk.length_cons]; omega⟩

theorem lower {x y : V} (p : D.Walk x y) : taxi (F x) (F y) ≤ p.length := by
  induction p with
  | nil => simp [taxi]
  | @cons x z y a p ih =>
    obtain ⟨i, hi, he⟩ := h.step a
    have := taxi_split (F y) he
    rw [Walk.length_cons]
    omega

theorem connected [Nonempty V] : D.Connected :=
  ⟨fun x y ↦ ⟨(h.walk x y).choose⟩⟩

theorem dist (x y : V) : D.dist x y = taxi (F x) (F y) := by
  obtain ⟨p, hp⟩ := h.walk x y
  refine le_antisymm ((dist_le p).trans hp) ?_
  have : Nonempty V := ⟨x⟩
  obtain ⟨q, hq⟩ := h.connected.exists_walk_length_eq_dist x y
  exact hq ▸ h.lower q

theorem isWallMap : D.IsWallMap (axisWalls ∘ F) := by
  intro x y a
  obtain ⟨i, hi, he⟩ := h.step a
  refine ⟨(i, min (F x i) (F y i)), ?_, ?_⟩
  · ext ⟨j, k⟩
    simp only [mem_symmDiff, Function.comp_apply, axisWalls, mem_ofPred_eq,
      mem_singleton_iff, Prod.mk.injEq]
    by_cases hj : j = i
    · subst j
      simp only [true_and, eq_self]
      omega
    · rw [he j hj]
      tauto
  · intro z hz
    rw [h.dist, h.dist] at hz
    have := taxi_split (F z) he
    simp only [mem_symmDiff, Function.comp_apply, axisWalls, mem_ofPred_eq]
    omega

end HasAxisSteps
end SimpleGraph
