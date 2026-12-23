/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.GroupAction.Hamiltonian
import GGT.Examples.RayEnumeration
import GGT.Examples.PeriodicLine

/-!
# Enumerating the integer line and the ray

**Source.** Brandon Seward, [Lemma 3.1 and Corollary 3.2](https://arxiv.org/pdf/1104.1231#page=7).
The line needs only unit steps, while the ray needs steps of length two.
-/

open SimpleGraph Metric PeriodicLine Multiplicative

example : line.HasHamiltonianDoubleRay :=
  ⟨Equiv.refl ℤ, fun n ↦ (line_adj _ _).mpr (Or.inl (add_comm 1 n))⟩

example {ι : Type*} [Finite ι] (P : Group.Generators (Multiplicative ℤ) ι) :
    let : PseudoMetricSpace (Multiplicative ℤ) := P.normedGroup.toMetricSpace.toPseudoMetricSpace
    HasTransitiveIntAction (Multiplicative ℤ) := by
  let : PseudoMetricSpace (Multiplicative ℤ) := P.normedGroup.toMetricSpace.toPseudoMetricSpace
  refine P.hasTransitiveIntAction_iff_cayley.mpr
    ⟨Set.range Int.unitStep.val, Set.finite_range _, Int.unitStep.closure_eq_top, ofAdd, ?_⟩
  intro n
  rw [mulCayley_adj']
  exact ⟨ofAdd.injective.ne (by omega), ofAdd 1, ⟨(), rfl⟩, Or.inl rfl⟩

example : HasTransitiveIntAction ℕ ∧ ¬ ∃ e : ℤ ≃ ℕ, ∀ n, Dist.dist (e n) (e (n + 1)) ≤ 1 :=
  ⟨RayEnumeration.hasTransitiveIntAction, fun ⟨e, he⟩ ↦ RayEnumeration.no_unit_step e he⟩
