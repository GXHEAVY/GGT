/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Tree.Cantor
import GGT.Examples.LineEnds

/-!
# Tests at and below the branching threshold

**Source.** Druţu and Kapovich,
[Exercise 9.21, pp. 294–295](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314).
Use finite vertex cuts. Check the root in the hint, the finite exception and the line.
-/

open SimpleGraph
open scoped SimpleGraph.EndTopology

variable {V : Type*} {D : SimpleGraph V} [D.LocallyFinite]

example [Infinite V] (t : D.IsTree) (F : Finset V) {k : ℕ} (hk : 3 ≤ k)
    (h : ∀ v ∉ F, (D.neighborSet v).ncard = k) :
    Nonempty (D.end ≃ₜ (ℕ → Bool)) :=
  t.cantor_ends_of_cofinite_degree F (fun x hx ↦ (h x hx).symm ▸ hk)

example [Infinite V] (t : D.IsTree) (root : V) (hroot : (D.neighborSet root).ncard = 2)
    (h : ∀ x, x ≠ root → (D.neighborSet x).ncard = 3) :
    Nat.card (D.ComponentCompl {root}) = 2 ∧ Nonempty (D.end ≃ₜ (ℕ → Bool)) := by
  classical
  exact ⟨(t.card_componentCompl_singleton root).trans hroot,
    t.cantor_ends_of_cofinite_degree {root} (fun x hx ↦ (h x (by simpa using hx)).ge)⟩

example : let G : SimpleGraph Unit := ⊥
    G.IsTree ∧ (∃ F : Finset Unit, ∀ v ∉ F, 3 ≤ (G.neighborSet v).ncard) ∧ IsEmpty G.end := by
  refine ⟨IsTree.of_subsingleton, ⟨Finset.univ, by simp⟩, ⟨fun e ↦ ?_⟩⟩
  exact end_component_infinite e ∅ (Set.toFinite _)

example : ¬ Nonempty (PeriodicLine.line.end ≃ₜ (ℕ → Bool)) := by
  rintro ⟨h⟩
  have he := Nat.card_congr h.toEquiv
  rw [PeriodicLine.card_ends, Nat.card_eq_zero_of_infinite] at he
  contradiction
