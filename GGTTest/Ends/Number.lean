/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.Number
import GGT.Ends.Cayley
import GGT.Tree.Cantor
import GGT.Examples.LineEnds
import GGT.Examples.StarProduct

/-!
# Finite cuts on the line, trees and the infinite star

**Sources.** Cameron,
[§9, p. 15](https://vlsicad.eecs.umich.edu/BK/SAUCY/papers/Cameron2001.pdf#page=15)
gives the line and branching examples. See also Lyons and Peres,
[Exercise 7.4](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259) for generators.
The infinite star tests the role of local finiteness.
-/

open SimpleGraph Set
open scoped SimpleGraph.EndTopology

variable {V : Type*} {D : SimpleGraph V}

example [Finite V] (c : D.Connected) : D.endNumber = 0 := by
  let : D.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rw [c.endNumber_eq_card, ENat.card_eq_zero_iff_empty]
  exact ⟨fun e ↦ end_component_infinite e ∅ (Set.toFinite _)⟩

example : PeriodicLine.line.endNumber = 2 := by
  have : Finite PeriodicLine.line.end :=
    Nat.finite_of_card_ne_zero (by rw [PeriodicLine.card_ends]; decide)
  let := Fintype.ofFinite PeriodicLine.line.end
  rw [PeriodicLine.connected.endNumber_eq_card, ENat.card_eq_coe_fintype_card,
    ← Nat.card_eq_fintype_card, PeriodicLine.card_ends]
  rfl

example [Infinite V] [D.LocallyFinite] (t : D.IsTree) (F : Finset V)
    (h : ∀ v ∉ F, 3 ≤ (D.neighborSet v).ncard) : D.endNumber = ⊤ := by
  obtain ⟨f⟩ := t.cantor_ends_of_cofinite_degree F h
  rw [t.connected.endNumber_eq_card, ENat.card_congr f.toEquiv, ENat.card_eq_top_of_infinite]

example {G ι κ : Type*} [Group G] [Finite ι] [Finite κ] (P : Group.Generators G ι)
    (Q : Group.Generators G κ) :
    (mulCayley (range P.val)).endNumber = (mulCayley (range Q.val)).endNumber := by
  let := P.mulCayley_locallyFinite
  let := Q.mulCayley_locallyFinite
  apply P.mulCayley_connected.endNumber_eq_of_quasiIsometry Q.mulCayley_connected (f := id)
  rw [P.mulCayley_vertexMetric, Q.mulCayley_vertexMetric]
  exact P.isQuasiIsometry_id Q

example (o : ℕ) : ENat.card (starGraph o).end < (starGraph o).endNumber := by
  rw [(ENat.card_eq_zero_iff_empty _).mpr (StarProduct.no_end o)]
  refine lt_of_lt_of_le zero_lt_one (le_iSup_of_le (∅ : Finset ℕ) ?_)
  have ho : o ∉ (↑(∅ : Finset ℕ) : Set ℕ) := by simp
  let C := (starGraph o).componentComplMk ho
  refine Set.one_le_encard_iff_nonempty.mpr ⟨C, Set.infinite_univ.mono ?_⟩
  have hc : o ∈ C := (starGraph o).componentComplMk_mem ho
  intro v _
  by_cases h : o = v
  · exact h ▸ hc
  exact ComponentCompl.mem_of_adj o v hc (by simp) (starGraph_adj_center_iff.mpr h)
