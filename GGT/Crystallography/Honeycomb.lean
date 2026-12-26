/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.PeriodicNet

/-!
# A honeycomb with two sites per cell

**Source.** Graf and Porta,
[§3.1, Figure 2 and equation (7)](https://arxiv.org/pdf/1207.5989#page=6)
give the three neighbours of each site. We retain only adjacency and represent
the A and B sites by false and true respectively.
-/

@[expose] public section

namespace Honeycomb

abbrev Site := Bool × (ℤ × ℤ)

/-- Crossing to a B site subtracts a basis vector or stays in the same cell. -/
def net : PeriodicNet Bool (ℤ × ℤ) where
  moves
    | false => {(true, (0, 0)), (true, (-1, 0)), (true, (0, -1))}
    | true => {(false, (0, 0)), (false, (1, 0)), (false, (0, 1))}
  reverse := by
    rintro (_ | _) j d h <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h <;>
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

def origin : Site := (false, (0, 0))

/-- Translations preserve the site type. -/
def translate (d : ℤ × ℤ) (p : Site) : Site := (p.1, p.2 + d)

theorem shift_preserves_edges (d : ℤ × ℤ) (x y : Site) :
    net.graph.Adj (translate d x) (translate d y) ↔ net.graph.Adj x y :=
  net.shift_adj x y d

/-- A nearest neighbour already lies outside the orbit of the starting site. -/
theorem missed_neighbor :
    ∃ y ∈ net.shell origin 1, y ∉ Set.range (fun d ↦ translate d origin) := by
  refine ⟨(true, (0, 0)), ?_, ?_⟩
  · rw [net.mem_shell, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]
    change origin ≠ (true, (0, 0)) ∧ (true, (0, 0) - origin.2) ∈ net.moves origin.1
    decide
  · rintro ⟨d, hd⟩
    exact Bool.false_ne_true (congrArg Prod.fst hd)

end Honeycomb
