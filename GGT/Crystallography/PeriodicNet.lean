/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Graph.BreadthFirst

/-!
# Lifting a periodic edge table

**Source.** Inoue and Nakamura,
[Definition 2.2](https://alco.centre-mersenne.org/item/10.5802/alco.367.pdf)
use a finite quotient by a lattice. We give a coordinate model for undirected
unweighted nets. Displacements can lie in any additive commutative group.
-/

@[expose] public section

open SimpleGraph

/-- One finite table per site. The inverse step carries the negated displacement. -/
structure PeriodicNet (S L : Type*) [Finite S] [AddCommGroup L] where
  moves : S → Finset (S × L)
  reverse : ∀ i j d, (j, d) ∈ moves i → (i, -d) ∈ moves j

namespace PeriodicNet

variable {S L : Type*} [Finite S] [AddCommGroup L] (N : PeriodicNet S L)

/-- The full graph, forgetting loops and merging coincident edges. -/
def graph : SimpleGraph (S × L) where
  Adj x y := x ≠ y ∧ (y.1, y.2 - x.2) ∈ N.moves x.1
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by simpa using N.reverse _ _ _ h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Shifting both endpoints by the same cell preserves adjacency. -/
theorem shift_adj (x y : S × L) (a : L) :
    N.graph.Adj (x.1, x.2 + a) (y.1, y.2 + a) ↔ N.graph.Adj x y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  simp [graph]

variable [DecidableEq S] [DecidableEq L]

/-- Move from the present cell to the cell named by each edge displacement. -/
def neighbors (x : S × L) : Finset (S × L) :=
  ((N.moves x.1).image fun e ↦ (e.1, e.2 + x.2)).erase x

theorem mem_neighbors (x y : S × L) : y ∈ N.neighbors x ↔ N.graph.Adj x y := by
  rw [neighbors, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hn, ⟨j, d⟩, hm, rfl⟩
    exact ⟨hn.symm, by simpa using hm⟩
  · rintro ⟨hn, hm⟩
    exact ⟨hn.symm, (y.1, y.2 - x.2), hm, by simp⟩

/-- The shell of lifted sites at distance n from the root. -/
def shell (x : S × L) (n : ℕ) := bfsLayer N.neighbors x n

theorem mem_shell {x y : S × L} {n : ℕ} :
    y ∈ N.shell x n ↔ N.graph.edist x y = n := by
  rw [shell, mem_bfsLayer N.mem_neighbors, edist_comm]

theorem shell_disjoint (x : S × L) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (N.shell x m) (N.shell x n) :=
  disjoint_bfsLayer N.mem_neighbors hmn

theorem appears_iff_reachable (x y : S × L) :
    (∃ n, y ∈ N.shell x n) ↔ N.graph.Reachable x y := by
  exact (exists_mem_bfsLayer N.mem_neighbors).trans reachable_comm

end PeriodicNet
