/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.OneEnded
import GGT.Examples.LatticeEnds
import GGT.Examples.BaumslagSolitar

/-!
# Testing the almost invariant subset criterion

**Source.** Scott and Swarup,
[§2](https://numdam.org/item/AST_2003__289__R1_0.pdf#page=25).
The plane and a Baumslag–Solitar group have one end. The line does not.
-/

open Filter SimpleGraph

example : ¬ Group.OneEnded (IntLattice.Lattice 1) := by
  rw [(IntLattice.cube 1).oneEnded_iff, PeriodicLine.card_lattice_ends]
  decide

example (K : Finset (ℤ × ℤ)) :
    ∃! C : (PeriodicLine.line □ PeriodicLine.line).ComponentCompl K, C.supp.Infinite := by
  have c := PeriodicLine.connected
  exact (c.boxProd c).card_ends_eq_one_iff.mp (c.card_ends_boxProd c) K

example {S : Set (IntLattice.Lattice 2)}
    (h : ∀ g, ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S) :
    S.Finite ∨ Sᶜ.Finite := by
  have hp := (IntLattice.cube 2).oneEnded_iff.mpr (IntLattice.card_ends_of_two_le _ le_rfl)
  exact hp.finite_or_cofinite h

example {m n : ℤ} [NeZero m] [NeZero n] :
    Group.OneEnded (BaumslagSolitar.BS m n) :=
  (BaumslagSolitar.generators m n).oneEnded_iff.mpr (BaumslagSolitar.one_end m n _)
