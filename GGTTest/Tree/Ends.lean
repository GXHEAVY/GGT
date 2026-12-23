/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.LineEnds
import GGT.FreeGroup.Ends

/-!
# Distinguishing the free group from the line by ends

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
-/

open SimpleGraph IntLattice

example {ι κ : Type*} [Finite ι] [Finite κ]
    (P : Group.Generators (FreeGroup (Fin 2)) ι) (Q : Group.Generators (Lattice 1) κ)
    (f : FreeGroup (Fin 2) → Lattice 1) : ¬ P.IsQuasiIsometry Q f := by
  intro h
  obtain ⟨F, _⟩ := P.exists_ends_equiv Q h
  have := FreeGroup.uncountable_ends_of_generators (by simp) P
  have hc : Nat.card (mulCayley (Set.range P.val)).end = 2 :=
    (Nat.card_congr F).trans (PeriodicLine.card_lattice_ends Q)
  rw [Nat.card_eq_zero_of_infinite] at hc
  contradiction
