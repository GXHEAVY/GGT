/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LineAutomorphisms
public import GGT.Ends.Line
public import GGT.Ends.Orbit

/-!
# The two ends of the integer line

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 9.4(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308)
concerns the real line. We treat the graph of unit steps on the integers.
-/

public section

namespace PeriodicLine

open SimpleGraph

/-- Positive and negative rays give all graph ends. -/
theorem card_ends : Nat.card line.end = 2 :=
  geodesic.card_ends Function.surjective_id

/-- The even translation action transfers the two ends to every finite generating
family of the rank-one integer lattice. -/
theorem card_lattice_ends {ι : Type*} [Finite ι]
    (P : Group.Generators (IntLattice.Lattice 1) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  obtain ⟨F, _⟩ := invariant.exists_ends_equiv connected 0 P
  exact (Nat.card_congr F).trans card_ends

end PeriodicLine
