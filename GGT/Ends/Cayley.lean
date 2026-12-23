/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.QuasiIsometry
public import GGT.Growth.QuasiIsometry

/-!
# Change of generators and ends

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[§9.1, Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=309).
The identity on a group induces a bijection of ends for two finite generating families.
-/

@[expose] public section

namespace Group.Generators

open SimpleGraph Set

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι)

variable [Finite ι] [Finite κ]

/-- Finitely many generators give finite neighbour sets, even with repeated letters. -/
@[instance_reducible]
noncomputable def mulCayley_locallyFinite : (mulCayley (range P.val)).LocallyFinite := by
  intro x
  rw [P.mulCayley_neighborSet]
  have h : {g | P.wordLength g = 1}.Finite :=
    (P.finite_wordBall 1).subset fun _ hg ↦ le_of_eq hg
  exact (h.image _).fintype

theorem exists_ends_equiv (Q : Generators H κ) {f : G → H} (h : P.IsQuasiIsometry Q f) :
    ∃ F : (mulCayley (range P.val)).end ≃ (mulCayley (range Q.val)).end,
      ∀ e, MapsEnd f e (F e) := by
  let := P.mulCayley_locallyFinite
  let := Q.mulCayley_locallyFinite
  apply P.mulCayley_connected.exists_ends_equiv Q.mulCayley_connected
  rw [P.mulCayley_vertexMetric, Q.mulCayley_vertexMetric]
  exact h

theorem changeGenerators_ends (Q : Generators G κ) :
    ∃ F : (mulCayley (range P.val)).end ≃ (mulCayley (range Q.val)).end,
      ∀ e, MapsEnd id e (F e) :=
  P.exists_ends_equiv Q (P.isQuasiIsometry_id Q)

end Group.Generators
