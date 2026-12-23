/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Lattice

/-!
# Growth of groups with a finite-index lattice

**Source.** Clara Löh, *Geometric Group Theory*,
[Corollary 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116)
and §5.2, Corollary 5.2.6 and
[Example 5.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140).
We combine the lattice count and finite-index estimates directly. We take a copy of
the lattice as input, without requiring a decomposition of a general abelian subgroup.
-/

@[expose] public section

open IntLattice

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] {d : ℕ} (P : Generators G ι)

/-- An embedded lattice of rank `d` and finite index forces growth of degree `d`. -/
theorem polynomialGrowth_of_finiteIndex_lattice (f : Lattice d →* G)
    (hf : Function.Injective f) [f.range.FiniteIndex] :
    HasPolynomialGrowthOfDegree P.wordGrowth d :=
  (P.polynomialGrowth_iff_of_finiteIndex (cube d) f hf d).mpr (cube_polynomialGrowth d)

/-- The subgroup version takes an isomorphism with the lattice. -/
theorem polynomialGrowth_of_lattice_subgroup (H : Subgroup G) [H.FiniteIndex]
    (e : Lattice d ≃* H) : HasPolynomialGrowthOfDegree P.wordGrowth d := by
  let f := H.subtype.comp e.toMonoidHom
  have he : f.range = H := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e y).property,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [f]⟩⟩
  have : f.range.FiniteIndex := he.symm ▸ (inferInstance : H.FiniteIndex)
  exact P.polynomialGrowth_of_finiteIndex_lattice f (Subtype.val_injective.comp e.injective)

end Group.Generators

/-- The degree is independent of the choice of generators on the lattice itself. -/
theorem IntLattice.polynomialGrowth {d : ℕ} {ι : Type*} [Finite ι]
    (P : Group.Generators (Lattice d) ι) : HasPolynomialGrowthOfDegree P.wordGrowth d := by
  have h : (MonoidHom.id (Lattice d)).range = ⊤ :=
    MonoidHom.range_eq_top.mpr Function.surjective_id
  have : (MonoidHom.id (Lattice d)).range.FiniteIndex := by rw [h]; infer_instance
  exact P.polynomialGrowth_of_finiteIndex_lattice (MonoidHom.id _) Function.injective_id
