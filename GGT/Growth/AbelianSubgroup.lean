/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.VirtuallyAbelian
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finding a lattice in a virtually abelian group

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141)
uses the structure theorem to split a finitely generated abelian group into a
lattice and a finite group. We apply the decomposition to a finite-index subgroup.
-/

@[expose] public section

open IntLattice

/-- The free factor of a finitely generated abelian group has finite index. -/
theorem CommGroup.exists_finiteIndex_lattice (A : Type*) [CommGroup A] [Group.FG A] :
    ∃ (d : ℕ) (f : Lattice d →* A), Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨ι, j, _, _, p, hp, n, ⟨e⟩⟩ := equiv_free_prod_prod_multiplicative_zmod A
  have (i : ι) : NeZero (p i ^ n i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := (i : ι) → Multiplicative (ZMod (p i ^ n i))
  let u : Lattice (Fintype.card j) ≃* (j → Multiplicative ℤ) :=
    (MulEquiv.piMultiplicative _).trans
      (MulEquiv.arrowCongr (Fintype.equivFin j).symm (MulEquiv.refl _))
  let f := e.symm.toMonoidHom.comp ((MonoidHom.inl _ T).comp u.toMonoidHom)
  let q := (MonoidHom.snd _ T).comp e.toMonoidHom
  refine ⟨_, f, ?_, ?_⟩
  · intro x y h
    exact u.injective (congrArg Prod.fst (e.symm.injective h))
  · have he : f.range = q.ker := by
      ext a
      rw [MonoidHom.mem_ker]
      constructor
      · rintro ⟨x, rfl⟩
        simp [q, f]
      · intro ha
        refine ⟨u.symm (e a).1, ?_⟩
        apply e.injective
        change (e a).2 = 1 at ha
        simp [f, ← ha]
    rw [he]
    infer_instance

open scoped IsMulCommutative in
/-- Finite index is transitive, so the lattice also has finite index in the ambient group. -/
theorem Subgroup.exists_finiteIndex_lattice {G : Type*} [Group G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H] :
    ∃ (d : ℕ) (f : Lattice d →* G), Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨d, f, hf, hfi⟩ := CommGroup.exists_finiteIndex_lattice H
  refine ⟨d, H.subtype.comp f, H.subtype_injective.comp hf, ⟨?_⟩⟩
  rw [MonoidHom.range_comp, Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero f.range.index_ne_zero H.index_ne_zero

/-- A finite-index abelian subgroup suffices when the rank is not given. -/
theorem Group.Generators.exists_polynomialGrowth_of_abelian_subgroup
    {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H] :
    ∃ d : ℕ, HasPolynomialGrowthOfDegree P.wordGrowth d := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_, P.closure_eq_top, Set.finite_range _⟩
  obtain ⟨d, f, hf, hfi⟩ := H.exists_finiteIndex_lattice
  exact ⟨d, P.polynomialGrowth_of_finiteIndex_lattice f hf⟩
