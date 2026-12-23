/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Prod
public import GGT.Examples.LineEnds
public import GGT.Growth.Lattice

/-!
# Ends of integer lattices and their finite extensions

**Sources.** Druţu and Kapovich,
[Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308),
and Woess, [§21](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=245).
Splitting a coordinate gives the higher-rank cases from the product argument.
-/

@[expose] public section

namespace IntLattice

open SimpleGraph

/-- Split off coordinate zero. -/
def split (d : ℕ) : Lattice (d + 1) ≃* Multiplicative ℤ × Lattice d :=
  let e : (Fin (d + 1) → ℤ) ≃+ ℤ × (Fin d → ℤ) :=
    { (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)).symm with
      map_add' := fun _ _ ↦ rfl }
  e.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _)

variable {ι : Type*} [Finite ι] {d : ℕ}

theorem card_ends_of_two_le (P : Group.Generators (Lattice d) ι) (hd : 2 ≤ d) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact P.card_ends_of_equiv_prod (split (k + 1))

theorem card_ends (P : Group.Generators (Lattice d) ι) :
    Nat.card (mulCayley (Set.range P.val)).end =
      if d = 0 then 0 else if d = 1 then 2 else 1 := by
  match d with
  | 0 =>
    have := isEmpty_end_of_finite (mulCayley (Set.range P.val))
    simp
  | 1 => exact PeriodicLine.card_lattice_ends P
  | _ + 2 => exact card_ends_of_two_le P (by omega)

omit [Finite ι] in
/-- At rank zero the space of ends is empty. This distinguishes zero from an
infinite space of ends, since both have natural-number cardinality zero. -/
theorem isEmpty_ends_of_rank_zero {G : Type*} [Group G] (Q : Group.Generators G ι)
    (f : Lattice 0 →* G) [f.range.FiniteIndex] :
    IsEmpty (mulCayley (Set.range Q.val)).end := by
  have := (Subgroup.finite_iff_finite_and_finiteIndex f.range).mpr
    ⟨(Set.finite_range f).to_subtype, inferInstance⟩
  exact isEmpty_end_of_finite _

theorem card_ends_of_finiteIndex {G : Type*} [Group G] (Q : Group.Generators G ι)
    (f : Lattice d →* G) (hf : Function.Injective f) [f.range.FiniteIndex] :
    Nat.card (mulCayley (Set.range Q.val)).end =
      if d = 0 then 0 else if d = 1 then 2 else 1 :=
  ((cube d).card_ends_of_finiteIndex Q f hf).trans (card_ends _)

end IntLattice
