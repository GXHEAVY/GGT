/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndexMetric
public import GGT.Growth.VirtuallyAbelian

/-!
# Quasi-isometry and the rank of a lattice

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141).
We use growth to obstruct embeddings into lower rank. Coordinate inclusion
and projection supply embeddings in the other direction. We then use
[Cor. 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116)
on both sides to handle groups with finite-index lattices.
-/

@[expose] public section

namespace IntLattice

open Multiplicative

variable {d e : ℕ}

/-- Fill the last coordinates with zeros. -/
def extend (_h : d ≤ e) : Lattice d →* Lattice e where
  toFun x := ofAdd fun i ↦ if hi : i.val < d then x.toAdd ⟨i.val, hi⟩ else 0
  map_one' := by
    apply toAdd.injective
    funext i
    simp
  map_mul' x y := by
    apply toAdd.injective
    funext i
    by_cases hi : i.val < d <;> simp [hi]

/-- Keep only the initial coordinates. -/
def truncate (h : d ≤ e) : Lattice e →* Lattice d where
  toFun x := ofAdd fun i ↦ x.toAdd (Fin.castLE h i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem truncate_extend (h : d ≤ e) : Function.LeftInverse (truncate h) (extend h) := by
  intro x
  apply toAdd.injective
  funext i
  simp [truncate, extend]

variable {ι κ : Type*} [Finite ι] [Finite κ]
  (P : Group.Generators (Lattice d) ι) (Q : Group.Generators (Lattice e) κ)

theorem exists_quasiIsometricEmbedding_iff :
    (∃ f, P.IsQuasiIsometricEmbedding Q f) ↔ d ≤ e := by
  constructor
  · rintro ⟨f, hf⟩
    exact (P.growthLE_of_quasiIsometricEmbedding Q hf).degree_le Q.wordGrowth_mono
      Q.wordGrowth_pos (polynomialGrowth P) (polynomialGrowth Q)
  · intro h
    exact ⟨extend h, P.isQuasiIsometricEmbedding_of_leftInverse Q _ _ (truncate_extend h)⟩

theorem exists_quasiIsometry_iff : (∃ f, P.IsQuasiIsometry Q f) ↔ d = e := by
  constructor
  · rintro ⟨f, hf⟩
    exact ((P.polynomialGrowth_iff_of_quasiIsometry Q hf d).mp (polynomialGrowth P)).unique
      (polynomialGrowth Q) Q.wordGrowth_mono Q.wordGrowth_pos
  · rintro rfl
    exact ⟨id, P.isQuasiIsometry_id Q⟩

end IntLattice

namespace Group.Generators

open IntLattice

variable {G H ι κ : Type*} [Group G] [Group H] [Finite ι] [Finite κ] {d e : ℕ}
  (P : Generators G ι) (Q : Generators H κ)
  (i : Lattice d →* G) (j : Lattice e →* H)
  (hi : Function.Injective i) (hj : Function.Injective j)
  [i.range.FiniteIndex] [j.range.FiniteIndex]

include i j hi hj

/-- For groups with finite-index lattices, an embedding exists precisely in order of rank. -/
theorem exists_quasiIsometricEmbedding_iff_of_lattices :
    (∃ f, P.IsQuasiIsometricEmbedding Q f) ↔ d ≤ e := by
  have u := (cube d).isQuasiIsometry_of_finiteIndex P i hi
  have v := (cube e).isQuasiIsometry_of_finiteIndex Q j hj
  rw [← exists_quasiIsometricEmbedding_iff (cube d) (cube e)]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := v.exists_inverse
    exact ⟨_, hg.embedding.comp (hf.comp u.embedding)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := u.exists_inverse
    exact ⟨_, v.embedding.comp (hf.comp hg.embedding)⟩

/-- Two groups with specified finite-index lattices are quasi-isometric exactly when
the two ranks coincide. -/
theorem exists_quasiIsometry_iff_of_lattices :
    (∃ f, P.IsQuasiIsometry Q f) ↔ d = e := by
  have u := (cube d).isQuasiIsometry_of_finiteIndex P i hi
  have v := (cube e).isQuasiIsometry_of_finiteIndex Q j hj
  rw [← exists_quasiIsometry_iff (cube d) (cube e)]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := v.exists_inverse
    exact ⟨_, hg.comp (hf.comp u)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := u.exists_inverse
    exact ⟨_, v.comp (hf.comp hg)⟩

end Group.Generators
