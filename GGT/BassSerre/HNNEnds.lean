/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.HNNAction
public import GGT.Ends.Commensurated
public import GGT.GroupAction.Commensurated
public import GGT.Ends.Line
public import GGT.Ends.Orbit
public import GGT.Tree.Ends

/-!
# Ends of HNN extensions with finite-index associated subgroups

**Sources.** Druţu and Kapovich,
[Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308)
and *Groups acting on trees*,
[Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5).
The orbit map transfers the ends of the tree to the group when the base is finite.
For an infinite finitely generated base, use
[Conner and Mihalik, Theorem 1.2](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=3).
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension SimpleGraph MulAction

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

theorem card_vertex_orbits : Nat.card (orbitRel.Quotient E (Vertex φ)) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ (vertex φ 1)⟩⟩
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g, rfl⟩ := exists_vertex φ x
      obtain ⟨h, rfl⟩ := exists_vertex φ y
      refine Quotient.sound (orbitRel_apply.mpr ⟨g * h⁻¹, ?_⟩)
      exact congrArg (vertex φ) (inv_mul_cancel_right g h)

theorem infinite_vertices : Infinite (Vertex φ) :=
  Infinite.of_injective _ (stable_translates φ).1.injective

theorem stabilizer_one : stabilizer E (vertex φ 1) = base φ := by
  ext x
  rw [mem_stabilizer_iff, smul_vertex, mul_one, eq_comm, vertex_eq, inv_one, one_mul]

@[instance_reducible]
noncomputable def locallyFinite [Finite (G ⧸ A)] [Finite (G ⧸ B)] :
    (graph φ).LocallyFinite := fun x ↦ by
  have : Finite ((graph φ).neighborSet x) := by
    obtain ⟨g, rfl⟩ := exists_vertex φ x
    exact Finite.of_equiv _ (neighbors φ g)
  exact Fintype.ofFinite _

theorem commensurator_base [Finite (G ⧸ A)] [Finite (G ⧸ B)] :
    Subgroup.Commensurable.commensurator (base φ) = ⊤ := by
  let := locallyFinite φ
  rw [← stabilizer_one]
  exact (invariant φ).commensurator_stabilizer (connected φ) _

/-- For infinite finitely generated bases, the subgroup theorem counts group ends
even though the orbit map has infinite fibres. -/
theorem one_end [Infinite G] [Group.FG G] [Finite (G ⧸ A)] [Finite (G ⧸ B)] {ι : Type*}
    (P : Group.Generators (HNNExtension G A B φ) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 := by
  have : Infinite (E ⧸ base φ) := infinite_vertices φ
  have : Infinite (base φ) :=
    Infinite.of_injective _ (MonoidHom.ofInjective (of_injective φ)).injective
  have hfg : (base φ).FG :=
    Group.fg_of_surjective (of : G →* E).rangeRestrict_surjective
  exact P.card_ends_of_commensurated hfg (commensurator_base φ)

variable [Finite G] {ι : Type*} [Finite ι] (P : Group.Generators (HNNExtension G A B φ) ι)

theorem exists_ends_equiv :
    Nonempty ((mulCayley (Set.range P.val)).end ≃ (graph φ).end) := by
  let := Nat.finite_of_card_ne_zero (ne_of_eq_of_ne (card_vertex_orbits φ) one_ne_zero)
  let := locallyFinite φ
  have : Finite (stabilizer E (vertex φ 1)) := by
    rw [stabilizer_one]
    exact (Set.finite_range (of : G →* E)).to_subtype
  obtain ⟨F, _⟩ := (invariant φ).exists_ends_equiv (connected φ) (vertex φ 1) P
  exact ⟨F⟩

/-- A finite group extended by an automorphism has two ends. -/
theorem card_ends (ha : A = ⊤) (hb : B = ⊤) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  obtain ⟨F⟩ := exists_ends_equiv φ P
  exact (Nat.card_congr F).trans ((stable_translates φ).1.card_ends (axis_bijective φ ha hb).2)

/-- If an associated subgroup is proper, every vertex of the tree branches. -/
theorem uncountable_ends (h : A ≠ ⊤ ∨ B ≠ ⊤) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  obtain ⟨F⟩ := exists_ends_equiv φ P
  have : Uncountable (graph φ).end := by
    apply (isTree φ).uncountable_ends
    intro x
    rw [valence]
    have ha : 0 < A.index := Subgroup.index_pos
    have hb : 0 < B.index := Subgroup.index_pos
    rcases h with h | h <;> have := Subgroup.one_lt_index_of_ne_top h <;> omega
  exact F.symm.injective.uncountable

end BassSerre.HNN
