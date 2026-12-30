/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.HeisenbergGrowth
public import GGT.Examples.HeisenbergAmenability
import GGT.Ends.CosetGeometry

/-!
# Central lengths and growth of the discrete Heisenberg group

**Sources.** Blachère,
[Theorem 2.2](https://www.impan.pl/shop/en/publication/transaction/download/product/87092)
and Löh,
[§5.1, p. 127](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135).
Compare Martínez-Pedroza and Sánchez Saldaña,
[Proposition 2.16](https://arxiv.org/pdf/2012.10494#page=8),
on intrinsic distances even for a distorted subgroup.
-/

open IntegralHeisenberg

example : generators.wordLength (c ^ (-15 : ℤ)) = 16 := by
  refine le_antisymm ((central_length_iff _ _).mpr (by decide)) ?_
  exact Nat.lt_of_not_ge fun h ↦ (by decide : ¬(15 ≤ 15 / 4 * ((15 + 2) / 4)))
    ((central_length_iff _ _).mp h)

example : generators.wordLength (c ^ (2 : ℤ)) ≤ 7 := by
  rw [central_length_iff]
  decide

example : (box 2).ncard = 225 := by rw [box_card]; decide

variable {ι : Type*} [Finite ι] (P : Group.Generators IntegralHeisenberg ι)

example : HasPolynomialGrowthOfDegree P.wordGrowth 4 := polynomialGrowth P

example : ¬Int.unitStep.IsQuasiIsometricEmbedding P central := central_distorted P _

include P in
example (x : IntegralHeisenberg) :
    Group.QuasiIsometric central.range central.range := by
  have he : let := P.mulCayley_connected.vertexMetric
            Metric.QuasiIsometricEmbedding (id : IntegralHeisenberg → IntegralHeisenberg) := by
    let := P.mulCayley_connected.vertexMetric
    exact (Metric.QuasiIsometry.id _).1
  have hm : P.MatchesCosets id central.range central.range x x := by
    unfold Group.Generators.MatchesCosets
    rw [Set.image_id]
    exact ⟨.of_subset (Set.Subset.refl _), .of_subset (Set.Subset.refl _)⟩
  let := Int.unitStep.fg
  exact P.quasiIsometric_of_coset_match P he hm
    (Group.fg_of_surjective central.rangeRestrict_surjective)

example {κ : Type*} [Finite κ] (Q : Group.Generators (IntLattice.Lattice 3) κ)
    (f : IntegralHeisenberg → IntLattice.Lattice 3) : ¬P.IsQuasiIsometricEmbedding Q f :=
  no_embedding_in_three_space P Q f

example : MulAction.FoelnerCondition IntegralHeisenberg IntegralHeisenberg :=
  amenable.foelnerCondition

example : ¬MulAction.IsParadoxical IntegralHeisenberg IntegralHeisenberg :=
  amenable.not_isParadoxical
