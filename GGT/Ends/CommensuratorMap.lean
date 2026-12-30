/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Ends.CoarseIndex
public import GGT.Ends.QNormalMap

/-!
# Commensuration under coset matches

**Sources.** Apply the criterion of Conner and Mihalik,
[Corollary 5](https://arxiv.org/pdf/0912.5357#page=5),
to individual coset matches. Compare the coset criterion of Abbott
and Martínez-Pedroza, [Lemma 3.7](https://arxiv.org/pdf/2404.16628#page=11).
Here we compare finite relative index in a specified direction.
-/

@[expose] public section

open Set SimpleGraph Subgroup
open scoped Pointwise

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    [Finite ι] [Finite κ] {A : Subgroup G} {B : Subgroup H}
    {f : G → H}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)

include hf

theorem finiteRelIndex_iff_of_matches {x y : G} {u v : H}
    (hx : Q.MatchesCosets f A B x u) (hy : Q.MatchesCosets f A B y v) :
    (MulAut.conj y • A).IsFiniteRelIndex (MulAut.conj x • A) ↔
      (MulAut.conj v • B).IsFiniteRelIndex (MulAut.conj u • B) := by
  have c := P.mulCayley_connected
  have d := Q.mulCayley_connected
  rw [← P.coarselyContained_iff_finiteRelIndex, ← Q.coarselyContained_iff_finiteRelIndex]
  have ha := P.coset_coarselyEqual x A
  have hb := P.coset_coarselyEqual y A
  have hc := CoarselyEqual.trans hx (Q.coset_coarselyEqual u B) d
  have hd := CoarselyEqual.trans hy (Q.coset_coarselyEqual v B) d
  constructor
  · intro h
    have he := (c.coarselyContained_image_iff d hf).mpr ((ha.1.trans h c).trans hb.2 c)
    exact (hc.2.trans he d).trans hd.1 d
  · intro h
    have he := (c.coarselyContained_image_iff d hf).mp ((hc.1.trans h d).trans hd.2 d)
    exact (ha.2.trans he c).trans hb.1 c

theorem commensurable_iff_of_matches {x y : G} {u v : H}
    (hx : Q.MatchesCosets f A B x u) (hy : Q.MatchesCosets f A B y v) :
    (MulAut.conj x • A).Commensurable (MulAut.conj y • A) ↔
      (MulAut.conj u • B).Commensurable (MulAut.conj v • B) :=
  and_congr (P.finiteRelIndex_iff_of_matches Q hf hy hx)
    (P.finiteRelIndex_iff_of_matches Q hf hx hy)

omit hf in
theorem commensurator_eq_top_iff_conjugates :
    Commensurable.commensurator A = ⊤ ↔
      ∀ x y : G, (MulAut.conj x • A).Commensurable (MulAut.conj y • A) := by
  constructor
  · intro ha x y
    have h (z : G) := (Commensurable.commensurator_mem_iff A z).mp (by rw [ha]; trivial)
    exact (h x).trans (h y).symm
  intro h
  exact top_unique fun x _ ↦ (Commensurable.commensurator_mem_iff A x).mpr (by
    simpa using h x 1)

theorem commensurator_eq_top_of_target_matches (ha : Commensurable.commensurator A = ⊤)
    (hr : ∀ u, ∃ x, Q.MatchesCosets f A B x u) : Commensurable.commensurator B = ⊤ := by
  apply commensurator_eq_top_iff_conjugates.mpr
  intro u v
  obtain ⟨x, hx⟩ := hr u
  obtain ⟨y, hy⟩ := hr v
  exact (P.commensurable_iff_of_matches Q hf hx hy).mp
    (commensurator_eq_top_iff_conjugates.mp ha x y)

theorem commensurator_eq_top_of_source_matches (hb : Commensurable.commensurator B = ⊤)
    (hl : ∀ x, ∃ u, Q.MatchesCosets f A B x u) : Commensurable.commensurator A = ⊤ := by
  apply commensurator_eq_top_iff_conjugates.mpr
  intro x y
  obtain ⟨u, hx⟩ := hl x
  obtain ⟨v, hy⟩ := hl y
  exact (P.commensurable_iff_of_matches Q hf hx hy).mpr
    (commensurator_eq_top_iff_conjugates.mp hb u v)

theorem commensurator_eq_top_iff_of_matches
    (hl : ∀ x, ∃ u, Q.MatchesCosets f A B x u)
    (hr : ∀ u, ∃ x, Q.MatchesCosets f A B x u) :
    Commensurable.commensurator A = ⊤ ↔ Commensurable.commensurator B = ⊤ :=
  ⟨fun ha ↦ P.commensurator_eq_top_of_target_matches Q hf ha hr,
    fun hb ↦ P.commensurator_eq_top_of_source_matches Q hf hb hl⟩

end Group.Generators
